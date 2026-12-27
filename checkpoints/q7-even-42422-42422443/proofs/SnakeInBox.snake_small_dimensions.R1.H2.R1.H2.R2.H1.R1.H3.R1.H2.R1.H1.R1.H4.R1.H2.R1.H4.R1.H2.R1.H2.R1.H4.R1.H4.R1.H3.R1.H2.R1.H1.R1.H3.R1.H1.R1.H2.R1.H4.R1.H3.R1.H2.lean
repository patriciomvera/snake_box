import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s20772 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 927827290380140572) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 13154902084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102158438020456222074355730) (lf 7231925407792333471780) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16846250171)) (node (node (lf 92918464454789) (lf 9150566937645734903848) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664260774) (lf 1098989372571549770) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778331) (lf 111063828348996) (lf 778331) (lf 778331)) (lf 3522847)) (node (node (lf 10134659219) (lf 1117005965339246644) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 801715506637062152) (lf 3825639449) (lf 3825639449)) (lf 136904835899561) (lf 3539291)) (node (node (lf 33537050976269) (lf 891789698409218060) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 7305793435686459179020) (lf 1663171) (lf 1663171)) (lf 2007157) (lf 9297915697060171284496))) (node (node (node (lf 7158066364012550996100) (lf 954848888547246108) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 882810542271004722) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327672045589) (lf 8560172045895129923620) (lf 64327672045589) (lf 64327672045589)) (lf 974959)) (node (node (lf 13624270987) (lf 136347495333932) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579237) (lf 630578720796672008) (lf 31339638579237) (lf 31339638579237)) (node (lf 1925315) (lf 9002839868166017318962) (lf 1925315) (lf 1925315)) (lf 3162419)) (node (node (lf 83418980840614172431630340) (lf 1080980466318344264) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33539064487979) (lf 9002893888271801679880) (lf 33539064487979) (lf 33539064487979)) (lf 16846250155) (lf 3539313)) (node (node (lf 103364630315148) (lf 860288693830090772) (lf 103364630315148) (lf 103364630315148)) (node (lf 98531217821732469624815622) (lf 738671708923527188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 139104664461525) (lf 1116978477548142616))) (node (node (node (lf 10000375941) (lf 7600842277067709333544) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160357) (lf 909828286174543928) (lf 128105521160357) (lf 128105521160357)) (node (lf 16577650899) (lf 127554489745446) (lf 16577650899) (lf 16577650899)) (lf 3162371)) (node (node (lf 85771571798154) (lf 954876376337989676) (lf 85771571798154) (lf 85771571798154)) (node (lf 64325524299813) (lf 6272631650169745866760) (lf 64325524299813) (lf 64325524299813)) (node (lf 1876133) (lf 1044936275599786040) (lf 1876133) (lf 1876133)) (lf 3178821)) (node (node (lf 12282159251) (lf 738665112055087112) (lf 12282159251) (lf 12282159251)) (node (lf 4094124077) (lf 6936714439023520940044) (lf 4094124077) (lf 4094124077)) (lf 16175194319) (lf 3506557)) (node (node (lf 2214830105) (lf 860288694903832612) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 7231925398996240449556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577880247) (lf 131948911886360))) (node (node (node (lf 13355835527) (lf 1080956277062434856) (lf 13355835527) (lf 13355835527)) (node (lf 837765199679471754) (lf 107758515617860) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 138003407855819) (lf 107764085456946) (lf 138003407855819) (lf 138003407855819)) (lf 3178773)) (node (node (lf 1187857) (lf 8855392014166615818286) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 8560036922513145774088) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577781927) (lf 1044942872669552708) (lf 16577781927) (lf 16577781927)) (lf 3490127)) (node (node (lf 6107389979) (lf 1044940126038065160) (lf 6107389979) (lf 6107389979)) (node (lf 138551150198940) (lf 111060070252556) (lf 138551150198940) (lf 138551150198940)) (lf 1974511) (lf 954842291477086224)) (node (node (lf 88253503491431971867082756) (lf 882796792805621798) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16040714443) (lf 6789149506826970382372) (lf 16040714443) (lf 16040714443)) (lf 16712130745) (lf 1117024657037197336)))) (node (node (node (node (lf 1106053) (lf 1080949679992438812) (lf 1106053) (lf 1106053)) (node (lf 127005338443943) (lf 13557555274) (lf 127005338443943) (lf 127005338443943)) (node (lf 8929188018558074372242) (lf 6936804524210208047140) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 68727329235005)) (node (node (lf 92368641532038) (lf 9298275998224501112872) (lf 92368641532038) (lf 92368641532038)) (node (lf 1466419) (lf 1098993770618060882) (lf 1466419) (lf 1466419)) (node (lf 942181) (lf 134153572876356) (lf 942181) (lf 942181)) (lf 3309861)) (node (node (lf 12013723795) (lf 1117010363385823284) (lf 12013723795) (lf 12013723795)) (node (lf 3825541145) (lf 7305739390291907379208) (lf 3825541145) (lf 3825541145)) (lf 1117020816129425576) (lf 3260771)) (node (node (lf 85837127537679366701088780) (lf 105012756447244) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 97926681115941660810297348) (lf 909804096717406220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 68727329169461) (lf 1080943082922672144))) (node (node (node (lf 2483101701) (lf 7822347314543632957468) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 945860937054306354) (lf 31338833158153) (lf 31338833158153)) (node (lf 16443416787) (lf 9002902910864219226148) (lf 16443416787) (lf 16443416787)) (lf 2056431)) (node (node (lf 1155085) (lf 1080963973643681836) (lf 1155085) (lf 1155085)) (node (lf 33538661834773) (lf 6124985639985762959368) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852597349) (lf 9002902918560800620594) (lf 7852597349) (lf 7852597349)) (lf 3506487)) (node (node (lf 117108525670533) (lf 8855401042256591503444) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399648939) (lf 945830694713180168) (lf 103916399648939) (lf 103916399648939)) (lf 138554573144292) (lf 3342709)) (node (node (lf 778273) (lf 891817739512496148) (lf 778273) (lf 778273)) (node (lf 963883583311200390) (lf 93468420816916) (lf 963883583311200390) (lf 963883583311200390)) (lf 1117027414004498644) (lf 92363808899096))) (node (node (node (lf 13221666949) (lf 954855485616848936) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468516) (lf 1044936275599810616) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16577650839) (lf 101166478721066) (lf 16577650839) (lf 16577650839)) (lf 3293443)) (node (node (lf 1140973579) (lf 1135023662652096556) (lf 1140973579) (lf 1140973579)) (node (lf 31339772796967) (lf 6936714436824497684488) (lf 31339772796967) (lf 31339772796967)) (node (lf 1892455) (lf 882808887232200764) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 14429905047) (lf 860285394489851912) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860061) (lf 738667310877016076) (lf 68723570860061) (lf 68723570860061)) (lf 16040911055) (lf 89620667007004)) (node (node (lf 270361) (lf 882795693293994020) (lf 270361) (lf 270361)) (node (lf 1053962173196812426) (lf 6936804515414115024916) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 9150697582724241866934) (lf 4832264216))) (node (node (node (lf 7305658333200028598407) (lf 8855364989270316662824) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 909835989198389318) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410617757850) (lf 108863999754296) (lf 120410617757850) (lf 120410617757850)) (lf 3326229)) (node (node (lf 1224996691971784712) (lf 1116992771199516724) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651826838) (lf 7305676339897124077576) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66528037642341) (lf 9003056051943247773766) (lf 66528037642341) (lf 66528037642341)) (lf 3277139)) (node (node (lf 14698127515) (lf 666609717040283660) (lf 14698127515) (lf 14698127515)) (node (lf 1564847) (lf 134149814779916) (lf 1564847) (lf 1564847)) (lf 7852679219) (lf 702640710196887568)) (node (node (lf 92370051022980) (lf 860285396771553322) (lf 92370051022980) (lf 92370051022980)) (node (lf 131405532717199) (lf 93469494558756) (lf 131405532717199) (lf 131405532717199)) (lf 16712016057) (lf 7600815248872875294748)))) (node (node (node (node (lf 1597573) (lf 837755296490618908) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 1564764) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 51132995625029) (lf 7453331372673524531236) (lf 51132995625029) (lf 51132995625029)) (lf 16980599029)) (node (node (lf 5033271307) (lf 100059182432300) (lf 5033271307) (lf 5033271307)) (node (lf 102816619585683) (lf 1099005865245966440) (lf 102816619585683) (lf 102816619585683)) (node (lf 1892581) (lf 13556744266) (lf 1892581) (lf 1892581)) (lf 3326247)) (node (node (lf 14161436819) (lf 7822257256844736544822) (lf 14161436819) (lf 14161436819)) (node (lf 94300641405253634983526424) (lf 9002839845076273135624) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 7181262891) (lf 3211625)) (node (node (lf 86322065875085) (lf 738671709124853780) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276495052932) (lf 90169885884436) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 112434676543674628493180980) (lf 954842291477479440))) (node (node (node (lf 4630618117) (lf 783718697226567720) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786378424328) (lf 1044932977064927282) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14295802005) (lf 945846087875969060) (lf 14295802005) (lf 14295802005)) (lf 1958079)) (node (node (lf 1946296333) (lf 1135009369000722476) (lf 1946296333) (lf 1946296333)) (node (lf 64324987412501) (lf 6789068426640514777096) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852564517) (lf 8560136028093227171896) (lf 7852564517) (lf 7852564517)) (lf 3350935)) (node (node (lf 116558232961156) (lf 1564767) (lf 116558232961156) (lf 116558232961156)) (node (lf 138001260109979) (lf 9003056017858387312648) (lf 138001260109979) (lf 138001260109979)) (lf 16913350884) (lf 3506553)) (node (node (lf 778255) (lf 945860935041040404) (lf 778255) (lf 778255)) (node (lf 40136939708425) (lf 107762072190996) (lf 40136939708425) (lf 40136939708425)) (lf 8121147479) (lf 981877083783626776))) (node (node (node (lf 2617319431) (lf 7896026211044618059816) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962452104) (lf 891816086688284732) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16711868629) (lf 127554758180906) (lf 16711868629) (lf 16711868629)) (lf 3211529)) (node (node (lf 5301985295) (lf 1135039055815114796) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 7748371176069194350600) (lf 101717107957927) (lf 101717107957927)) (node (lf 6912794663) (lf 9002920938456868274236) (lf 6912794663) (lf 6912794663)) (lf 3424585)) (node (node (lf 10330428900450345598996) (lf 882780300131205128) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4094009373) (lf 93467883945996) (lf 4094009373) (lf 4094009373)) (lf 1974385) (lf 10939334700)) (node (node (lf 352291) (lf 909817291058266148) (lf 352291) (lf 352291)) (node (lf 6241738765) (lf 9002857866071852417044) (lf 6241738765) (lf 6241738765)) (lf 113643749955258445950943288) (lf 100060390408216))) (node (node (node (lf 22541666230281) (lf 8855392010868080934952) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538124849165) (lf 108864469696582) (lf 33538124849165) (lf 33538124849165)) (node (lf 51133398294557) (lf 134152767569976) (lf 51133398294557) (lf 51133398294557)) (lf 3490073)) (node (node (lf 9731956873) (lf 1135009369000722484) (lf 9731956873) (lf 9731956873)) (node (lf 31339772813337) (lf 103363220307976) (lf 31339772813337) (lf 31339772813337)) (node (lf 66527500509225) (lf 1099005860212703324) (lf 66527500509225) (lf 66527500509225)) (lf 3359063)) (node (node (lf 14698111115) (lf 765688908842614796) (lf 14698111115) (lf 14698111115)) (node (lf 175930450870304) (lf 828739303424589836) (lf 175930450870304) (lf 175930450870304)) (lf 16443662547) (lf 756683905725431824)) (node (node (lf 125355399856260) (lf 945860936517435434) (lf 125355399856260) (lf 125355399856260)) (node (lf 1974417) (lf 101166076067876) (lf 1974417) (lf 1974417)) (lf 8255135803) (lf 8855193845887406506012)))) (node (node (node (node (lf 1204363) (lf 1116978477548339228) (lf 1204363) (lf 1204363)) (node (lf 8486322024707295297670) (lf 16376127604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734814781461) (lf 7305793448880598712356) (lf 46734814781461) (lf 46734814781461)) (lf 1056879)) (node (node (lf 10403029131) (lf 116553870114860) (lf 10403029131) (lf 10403029131)) (node (lf 1089971177395601554) (lf 6789032397843495747592) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1876131) (lf 15570108508) (lf 1876131) (lf 1876131)) (lf 3326251)) (node (node (lf 46731190542357) (lf 9150539923744552026166) (lf 46731190542357) (lf 46731190542357)) (node (lf 16644513974) (lf 846751502910849032) (lf 16644513974) (lf 16644513974)) (lf 1925291) (lf 3375473)) (node (node (lf 846763051944411276) (lf 12819005460) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630687883271) (lf 7231862348601457147924) (lf 56630687883271) (lf 56630687883271)) (lf 139104664576213) (lf 85764859985944))) (node (node (node (lf 9463472261) (lf 963862685005742120) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 882806688410271800) (lf 101716168335497) (lf 101716168335497)) (node (lf 1761367) (lf 1098968476817260580) (lf 1761367) (lf 1761367)) (lf 1056893)) (node (node (lf 86321394720901) (lf 119852807815212) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638464533) (lf 7453151213295266594824) (lf 31339638464533) (lf 31339638464533)) (node (lf 15638241477) (lf 8560172056890246201400) (lf 15638241477) (lf 15638241477)) (lf 3473729)) (node (node (lf 1677910023) (lf 630578720997998600) (lf 1677910023) (lf 1677910023)) (node (lf 9224227824150619963546) (lf 666609716838957068) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7584210991) (lf 3375485)) (node (node (lf 1564827) (lf 1098983322371915796) (lf 1564827) (lf 1564827)) (node (lf 1663051) (lf 9932865556) (lf 1663051) (lf 1663051)) (lf 16712130791) (lf 3490021400))) (node (node (node (lf 10134560903) (lf 927833887450136616) (lf 10134560903) (lf 10134560903)) (node (lf 58827831877675) (lf 891820484734795844) (lf 58827831877675) (lf 58827831877675)) (node (lf 1794139) (lf 8560172049193664806954) (lf 1794139) (lf 1794139)) (lf 3440913)) (node (node (lf 13892722831) (lf 1116988373152989230) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669479) (lf 6272640657369000624136) (lf 135802102669479) (lf 135802102669479)) (node (lf 15638257831) (lf 891820484533469252) (lf 15638257831) (lf 15638257831)) (lf 3391821)) (node (node (lf 1269787) (lf 909801897895477256) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 101164465455116) (lf 139100906021021) (lf 139100906021021)) (lf 202318730371182) (lf 116559171977288)) (node (node (lf 1400995) (lf 1044940127917113380) (lf 1400995) (lf 1400995)) (node (lf 12322848423038629232654) (lf 9002902902068126203924) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 16712130805) (lf 136347495497752))) (node (node (node (lf 79790579942186610048679940) (lf 8855401018067335692328) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1360147563759878158) (lf 1098987173548294214) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 8389369941) (lf 12617220156) (lf 8389369941) (lf 8389369941)) (lf 3490077)) (node (node (lf 1812111379) (lf 131948912115764) (lf 1812111379) (lf 1812111379)) (node (lf 8120639543) (lf 115457848393736) (lf 8120639543) (lf 8120639543)) (lf 108807751488355205487591464) (lf 3490135)) (node (node (lf 15944730714125) (lf 860288693293219852) (lf 15944730714125) (lf 15944730714125)) (node (lf 614467) (lf 7453331359479384997900) (lf 614467) (lf 614467)) (lf 16846315731) (lf 7895963147455695224848)) (node (node (lf 56628540153895) (lf 1098983323848310826) (lf 56628540153895) (lf 56628540153895)) (node (lf 102158438020456222141603906) (lf 127554355527716) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16980598971) (lf 85765396987932))))) (node (node (node (node (node (lf 155655) (lf 954848888547016732) (lf 155655) (lf 155655)) (node (lf 88859811120682653817520134) (lf 13154115652) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 133605092909203) (lf 7305712384087305895972) (lf 133605092909203) (lf 133605092909203)) (lf 16846119099)) (node (node (lf 756683911430455428) (lf 9298140890235679752232) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664260750) (lf 115455097012306) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778327) (lf 115461874925636) (lf 778327) (lf 778327)) (lf 3178789)) (node (node (lf 10403094675) (lf 981901273039798324) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 9002812823478508863496) (lf 8120639541) (lf 8120639541)) (lf 136905372803241) (lf 3318163)) (node (node (lf 51129237020685) (lf 909832137485139980) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 8560172032700990390284) (lf 1728707) (lf 1728707)) (lf 68727597867093) (lf 79168327221264))) (node (node (node (lf 1089541) (lf 1080949679992668188) (lf 1089541) (lf 1089541)) (node (lf 31338833174537) (lf 882803389875388466) (lf 31338833174537) (lf 31338833174537)) (node (lf 64327135043605) (lf 9002893903664964468772) (lf 64327135043605) (lf 64327135043605)) (lf 909407)) (node (node (lf 11476885643) (lf 138546787024940) (lf 11476885643) (lf 11476885643)) (node (lf 31339638579221) (lf 8559919828922833928200) (lf 31339638579221) (lf 31339638579221)) (node (lf 1925283) (lf 846774592655032370) (lf 1925283) (lf 1925283)) (lf 3309875)) (node (node (lf 83418980840616371454885892) (lf 1117009263874179144) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 32439015923739) (lf 7453376393276635529224) (lf 32439015923739) (lf 32439015923739)) (lf 15772246187) (lf 3178869)) (node (node (lf 270363) (lf 860290892853379092) (lf 270363) (lf 270363)) (node (lf 98531217821735768159698950) (lf 8560027921910960783380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9298276040563618513108) (lf 92361929850904))) (node (node (node (lf 11074117765) (lf 9150368779262130241576) (lf 11074117765) (lf 11074117765)) (node (lf 128104447385737) (lf 945860937456959544) (lf 128104447385737) (lf 128104447385737)) (node (lf 14430134423) (lf 134151559610406) (lf 14430134423) (lf 14430134423)) (lf 3187075)) (node (node (lf 85771370446980) (lf 963886874261880876) (lf 85771370446980) (lf 85771370446980)) (node (lf 64325524299797) (lf 90169080578056) (lf 64325524299797) (lf 64325524299797)) (node (lf 16443547845) (lf 1098979471933538360) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 14429642899) (lf 860280996443275272) (lf 14429642899) (lf 14429642899)) (node (lf 4094124061) (lf 7231862344203410636812) (lf 4094124061) (lf 4094124061)) (lf 16175194287) (lf 3539325)) (node (node (lf 2214830097) (lf 828752497765449764) (lf 2214830097) (lf 2214830097)) (node (lf 1053962173398212802) (lf 7305712375291212873748) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16577781975) (lf 136347495268376))) (node (node (node (lf 11208417415) (lf 1116985074618269736) (lf 11208417415) (lf 11208417415)) (node (lf 1053944579064422562) (lf 1044942878508122180) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410684874907) (lf 134152364916786) (lf 120410684874907) (lf 120410684874907)) (lf 3195157)) (node (node (lf 10035172900632860393480) (lf 837769590141796404) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 93467615510536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15503777959) (lf 9003056050843736145988) (lf 15503777959) (lf 15503777959)) (lf 3539279)) (node (node (lf 10537361555) (lf 1044909887320743944) (lf 10537361555) (lf 10537361555)) (node (lf 16912982172) (lf 115458116829196) (lf 16912982172) (lf 16912982172)) (lf 1974505) (lf 1116971880478343184)) (node (node (lf 88255274378863047984037892) (lf 1044926379995160614) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893197967) (lf 6936723459416915230756) (lf 13893197967) (lf 13893197967)) (lf 16712114409) (lf 756690502258327580)))) (node (node (node (node (lf 1138821) (lf 1116978477548273692) (lf 1138821) (lf 1138821)) (node (lf 100616656707719) (lf 13556768842) (lf 100616656707719) (lf 100616656707719)) (node (lf 8929206032956583854226) (lf 828752497564123172) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 14020102025499227619388)) (node (node (lf 92368641532036) (lf 95661001654316) (lf 92368641532036) (lf 92368641532036)) (node (lf 63225878470707) (lf 127556167467100) (lf 63225878470707) (lf 63225878470707)) (node (lf 942183) (lf 127556637229126) (lf 942183) (lf 942183)) (lf 3326245)) (node (node (lf 14161207443) (lf 1117012562409111604) (lf 14161207443) (lf 14161207443)) (node (lf 8120639529) (lf 7748461248061741924360) (lf 8120639529) (lf 8120639529)) (lf 1117024664621465768) (lf 3309923)) (node (node (lf 85837127663781805736280084) (lf 1044940126306500620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125358554259650) (lf 1044912086343974924) (lf 125358554259650) (lf 125358554259650)) (lf 112434676557187077582389332) (lf 79169669464080))) (node (node (node (lf 4630585349) (lf 8855392004271011168284) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 105015306584114) (lf 57728185999397) (lf 57728185999397)) (node (lf 14295916693) (lf 909817290856939556) (lf 14295916693) (lf 14295916693)) (lf 2056383)) (node (node (lf 24740957888523) (lf 1116992771199516716) (lf 24740957888523) (lf 24740957888523)) (node (lf 64325524299827) (lf 6272559592575707807752) (lf 64325524299827) (lf 64325524299827)) (node (lf 7047258181) (lf 9003056040948131495986) (lf 7047258181) (lf 7047258181)) (lf 3277113)) (node (node (lf 85771907383428) (lf 8855419056655101018196) (lf 85771907383428) (lf 85771907383428)) (node (lf 103916399648923) (lf 8560235080896750436360) (lf 103916399648923) (lf 103916399648923)) (lf 138554573144292) (lf 3375481)) (node (node (lf 221207) (lf 891794096455729172) (lf 221207) (lf 221207)) (node (lf 1035941177349128326) (lf 97866467393556) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1135041812513980628) (lf 927833887449874456))) (node (node (node (lf 13221798021) (lf 1080956277062271016) (lf 13221798021) (lf 13221798021)) (node (lf 1044928033423917192) (lf 1098983324787834936) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 135804116164759) (lf 103365502009386) (lf 135804116164759) (lf 135804116164759)) (lf 3326211)) (node (node (lf 3154255887) (lf 1080981565829988396) (lf 3154255887) (lf 3154255887)) (node (lf 65424633258023) (lf 7231862342004387381256) (lf 65424633258023) (lf 65424633258023)) (node (lf 7047274567) (lf 8560172059089269456956) (lf 7047274567) (lf 7047274567)) (lf 3162439)) (node (node (lf 963870385950048390) (lf 860288693024784392) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094074925) (lf 8560027917512914272268) (lf 4094074925) (lf 4094074925)) (lf 16040911023) (lf 92363808899107)) (node (node (lf 270353) (lf 891817740586237988) (lf 270353) (lf 270353)) (node (lf 8634058124478159274122) (lf 828743701471100948) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2039929) (lf 116553870114840))) (node (node (node (lf 1122313) (lf 9150512894450206359592) (lf 1122313) (lf 1122313)) (node (lf 33538124898341) (lf 909835982755938374) (lf 33538124898341) (lf 33538124898341)) (node (lf 137453652033690) (lf 111063023042616) (lf 137453652033690) (lf 137453652033690)) (lf 3375385)) (node (node (lf 1224996691971768328) (lf 102259413696564) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653868811560468630) (lf 765686709618032648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66528037642313) (lf 9003056054142271029322) (lf 66528037642313) (lf 66528037642313)) (lf 3293523)) (node (node (lf 12550627475) (lf 860277698176778252) (lf 12550627475) (lf 12550627475)) (node (lf 175925887434784) (lf 6936777489418304241676) (lf 175925887434784) (lf 175925887434784)) (lf 7718199347) (lf 702640711539064848)) (node (node (lf 125355601207458) (lf 882810541734133802) (lf 125355601207458) (lf 125355601207458)) (node (lf 1071970524325265550) (lf 7231889378995314442276) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1121531563521933496) (lf 7822176177757792567324)))) (node (node (node (node (lf 1138823) (lf 85766739230748) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 778332) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327672045651) (lf 846766896073637924) (lf 64327672045651) (lf 64327672045651)) (lf 16980598973)) (node (node (lf 5033287691) (lf 102258474123308) (lf 5033287691) (lf 5033287691)) (node (lf 133603213631667) (lf 5460866824533992112136) (lf 133603213631667) (lf 133603213631667)) (node (lf 1925349) (lf 134153975529546) (lf 1925349) (lf 1925349)) (lf 3424553)) (node (node (lf 1220629) (lf 954863182198407222) (lf 1220629) (lf 1220629)) (node (lf 136901614297257) (lf 7231970428395444469768) (lf 136901614297257) (lf 136901614297257)) (lf 1958123) (lf 3309929)) (node (node (lf 103914386186389) (lf 747678908379611156) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276495052932) (lf 6567779561946705330196) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 112434676557187076642734132) (lf 1134986279256653840))) (node (node (node (lf 2483200005) (lf 92363808931880) (lf 2483200005) (lf 2483200005)) (node (lf 101716168335525) (lf 1098983324385181746) (lf 101716168335525) (lf 101716168335525)) (node (lf 16443416725) (lf 8560235096289913225252) (lf 16443416725) (lf 16443416725)) (lf 137455464202430)) (node (node (lf 3020038157) (lf 113254932742188) (lf 3020038157) (lf 3020038157)) (node (lf 33538930286629) (lf 6936642379230459625480) (lf 33538930286629) (lf 33538930286629)) (node (lf 6778560549) (lf 9002857885863061717048) (lf 6778560549) (lf 6778560549)) (lf 3375425)) (node (node (lf 954848892909928580) (lf 105015709261880) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010609527555859234970) (lf 6051198665889813790732) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16913400036) (lf 3539321)) (node (node (lf 10551960966120767406094) (lf 81370236551188) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 57729259986953) (lf 108861583835156) (lf 57729259986953) (lf 57729259986953)) (lf 8121147447) (lf 1080956277062172696))) (node (node (node (lf 4764803079) (lf 8855256902879259574312) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 1044940129527726140) (lf 1400875) (lf 1400875)) (node (lf 2040023) (lf 134151828045866) (lf 2040023) (lf 2040023)) (lf 3293449)) (node (node (lf 9731956875) (lf 95662343880750) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 738665111853760520) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040927463) (lf 1044938474623041596) (lf 16040927463) (lf 16040927463)) (lf 3162443)) (node (node (lf 10330428896601853558792) (lf 891817738707189768) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8389107757) (lf 7231889365801174908940) (lf 8389107757) (lf 8389107757)) (lf 1657395039200723048) (lf 116559171977268)) (node (node (lf 417827) (lf 945846088077295652) (lf 417827) (lf 417827)) (node (lf 6241689613) (lf 7305793440084505690132) (lf 6241689613) (lf 6241689613)) (lf 13872528070710259515448) (lf 954863182198259736))) (node (node (node (lf 40133852274697) (lf 9150539916047970631720) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351112876580225036) (lf 108858027245638) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 8389369947) (lf 107764756545596) (lf 8389369947) (lf 8389369947)) (lf 3522841)) (node (node (lf 9731940489) (lf 113254932742196) (lf 9731940489) (lf 9731940489)) (node (lf 66524279136309) (lf 107761266884616) (lf 66524279136309) (lf 66524279136309)) (lf 108807751488355205487820840) (lf 3408215)) (node (node (lf 14698373275) (lf 12818939916) (lf 14698373275) (lf 14698373275)) (node (lf 175930450837536) (lf 8560117989505461846028) (lf 175930450837536) (lf 175930450837536)) (lf 16443662515) (lf 756683907067609104)) (node (node (lf 1368103) (lf 105014769713194) (lf 1368103) (lf 1368103)) (node (lf 16107815056) (lf 103365099356196) (lf 16107815056) (lf 16107815056)) (lf 16980599027) (lf 9150341751067296202780)))) (node (node (node (node (lf 1335435) (lf 1134992876326256668) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 16375513183) (lf 1384489) (lf 1384489)) (node (lf 64327135158293) (lf 7453367401470543560740) (lf 64327135158293) (lf 64327135158293)) (lf 1056863)) (node (node (lf 11476770955) (lf 117653515960364) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376418857106) (lf 6936606350433440595976) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1925351) (lf 16375513180) (lf 1925351) (lf 1925351)) (lf 3391789)) (node (node (lf 46732801155093) (lf 954876376337989704) (lf 46732801155093) (lf 46732801155093)) (node (lf 136351858475176) (lf 8560136001704948105224) (lf 136351858475176) (lf 136351858475176)) (lf 16040943819) (lf 3457393)) (node (node (lf 86321998758028) (lf 9932890132) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217821735768226848834) (lf 7305649324896429572116) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 139104933028069) (lf 85765396856856))) (node (node (node (lf 10000343173) (lf 981877083783659560) (lf 10000343173) (lf 10000343173)) (node (lf 128105521160359) (lf 891817741928415288) (lf 128105521160359) (lf 128105521160359)) (node (lf 12618104422856248672278) (lf 9003056033251550101540) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8658034801)) (node (node (lf 702640716170477700) (lf 131948912115756) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864357) (lf 666607517815701512) (lf 64325255864357) (lf 64325255864357)) (node (lf 15638241445) (lf 891813887463702584) (lf 15638241445) (lf 15638241445)) (lf 3506497)) (node (node (lf 3691192343) (lf 860268901815189512) (lf 3691192343) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 8559955859918876213260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7449731119) (lf 3391869)) (node (node (lf 1237135) (lf 12819136548) (lf 1237135) (lf 1237135)) (node (lf 6107553867) (lf 127553281785876) (lf 6107553867) (lf 6107553867)) (lf 16712130775) (lf 100059182366744))) (node (node (node (lf 11208302727) (lf 954855485617012776) (lf 11208302727) (lf 11208302727)) (node (lf 32438747488267) (lf 909834889686761540) (lf 32438747488267) (lf 32438747488267)) (node (lf 51133398278219) (lf 8560181056392919564330) (lf 51133398278219) (lf 51133398278219)) (lf 3457297)) (node (node (lf 11745222795) (lf 7822239238048180518958) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 91268592222216) (lf 135802102669463) (lf 135802102669463)) (node (lf 16040911047) (lf 9002902928456405270596) (lf 16040911047) (lf 16040911047)) (lf 3359055)) (node (node (lf 3959660571) (lf 945860934235734024) (lf 3959660571) (lf 3959660571)) (node (lf 12685099164) (lf 103363488743436) (lf 12685099164) (lf 12685099164)) (lf 1657395039200723048) (lf 756683904919994384)) (node (node (lf 1466531) (lf 1044925280483532836) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 1044916484390486036) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 136905775554745) (lf 954876376337989656))) (node (node (node (lf 79791760605864921497911300) (lf 9150548923247225389096) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1360147563759845390) (lf 945866978798223434) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 6241820701) (lf 127555966140476) (lf 6241820701) (lf 6241820701)) (lf 3522845)) (node (node (lf 3422724115) (lf 136347495497780) (lf 3422724115) (lf 3422724115)) (node (lf 31339772715033) (lf 9127559176) (lf 31339772715033) (lf 31339772715033)) (lf 108807751488355205353373736) (lf 3539287)) (node (node (lf 33537051025429) (lf 860290892316508172) (lf 33537051025429) (lf 33537051025429)) (node (lf 680003) (lf 846753701934104588) (lf 680003) (lf 680003)) (lf 16846315699) (lf 8043537100045640073232)) (node (node (lf 56627600613383) (lf 12819251250) (lf 56627600613383) (lf 56627600613383)) (node (lf 102157552558725185994768402) (lf 134151425392676) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16846315739) (lf 819740897712635932))))) (node (node (node (node (node (lf 155659) (lf 963856087935975452) (lf 155659) (lf 155659)) (node (lf 100617059377319) (lf 13289119814) (lf 100617059377319) (lf 100617059377319)) (node (lf 8929206034056162730178) (lf 8560090981101837107236) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 9298289549712696230074)) (node (node (lf 79174032212100) (lf 9150666016837537234984) (lf 79174032212100) (lf 79174032212100)) (node (lf 1071961176664227982) (lf 1044950575089516626) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778319) (lf 13154091076) (lf 778319) (lf 778319)) (lf 3195173)) (node (node (lf 12013707411) (lf 1080980466318344244) (lf 12013707411) (lf 12013707411)) (node (lf 31339638497305) (lf 6936804508817045258248) (lf 31339638497305) (lf 31339638497305)) (lf 1117024664621465828) (lf 3514795)) (node (node (lf 51131384569877) (lf 909804096918732812) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 891789698207891468) (lf 1613893) (lf 1613893)) (lf 68727597867061) (lf 79169669398544))) (node (node (node (lf 872488965) (lf 1116978477548503068) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 891817741525762098) (lf 57728185999399) (lf 57728185999399)) (node (lf 12544308438262509764628) (lf 7748524313849688014884) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 14093889000144529899614)) (node (node (lf 13624369291) (lf 100060390408236) (lf 13624369291) (lf 13624369291)) (node (lf 64325255864371) (lf 9002641686692668473352) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929278100447367282850) (lf 9002857882564526833714) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359031)) (node (node (lf 83418980840616371656237060) (lf 1135023662652096584) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11585104750433446281242) (lf 891787499184635912) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 16980517099) (lf 3277173)) (node (node (lf 270359) (lf 882810540257738772) (lf 270359) (lf 270359)) (node (lf 118211393151111) (lf 9002749779680795328532) (lf 118211393151111) (lf 118211393151111)) (lf 1135043461982863588) (lf 92362466721816))) (node (node (node (lf 13221601413) (lf 819747494782468136) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 105015709237304) (lf 128105521160329) (lf 128105521160329)) (node (lf 16577650887) (lf 8560118003799113007142) (lf 16577650887) (lf 16577650887)) (lf 3219847)) (node (node (lf 85771571798148) (lf 1080980466318344236) (lf 85771571798148) (lf 85771571798148)) (node (lf 64324987297813) (lf 6567779555349635563528) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443547813) (lf 7305793462074738245692) (lf 16443547813) (lf 16443547813)) (lf 3260741)) (node (node (lf 12282159239) (lf 12818907144) (lf 12282159239) (lf 12282159239)) (node (lf 8389107771) (lf 7453223273088327909388) (lf 8389107771) (lf 8389107771)) (lf 16040943823) (lf 3359103)) (node (node (lf 270365) (lf 860290893927120932) (lf 270365) (lf 270365)) (node (lf 981897982089117834) (lf 8560090972305744085012) (lf 981897982089117834) (lf 981897982089117834)) (lf 16577781943) (lf 954858784151683096))) (node (node (node (lf 13355901063) (lf 1134999473396187176) (lf 13355901063) (lf 13355901063)) (node (lf 1053937981793255562) (lf 1044942872669577284) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 138003407855771) (lf 103366441533496) (lf 138003407855771) (lf 138003407855771)) (lf 3277077)) (node (node (lf 1224988445433233416) (lf 100060390408244) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651925158) (lf 6567806576947399835656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076870068535266164902) (lf 945864779573641286) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162451)) (node (node (lf 10537361547) (lf 1098983321566609416) (lf 10537361547) (lf 10537361547)) (node (lf 1564859) (lf 9395994636) (lf 1564859) (lf 1564859)) (lf 1990771) (lf 6198808649475800924176)) (node (node (lf 88255274414891845003001860) (lf 12819185706) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16040714439) (lf 747687704271306788) (lf 16040714439) (lf 16040714439)) (lf 136905641238713) (lf 756690502795198492)))) (node (node (node (node (lf 1204357) (lf 1134992876326191132) (lf 1204357) (lf 1204357)) (node (lf 127005875314855) (lf 14094426194) (lf 127005875314855) (lf 127005875314855)) (node (lf 8929206034056095482002) (lf 8560118002699601379364) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 114852675792889672658288700)) (node (node (lf 1138699) (lf 95662343831596) (lf 1138699) (lf 1138699)) (node (lf 92487031301390908245950482) (lf 127550328922204) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 942187) (lf 134153707094086) (lf 942187) (lf 942187)) (lf 3162407)) (node (node (lf 12013756563) (lf 1117024657037197364) (lf 12013756563) (lf 12013756563)) (node (lf 8120639513) (lf 828737104401334280) (lf 8120639513) (lf 8120639513)) (lf 1117024664621449384) (lf 3342691)) (node (node (lf 85837127663781805736280076) (lf 1098983321835044876) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 116561454579844) (lf 1098955282677727244) (lf 116561454579844) (lf 116561454579844)) (lf 112434676557187077582258228) (lf 954842291477315600))) (node (node (node (lf 1409392645) (lf 9298113862040845713436) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 97862910967858) (lf 57727112224777) (lf 57727112224777)) (node (lf 134704470319253) (lf 8560199067492894195748) (lf 134704470319253) (lf 134704470319253)) (lf 2023663)) (node (node (lf 1946263563) (lf 102259413696556) (lf 1946263563) (lf 1946263563)) (node (lf 29140480991253) (lf 81372987424776) (lf 29140480991253) (lf 29140480991253)) (node (lf 7047258149) (lf 7231970454783723536440) (lf 7047258149) (lf 7047258149)) (lf 3359035)) (node (node (lf 954848892909928580) (lf 9150666041026793046100) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138001394393267) (lf 9002956938666584981512) (lf 138001394393267) (lf 138001394393267)) (lf 16108044516) (lf 3424633)) (node (node (lf 221199) (lf 909832138022010900) (lf 221199) (lf 221199)) (node (lf 1035945575395639430) (lf 101165002326036) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1135043461982748884) (lf 954855485616750616))) (node (node (node (lf 1105927) (lf 1134999473396023336) (lf 1105927) (lf 1105927)) (node (lf 8560118005452542083208) (lf 882810542942093372) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1108003719927611542) (lf 107763548586026) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3350935)) (node (node (lf 5301739535) (lf 1080983764853276716) (lf 5301739535) (lf 5301739535)) (node (lf 11437512781245968695318) (lf 7305649318299359805448) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 7047274535) (lf 8560181066288524214332) (lf 7047274535) (lf 7047274535)) (lf 3211591)) (node (node (lf 13745439023113) (lf 828737104602660872) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074909) (lf 9002749775282748817420) (lf 4094074909) (lf 4094074909)) (lf 16040714415) (lf 92363809120296)) (node (node (lf 303139) (lf 891802892548751396) (lf 303139) (lf 303139)) (node (lf 6241738821) (lf 9002839851673342902292) (lf 6241738821) (lf 6241738821)) (lf 70926621122665) (lf 131948911951896))) (node (node (node (lf 13745036271623) (lf 7896161319033439420456) (lf 13745036271623) (lf 13745036271623)) (node (lf 24741897609229) (lf 945864786217418822) (lf 24741897609229) (lf 24741897609229)) (node (lf 137453651968154) (lf 12348784696) (lf 137453651968154) (lf 137453651968154)) (lf 3408153)) (node (node (lf 79724190736521) (lf 954865381221548084) (lf 79724190736521) (lf 79724190736521)) (node (lf 1515577) (lf 8560054936911655288840) (lf 1515577) (lf 1515577)) (node (lf 66528037642281) (lf 1044950569250947154) (lf 66528037642281) (lf 66528037642281)) (lf 3342675)) (node (node (lf 14698111123) (lf 738667311078342668) (lf 14698111123) (lf 14698111123)) (node (lf 175930450870328) (lf 6936804511016068513804) (lf 175930450870328) (lf 175930450870328)) (lf 16577896691) (lf 7822122127965194256400)) (node (node (lf 1026913085091496068) (lf 891817740988891178) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1974479) (lf 765702102780821540) (lf 1974479) (lf 1974479)) (lf 8389615707) (lf 7895963154052764991516)))) (node (node (node (node (lf 1204359) (lf 954848888547082268) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 15570821224) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995624981) (lf 8560136017098110894116) (lf 51132995624981) (lf 51132995624981)) (lf 16980549821)) (node (node (lf 5033517067) (lf 4832264236) (lf 5033517067) (lf 5033517067)) (node (lf 837769598262853778) (lf 6051162634893771505672) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1990885) (lf 14093615186) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 15944596496403) (lf 7822347328837284118582) (lf 15944596496403) (lf 15944596496403)) (node (lf 12416630952) (lf 7305757404690416893960) (lf 12416630952) (lf 12416630952)) (lf 2056427) (lf 3342697)) (node (node (lf 103914386186381) (lf 860280997248581652) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 6789140490831622602772) (lf 1630279) (lf 1630279)) (lf 139104933028083) (lf 8855391997673941401616))) (node (node (node (lf 4630683653) (lf 927833887449907240) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 860290895269298232) (lf 92919941079177) (lf 92919941079177)) (node (lf 134704470204565) (lf 9002956954059747770404) (lf 134704470204565) (lf 134704470204565)) (lf 8658067577)) (node (node (lf 3020136461) (lf 116553870278700) (lf 3020136461) (lf 3020136461)) (node (lf 33538930286613) (lf 7231790284410349322248) (lf 33538930286613) (lf 33538930286613)) (node (lf 1908965) (lf 7305793459875714990136) (lf 1908965) (lf 1908965)) (lf 3408193)) (node (node (lf 116558702747780) (lf 127556167467103) (lf 116558702747780) (lf 116558702747780)) (node (lf 9224227824150620029098) (lf 81373255860236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1957999) (lf 3187075)) (node (node (lf 1269911) (lf 1044940126843371540) (lf 1269911) (lf 1269911)) (node (lf 57729259970569) (lf 111060607123476) (lf 57729259970569) (lf 57729259970569)) (lf 7986667575) (lf 1116985074618007576))) (node (node (node (lf 4765048839) (lf 9150404808059149271080) (lf 4765048839) (lf 4765048839)) (node (lf 32438747504683) (lf 1098983325056270396) (lf 32438747504683) (lf 32438747504683)) (node (lf 2040021) (lf 846770194608521258) (lf 2040021) (lf 2040021)) (lf 3326217)) (node (node (lf 9731956871) (lf 927837185984856110) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669491) (lf 8560027915313891016712) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577798375) (lf 1098981670956793916) (lf 16577798375) (lf 16577798375)) (lf 3195211)) (node (node (lf 10330428900450345598984) (lf 891787499385962504) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389107741) (lf 7453250294686092181516) (lf 8389107741) (lf 8389107741)) (lf 1657395039200723048) (lf 136350381572148)) (node (node (lf 1351843) (lf 105014367060004) (lf 1351843) (lf 1351843)) (node (lf 182525104832524) (lf 9002893894868871446548) (lf 182525104832524) (lf 182525104832524)) (lf 13872528070710259417144) (lf 1116992771199516696))) (node (node (node (lf 40134926016521) (lf 9298113868637915480104) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 1044943978019749958) (lf 1433647) (lf 1433647)) (node (lf 6241869853) (lf 108864268189756) (lf 6241869853) (lf 6241869853)) (lf 3391773)) (node (node (lf 79724123619464) (lf 116553870278708) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825655849) (lf 108860778528776) (lf 3825655849) (lf 3825655849)) (lf 108807456308923179341512744) (lf 3424599)) (node (node (lf 8043618171440365453450) (lf 9396019212) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 9002839847275296391180) (lf 565315) (lf 565315)) (lf 16577880275) (lf 7600815242275805528080)) (node (node (lf 30239724216359) (lf 1044940128319766570) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 107763145932836) (lf 1728595) (lf 1728595)) (lf 16980599019) (lf 9297915703657241051164)))) (node (node (node (node (lf 1597579) (lf 837755297430192156) (lf 1597579) (lf 1597579)) (node (lf 31338833174565) (lf 860288695843356722) (lf 31338833174565) (lf 31338833174565)) (node (lf 64327672045637) (lf 7748515306650433257508) (lf 64327672045637) (lf 64327672045637)) (lf 1007735)) (node (node (lf 13624254603) (lf 119852807651372) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 7231754255613330292744) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990887) (lf 134155988795496) (lf 1990887) (lf 1990887)) (lf 3359023)) (node (node (lf 46732801187861) (lf 963886874261880904) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644513960) (lf 7748515291257270468616) (lf 16644513960) (lf 16644513960)) (lf 16040943787) (lf 3482023)) (node (node (lf 103364630364308) (lf 860285395295158292) (lf 103364630364308) (lf 103364630364308)) (node (lf 98530627489893313900199942) (lf 7453223277486374420500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 139104933028053) (lf 954848888546885656))) (node (node (node (lf 11074084997) (lf 1080956277062205480) (lf 11074084997) (lf 11074084997)) (node (lf 128104447402121) (lf 891813887665029176) (lf 128104447402121) (lf 128104447402121)) (node (lf 12618104422856248573974) (lf 101166210285606) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1056889)) (node (node (lf 702640716170477700) (lf 136347495497772) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 64325255864341) (lf 9002677715489687502856) (lf 64325255864341) (lf 64325255864341)) (node (lf 2007269) (lf 8560181064089500958776) (lf 2007269) (lf 2007269)) (lf 3522881)) (node (node (lf 5838675991) (lf 666607518017028104) (lf 5838675991) (lf 5838675991)) (node (lf 1548349) (lf 90169349013516) (lf 1548349) (lf 1548349)) (lf 16175194347) (lf 3416479)) (node (node (lf 1564815) (lf 11006631972) (lf 1564815) (lf 1564815)) (node (lf 7181295691) (lf 134150351650836) (lf 7181295691) (lf 7181295691)) (lf 16712130743) (lf 4832198680))) (node (node (node (lf 13355786375) (lf 963862685005971496) (lf 13355786375) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 945863686705791044) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 104576584825608357357961242) (lf 101167015591986) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3490065)) (node (node (lf 11745222791) (lf 7822257252446690033710) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 6789149491433807593480) (lf 100617327796375) (lf 100617327796375)) (node (lf 16040911015) (lf 909834883042984004) (lf 16040911015) (lf 16040911015)) (lf 3408207)) (node (node (lf 6107144219) (lf 105012488011784) (lf 6107144219) (lf 6107144219)) (node (lf 16912982202) (lf 107761535320076) (lf 16912982202) (lf 16912982202)) (lf 202318730371176) (lf 79167790186512)) (node (node (lf 1351717) (lf 1098983323445657636) (lf 1351717) (lf 1351717)) (node (lf 12322920488879339913230) (lf 9003056024455457079316) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16712130793) (lf 1080980466318344216))) (node (node (node (lf 79791760605869319544422404) (lf 9298122875837170237480) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403384971431) (lf 111063492952138) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725718556701) (lf 134153036005436) (lf 68725718556701) (lf 68725718556701)) (lf 3359007)) (node (node (lf 5570207763) (lf 138546787188788) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 127552476479496) (lf 66524279136281) (lf 66524279136281)) (lf 132506789404841) (lf 3391835)) (node (node (lf 18143888187405) (lf 882810539720867852) (lf 18143888187405) (lf 18143888187405)) (node (lf 1614019) (lf 8560136003903971360780) (lf 1614019) (lf 1614019)) (lf 16309182643) (lf 8855193839290336739344)) (node (node (lf 30239724199943) (lf 12819300408) (lf 30239724199943) (lf 30239724199943)) (node (lf 102158438002440724053245970) (lf 6789203550022498926628) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846315707) (lf 837755296490553372))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 981870486713892892) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 13288333382) (lf 96218610196615) (lf 96218610196615)) (node (lf 8043744303020015894674) (lf 9002812838871671652388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2072701)) (node (node (lf 92368171745412) (lf 9298239969427482083368) (lf 92368171745412) (lf 92368171745412)) (node (lf 8781505959233624260750) (lf 1044950569250971730) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 843877) (lf 127556503011396) (lf 843877) (lf 843877)) (lf 3260709)) (node (node (lf 14161191059) (lf 1135023662652096564) (lf 14161191059) (lf 14161191059)) (node (lf 66524279119897) (lf 7231952413996934955016) (lf 66524279119897) (lf 66524279119897)) (lf 1080992019110461608) (lf 3162467)) (node (node (lf 51131384569869) (lf 945860934504169484) (lf 51131384569869) (lf 51131384569869)) (node (lf 5704851525) (lf 8560181039900245147660) (lf 5704851525) (lf 5704851525)) (lf 66528305913909) (lf 954842291477250064))) (node (node (node (lf 1409359877) (lf 1134992876326420508) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 909832140035276850) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295916741) (lf 8560181053094384680996) (lf 14295916741) (lf 14295916741)) (lf 2056439)) (node (node (lf 13624500363) (lf 954863182198259756) (lf 13624500363) (lf 13624500363)) (node (lf 33538661834789) (lf 6051198663690790535176) (lf 33538661834789) (lf 33538661834789)) (node (lf 1876069) (lf 9002893911361545863218) (lf 1876069) (lf 1876069)) (lf 3424567)) (node (node (lf 117108525670547) (lf 1135043453861691464) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104750433446215706) (lf 9002902895471056437256) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 16980517093) (lf 3309941)) (node (node (lf 270351) (lf 882786897200971796) (lf 270351) (lf 270351)) (node (lf 1035945575865442498) (lf 91269397528596) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1135043461982863572) (lf 819747494782369816))) (node (node (node (lf 11074183301) (lf 92363808997416) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 1044940129259290680) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14430036119) (lf 8560136018197622521894) (lf 14430036119) (lf 14430036119)) (lf 3285391)) (node (node (lf 1171471) (lf 1117009263874179116) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 6789140484234552836104) (lf 1499191) (lf 1499191)) (node (lf 15369543845) (lf 7453367414664683094076) (lf 15369543845) (lf 15369543845)) (lf 3293509)) (node (node (lf 14429642887) (lf 9127583752) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504365) (lf 7748371178268217606156) (lf 33539064504365) (lf 33539064504365)) (lf 16040943791) (lf 3383707)) (node (node (lf 2214797329) (lf 882810541331480612) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576127045770) (lf 9002812830075578630164) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16577650871) (lf 100059182432280))) (node (node (node (lf 13356032135) (lf 7822347321140702724136) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 1098986074036666436) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 137453652033738) (lf 107764488110136) (lf 137453652033738) (lf 137453652033738)) (lf 3293461)) (node (node (lf 1224996691971784716) (lf 954863182198259764) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 9076653869361651925142) (lf 7231889363602151653384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1908841) (lf 1098987168514932806) (lf 1908841) (lf 1908841)) (lf 3195219)) (node (node (lf 12550643867) (lf 860268902083624972) (lf 12550643867) (lf 12550643867)) (node (lf 1564855) (lf 127552744914956) (lf 1564855) (lf 1564855)) (lf 7852679251) (lf 702640709660016656)) (node (node (lf 88255274414894044026257412) (lf 11409285162) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893165199) (lf 8560036937906308562980) (lf 13893165199) (lf 13893165199)) (lf 16712114361) (lf 756690504137375772)))) (node (node (node (node (lf 1335429) (lf 819740897712701468) (lf 1335429) (lf 1335429)) (node (lf 100617059360903) (lf 14093639762) (lf 100617059360903) (lf 100617059360903)) (node (lf 1744981) (lf 9002839860469435924516) (lf 1744981) (lf 1744981)) (lf 14020102025499227422780)) (node (node (lf 2885787659) (lf 954858784151683116) (lf 2885787659) (lf 2885787659)) (node (lf 92487031319405306755432466) (lf 134153237332060) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 106994141370981130044981282) (lf 115462277578826) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211559)) (node (node (lf 14161240211) (lf 1135043453861691444) (lf 14161240211) (lf 14161240211)) (node (lf 66524279021593) (lf 8560117987306438590472) (lf 66524279021593) (lf 66524279021593)) (lf 1925227) (lf 3178857)) (node (node (lf 85837127663781805736230924) (lf 860277698713649172) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125357547602052) (lf 9003056020057410568204) (lf 125357547602052) (lf 125357547602052)) (lf 112434528969722038816768052) (lf 1116971880478572560))) (node (node (node (lf 2483134469) (lf 9150666010240467468316) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 1044940128856637490) (lf 57728185999369) (lf 57728185999369)) (node (lf 16443416773) (lf 9002920925262728740900) (lf 16443416773) (lf 16443416773)) (lf 2023615)) (node (node (lf 24740957921293) (lf 954865381221548076) (lf 24740957921293) (lf 24740957921293)) (node (lf 64324987412517) (lf 6567707497755597504520) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852564549) (lf 846777891189915704) (lf 7852564549) (lf 7852564549)) (lf 3391803)) (node (node (lf 116558702747794) (lf 9298239993616737894484) (lf 116558702747794) (lf 116558702747794)) (node (lf 103916399583387) (lf 1098953083654471688) (lf 103916399583387) (lf 103916399583387)) (lf 16913400042) (lf 3449251)) (node (node (lf 188431) (lf 909808494965243924) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 103364025614356) (lf 57729259987013) (lf 57729259987013)) (lf 2023543) (lf 963862685005709336))) (node (node (node (lf 1006706695) (lf 819747495990444072) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468488) (lf 891817742196850748) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1761493) (lf 108863060230186) (lf 1761493) (lf 1761493)) (lf 3178761)) (node (node (lf 3154239499) (lf 1117024657037197356) (lf 3154239499) (lf 3154239499)) (node (lf 11437512781245968597014) (lf 7453223270889304653832) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 7449927719) (lf 909830484996472892) (lf 7449927719) (lf 7449927719)) (lf 3342663)) (node (node (lf 31337759285257) (lf 882810539452432392) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107765) (lf 91268860657676) (lf 8389107765) (lf 8389107765)) (lf 8855513644349823500462) (lf 1116985074618228776)) (node (node (lf 319523) (lf 909832139095752740) (lf 319523) (lf 319523)) (node (lf 5033730061) (lf 846758099980615700) (lf 5033730061) (lf 5033730061)) (lf 66528306077753) (lf 136347495333912))) (node (node (node (lf 13745036271621) (lf 8043735271623384268840) (lf 13745036271621) (lf 13745036271621)) (node (lf 33538124898317) (lf 945864779774967878) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241869909) (lf 127555697705016) (lf 6241869909) (lf 6241869909)) (lf 3424537)) (node (node (lf 9731956877) (lf 1116994970222805044) (lf 9731956877) (lf 9731956877)) (node (lf 3825655861) (lf 101164197019656) (lf 3825655861) (lf 3825655861)) (node (lf 62129453998121) (lf 9003056058540317540434) (lf 62129453998121) (lf 62129453998121)) (lf 3391829)) (node (node (lf 12550627467) (lf 860280996711710732) (lf 12550627467) (lf 12550627467)) (node (lf 1441222253529727008) (lf 7748461250260765179916) (lf 1441222253529727008) (lf 1441222253529727008)) (lf 16846332147) (lf 756683905188560912)) (node (node (lf 1026913085091496068) (lf 909832139498405930) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695889) (lf 97867541135396) (lf 1695889) (lf 1695889)) (lf 8389615675) (lf 8043537106642709839900)))) (node (node (node (node (lf 1335431) (lf 1080949679992504348) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 15570108511) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327135158341) (lf 9002857874867945439268) (lf 64327135158341) (lf 64327135158341)) (lf 139105000128700)) (node (node (lf 9597722763) (lf 113254932578348) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376620322978) (lf 76974940848136) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1876163) (lf 134154512400466) (lf 1876163) (lf 1876163)) (lf 3309867)) (node (node (lf 29139004497941) (lf 8855392018564662329398) (lf 29139004497941) (lf 29139004497941)) (node (lf 136351858475176) (lf 7748479262460251439112) (lf 136351858475176) (lf 136351858475176)) (lf 1925323) (lf 3285391)) (node (node (lf 103914386137229) (lf 765693306889125908) (lf 103914386137229) (lf 103914386137229)) (node (lf 47834058006599) (lf 6936714443421567451156) (lf 47834058006599) (lf 47834058006599)) (lf 136905641320661) (lf 756690501989793816))) (node (node (node (lf 4630814725) (lf 954855485616783400) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 882810542673657912) (lf 128104447402149) (lf 128104447402149)) (node (lf 1098995421161226388) (lf 1044925280483508260) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8658067569)) (node (node (lf 86321394720907) (lf 117653516124204) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524332597) (lf 7305577260705321746440) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443580645) (lf 882806688208945208) (lf 16443580645) (lf 16443580645)) (lf 3440961)) (node (node (lf 1237015) (lf 860264503768612872) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029082) (lf 6789068428839538032652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7584211023) (lf 3219847)) (node (node (lf 1269903) (lf 1044916484390510612) (lf 1269903) (lf 1269903)) (node (lf 1477237857281671176) (lf 115458653700116) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 16712130803) (lf 1134999473395925016))) (node (node (node (lf 9597689991) (lf 837761894499958824) (lf 9597689991) (lf 9597689991)) (node (lf 32438613270539) (lf 891820491177246788) (lf 32438613270539) (lf 32438613270539)) (node (lf 16644751572) (lf 7305793452179133595690) (lf 16644751572) (lf 16644751572)) (lf 3375377)) (node (node (lf 11745239183) (lf 954858784151732270) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 9002749773083725561864) (lf 101717107859607) (lf 101717107859607)) (node (lf 15638257863) (lf 7453376426261984362564) (lf 15638257863) (lf 15638257863)) (lf 3342667)) (node (node (lf 10330428900450345582600) (lf 909832137216704520) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570745373) (lf 765688908641288204) (lf 68723570745373) (lf 68723570745373)) (lf 202317723713640) (lf 136352529055796)) (node (node (lf 1368227) (lf 90166329573412) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 891794096254402580) (lf 1695823) (lf 1695823)) (lf 136905775554793) (lf 116553870278680))) (node (node (node (lf 40134926082057) (lf 8043744278822639026216) (lf 40134926082057) (lf 40134926082057)) (node (lf 25841409253391) (lf 1044943972181205062) (lf 25841409253391) (lf 25841409253391)) (node (lf 68725718605853) (lf 111063291478076) (lf 68725718605853) (lf 68725718605853)) (lf 3440925)) (node (node (lf 1204243) (lf 119852807815220) (lf 1204243) (lf 1204243)) (node (lf 3825655833) (lf 111059801817096) (lf 3825655833) (lf 3825655833)) (lf 108807751456828358694338600) (lf 3473751)) (node (node (lf 1286173) (lf 860285394758287372) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 7231970430594467725324) (lf 581699) (lf 581699)) (lf 16577880243) (lf 7822176171160722800656)) (node (node (lf 30239321546759) (lf 1044928579018416170) (lf 30239321546759) (lf 30239321546759)) (node (lf 50033618231379) (lf 108862657576996) (lf 50033618231379) (lf 50033618231379)) (lf 16980599003) (lf 783712100156801052)))) (node (node (node (node (lf 1335443) (lf 9297996768450533867548) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 860290894866645042) (lf 22542605918217) (lf 22542605918217)) (node (lf 51132995510293) (lf 882795693092667428) (lf 51132995510293) (lf 51132995510293)) (lf 1007727)) (node (node (lf 11476787339) (lf 131948911951916) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286643) (lf 7305541231908302716936) (lf 33538930286643) (lf 33538930286643)) (node (lf 1990891) (lf 6936804531906789441586) (lf 1990891) (lf 1990891)) (lf 3408175)) (node (node (lf 83418980840616371656237074) (lf 981901273039798344) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1531963) (lf 882780299929878536) (lf 1531963) (lf 1531963)) (lf 16846250187) (lf 3506545)) (node (node (lf 103364630364300) (lf 801722103908155412) (lf 103364630364300) (lf 103364630364300)) (node (lf 98531217785703672605851654) (lf 7748371182666264117268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136905641205973) (lf 1080949679992307736))) (node (node (node (lf 13221568645) (lf 1116985074618040360) (lf 13221568645) (lf 13221568645)) (node (lf 101716168319113) (lf 909832140437930040) (lf 101716168319113) (lf 101716168319113)) (node (lf 14430134471) (lf 103365233573926) (lf 14430134471) (lf 14430134471)) (lf 1056881)) (node (node (lf 79174300680324) (lf 138546787188780) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538661720085) (lf 6125057697579801018376) (lf 33538661720085) (lf 33538661720085)) (node (lf 1876165) (lf 945857082992246840) (lf 1876165) (lf 1876165)) (lf 3547567)) (node (node (lf 5838921751) (lf 860277697908342792) (lf 5838921751) (lf 5838921751)) (node (lf 4094124085) (lf 6789140486433576091660) (lf 4094124085) (lf 4094124085)) (lf 16175194343) (lf 3441021)) (node (node (lf 104463940632718) (lf 860285396368900132) (lf 104463940632718) (lf 104463940632718)) (node (lf 7181393995) (lf 6936777493816350752788) (lf 7181393995) (lf 7181393995)) (lf 16577880279) (lf 116553870049304))) (node (node (node (lf 11208351879) (lf 981877083783888936) (lf 11208351879) (lf 11208351879)) (node (lf 102816082649227) (lf 945863680263340100) (lf 102816082649227) (lf 102816082649227)) (node (lf 104576584825608357357895706) (lf 103366038880306) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3522833)) (node (node (lf 13892968591) (lf 7822347324439237607470) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 6936723444023752441864) (lf 135801968418983) (lf 135801968418983)) (node (lf 16577781959) (lf 8560235113882099269700) (lf 16577781959) (lf 16577781959)) (lf 3457359)) (node (node (lf 6107127819) (lf 74773166784520) (lf 6107127819) (lf 6107127819)) (node (lf 138551150198940) (lf 108861046964236) (lf 138551150198940) (lf 138551150198940)) (lf 16175194345) (lf 79168327057424)) (node (node (lf 29140078370853) (lf 12819152934) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893198023) (lf 91270471270436) (lf 13893198023) (lf 13893198023)) (lf 136905775456441) (lf 1135023662652096536))) (node (node (node (lf 92918464454791) (lf 8855419032465845207080) (lf 92918464454791) (lf 92918464454791)) (node (lf 855780147877691534) (lf 1044946171204460618) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8389369885) (lf 108864805060676) (lf 8389369885) (lf 8389369885)) (lf 3490079)) (node (node (lf 5570453523) (lf 954876376337989684) (lf 5570453523) (lf 5570453523)) (node (lf 3825639465) (lf 134149546344456) (lf 3825639465) (lf 3825639465)) (lf 136904835915945) (lf 3490139)) (node (node (lf 33537319477269) (lf 891817738975625228) (lf 33537319477269) (lf 33537319477269)) (node (lf 1630403) (lf 9002857861673805905932) (lf 1630403) (lf 1630403)) (lf 9224480056519836713138) (lf 9150341744470226436112)) (node (node (lf 56628540203047) (lf 12819333180) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020455122562727954) (lf 6936777502612443775012) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846250203) (lf 85766739165212))))))
set_option maxRecDepth 524288 in
private def p20772 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b62357c73d0d5d1a6e39e869a8c4b1d1c312464b8e8e192a378c7470de11b6e3a386da8d5b1d1c35646a58e8e1a92384c7170e491aae38b86aa8e0f1cd438346418e6a1902372c7350dc918963a28624891f1c2424747078e0e123a340c70d091d19fe385848e836719fc0d9467d8d0206ca325c67d0365001e32580068c93192400346418c82001a21dc483087510f6241843c87b312141ec43dd890a0f721ffc37b07fd369e1b28daa87230df41c84083846a020a1c9c37d072536861b28da087070e0c6d34d898a2236226b3c3811acd04be0ea812e9ad70e046b5438f86fa0e3a697c3691a5d34860228d0e9a2712e46894d1986ca3482682c0491a310a061b48280850f0da414341e983aa07a20f5c1d503d509860ec826084cb0764132426383b2098a1c6c37d07190e2e1be838a87970e041e543c587020f121e1c381078510360ed8d0485cb0d9c17242e986ce0ba2175c36705d510161c1840486770d9419d433586ca0cd2199c3650665085e0eb82168427075c109421983ae0862133c1d904cd0a560ed82948533076c14c4407870610321d6c383080d08460eb821086ff0dfc1d642e386ce0b8a173c36705cd0a760ed829c852f076c14b429b83b60a6a134c1d904d10eae1bf83aa874f0dfc1d343a986fe0ea21e3c381078d0f261c083c888170e0c2054cfd870233f26e0c4c11add364e0ec8d929abf076c6af4d4786ce351a21ac049086919be397866e9b7f041c0994dbd806a0e226ddc49d0b491a4e39786929b73095447746f98e0a1be2353c72f0d4d07be1088213001212440f74db78cce1c9a6dac4e109b217aa6d9c5250a4e12926d8c0dd01b600821c4c375071136765dc8c7903022d92427cd9d0f520bdc4274d9d86123672204c383081136be24880c49b5b05c406981be8cf71afc33d445d82c217c41fb845c9b5717e419a4391807e0e4229fc4d90a1114f629f853d09491cb6397872c95370c2c18682f90f4d215642a8a9b030a061c5494a9b95760604550485595662a6c0c18b18881315f420447d590aa1f526d4cc89177a106464b44098222102219bc365066d020e01e805b01051a66358869890ab0c2417b88548fab1f5417a87b49b4f041c2054da589c21374319428d83a60a326d1c383020e10226d0c5f9066d367e1c184089b3b0bd43e847138e26194e38186529b370dfc26b83aa9b33075c26c821284f7032c13d433986ca0ce26cbc3650bf20ce26cac167033d364e29180a704cd364631a85850c190a161b4828483e3075426281f09b1f12ac27b4d8d8502362e2a58547094909760e8808f04b9340e1da84ab071123a66818d8b05ee0c344744d8b9a061f3c17c87c69b13074404a825c9b0b07546c246c78e061b1a6c3c0fd00660b1420d8d3d1a6e0482333c7030ccd1ba625881cd0dd21b9438b87350d0e1c8c0f2830f0b1d361602181f09b07179c18e4d81897a18542d24b2f8d9219a63588668963f2ca45978417163d35fe08e818a9afb14e406582789af70d4c1b84d798c720dba6bbc1ed0c6535d62ef86328d431cd43504d738ca21b0a6b8c4bb018935be02180c49adb14cc0108163037d1a763a3869c8ceb1cf433a46d38da61b6a0f6c5f50be61292062c1d503d90306060800b018908560eb82149ad702741e34d6982ba117a6b3c09d079135960208d1f0041358e1b286010a7a18ca6b0c3650c0618ca1c7c049071d357e2be8111053135762b684a50b7216a26adc2b1084603ec0914d59895a07926abc07b0e6f1a14328c7370ca1355607980bc9aa717e43194d518de21d1c3354d4f845a078a6a6c6430d81352e24b8491075502ee05d8d49832206fa6a3c5c702920b9a6a2c55107e5350e009800b1a8303cc0424d3f883603f40914d3d89620b140f34d3b86f6159c07e83fe9a73048c69bc6870ccb1c5c33245d78bae18ca69ac13d0b6205542ea8d338ce21c143984d318866022a697c543050934b609d85b3059e1754695c6a50e8e1caa09ac5f708d504be25d81ea811704d4006812e8113022c00480889a531414693c5dd0c65348e1c08d229a4b347c0954d238a46029c1e34d218c020cd268fc103020206fa68ec1d5098207c268dc6a10e6a1c8a141c369050534062a683ea8d23076c680464d8c9a1a42369c7470e311b2e39a86d28c87190c365443586fa10d234ac7350d291b5636686d48c8f191c374471189960e7a322c6450e211b3632286cc9a330df4218838c9a2f0df4263838e8d1f1cdc3474435898610d268ac37d09720e3a21ac435072109fe1b4827e9a2710c4688c37d07211a3639a868c9a1f0df41c74d0d83aa07c232dc71d0cb514ce0a18147004114be29984930a5d342e0a28141004134262fb816908d5341e06580e89a0b041414c45ad80fe020401045a78b5a12542d34d0386060bbc18087d49a0304142b9829899ff06d40cf4cfd82ca05a41e44cfb836e067a67cc2d10631078e0e681e28527075c24e8293043132865fe8ca119f2305c1508ca497fb2ff415b829f0566301a67bccf7056e0acc5fd4cf9854a0aec5ff4cf597e60abc62f4ca199ea2ff665082ab05822ff2650cc0f054e328267bcbf1058231c267acc09193e0abc659405f80be018c0df4393808a0e4a679c041026500966798cf5004a00a45994cf599e62a9c0178a9299e7009c01680331529) (ReplayFast.packedGroup 6 0x11aa71bc0d301aa008271acdcb06e538ce2e282ea9c6316d409f82ce9c5f04f42d8843a9917322c1d88c869c5b08a45fc4e2b89660e220adc34902b538a65778c6f045a2fc22a9c72d0e1a175431085529acb026c0ec8d648ba316cc17e85d09c4f0bf409d85b3059d389627588889c4305242264e1f8b62174a708c10f021606fa043c00b0026021a707c0090026030a6fdc1c9069e18e4180836e9baf18e42f684731bad37e61b28167037d1e3e039878e9bef09b44dd4dc797e62d6c1368c4a9b731abc6504d7f813635f628c82648d67059c6d045f18ae616a2286c1cb1afa18fc34e86b306e511c60ae84711afd0c9e2f883268a17142c248850c9b1b0dfc1f54d87897a169254dc051040517be2a685ee921f06ec175490d80e60552171c03b010905060a082e2824f058c093819a8d5f041414a469f880e10da2f7c0df05090c9e12a8d7d0bde0c9a33dc015025517be357869e82b7056c2f7867b0319240602884cd0cfd23be102828104fe18b40dd82e891b3037c6c648a183e6139c12748199a3e04c23e7c03f07191d5e33786b706e51d5608281308e87099413085230e851c7e01e8d1c8e331ac422f46e186e206342aec6790d750f666f9838884f30f641f88278841f083c148802084f3371c486863f07b20fbc48085370f9e1d5c3aa827911b20da406b88a11c42156448787210d7a37341a88341103223bc0b38d950bf206fc19b819d016e02e42ae861684f30f641f7890101a2243431f8537114238842ac890f0e3e1c64370869d04f1242e0b181650b59242605c8d6c91f7058c0b280208f1f04ec0aa469189de01d42ab8a9b01d5196e08482dd053118666fb80e88abb342c34843db82c6049c0ce43d98f1e072c6c388a10aba0fb447d89010166033407386570cb61a7436d86b91baa243c13c88d906d2150c48583d907b60e5c30c89091bf60dcc1a088e911de171c6a942798a7609e46fc8db89bab18e41a98dfa8abb22843e78d870f1e072c4868e110c7e383c70f8dd51c42243c2ae834111de059c6d085f9033a041430b80411c4710cc098455d83960dc46f486b5019a1a6c48082730a9a1572710c6070a5d387e3e78b5b068236544774e1d820e10ac0984b6196ca2d741e68b609bab031c06f8dd51a05386e2df86329c330eec70bc53b07b515de2bb863284f314ec13c4e15808e3432709c4f70c8a1a12708c78f11b2243431f88a11c12383e059878e992301740424c8199220f4c1e88c80992332141e78c909c0f190434181e69b0f20643c78d87121a0fb4480878f0f9e20640588e0711de0d0c706c0c116b5381e0e180cd0162039c32d86b91c16243c32b86db1bf218647038de89c170d5431c83709b0f381c6c34e09819614e46814e0786a22282702c0cb01cd380e31483389c03056c2f783269bd7146413147cf8f9e0fc46f5878e9baf375c1b84dff8e161ad26f5c1cb0f9e37ac1f68901019a37fc30c8639121e228405980e70cae1b6c1ed890b87720eec4858ddb8bee376a6ffc7cf07da2404066833d114237ee0e580b31bd1379e2f68dd79a7a1ad23e7c90d0c7e0cf43e78dd70ab11f3e48687cf0f1e14dc1f789008f9f1f3c6f381cb067a24346e686bb0cba03ac05988a09bf317e46fc4deb9bd637ec1f8890c9bfb01141c64dfb9bd6206419e83ef1bc624026f5cdeb121a0d8c40c88a10f1e02bc0e1833d07da240406680e70cae196c36d86b906b60dc42fc86191bf30f6c1dc83bb0e86242a6fbc66f0cb137d60d68de89be71a2c3644de38a6e18fc6f14df186de37be33881549bdb03441ee4deb867a1e3c40c8d879b9e1aec32e81c51b0e23ec03987ce9bd30dc46e580e69bcf01cc47d4de58a72378e6e78de19b5615623a1c17308d919ee307867b0e85377e25f838a9bbb04f40aa41eb898207aa6edc16908d93766271837e9baf1c8435e8dc71b99375629b89009ba705cc301846c8e0319cc3804dd18d721c342ab455d84a60a0a2abc55d0c32155a6e7c1c51b9b18fc1b84dcb8cba1aea6e4c0d70505371e0e487ce9b8b060c5dd4dc38a6e0e5c1ee4dab8d7a1c826b8c03d1ae119c633886ba8ab713bc29b855a9b1b15341414d87816203aa6b4c4b90715356e32386c49ab3089c5fc4d3d8e16183a696c5ed0c1d1a6634c86809a0f015c02c81be8cff192433f4d0381ce156454dc65f0e411f5606680e883d300f40f4474797ea12bc5fd4745882e2ec239fc54305011cf6088857d05351cee39f866f02a902ee02080ba8e6b0da46c646e985761ba2397c2fd1a591176240845c8e4b00ac681471d95361f5238dc1cd1b0d1c5e2408d688e230ddc3884705806634f2381c1cd1ab11bfe01a8d5a83c307340f043c186f20f0235fc1cb1a0d0e6e1bb839a87430ddc1d04203839e080a100c1cf040107960e681e483cf07340f3428f83a60a3a1fec37b07f90e761bb839c873f0ddc1cf43a386ee0e8a1fcc37b07f110061bd840087f70dec1fd445f8902117a1edc48507b519f635f867c8d7b1afc35e46738d7e19ca32fc6bf0cbd06ce38281b28cf31c1433c46e18e0a1b82358c7050dfd1976382865c8ce31c1433840078d62001a345c6b10d15195635886548c931c0c32446eb8e061baa386c71d0e351b7e38e86de8deb1cbc37a46d18e5e1b42385c73d0e751bf639e86fc8ddf1cf437746d98e7a)) (q (ReplayFast.packedGroup 6 0x12cc4ec435f87420d7c4ef4a35893614a2510c0ff0c8127d61b28367020a0a724f6c0f305c5253e09e8e1f108b34cc0a8458b8a2e35aa1afc35f13750ef6723884486bf0d7c74d83670c5e0da41de858b14ea295c53c8375006e253c2e585eb1d5e254c11683b503ca1a2434286c70c8a1c946c7840f082e108c2648a6d1352086408380090261253e74d836704f2173c18c8a3a8b17162c4a78a14938b0d9c18a494f86ce253c4e285cb13da086c18a49ed806e3aa40f249c586ce0c624dfc05300f9253e1d7803706ee0d9c31785eb04f2253c4e2822d03ca1a24363872511d226fa4e2c9650b9e252a4a7c0371c86086c0f286890d8e0e244a789bf94961074522494f84f2173c50c458b8c5e298c533858b129e3abc51b85eb0e6f173c13c46c58066053c1148736877b16041af8a011d420ef436283b1137e27144eace8713e927161b2846b1383392452949bf806e0dd425e8367045a079470986850e4a19142078e5f0b960c642d488e90ae229142088a428d8b01ac2c08ea1006e0dd41af8e9b14ea08b41da81e50d121b1c392840f1d0e27b473884bd1d360d9c1b4846b149e18542d58251093a084a235c365064223aa1dece9b142a281450083bd043608ac7218e7112950ef61d78e9d006e0dd425e81cd0c5606e41b3836903ca1a0c34486850c861b1c32283891cbe103c2e585a9093a159424f857104321c1c235804d0026016c1cf83c9077a255a2c5c4cb06ce08b401483b303ca1a1432284f70b9623a418c8a3686bf0d94752835f138e288475582a714ce3924526435f9d4a3a6c1b38a3513b2272c4df83af15162704757893f00563ab44ee856905620aac4c789c506be181c4ea841d07121b143848e670b150d7e1b2835e9d5b28d475289bf151639c44e0442d8ae2041c2168d9e95170d9415282a3053e27744c789c50c2a0d7e1af819713aa0f4c4b54a3586ca3ab475082a7055a0a845458eb106ba28d2759c009002a04c2758c615146b39c451a4eaf8472390a545ceaf006e3a6c53c8a9114aa26e452584cb075e391411c896500a62a2c1c4840f0116065c54783d313193abe10d8e4304360d9c7578315148d3abe11689449d433a9474d8a331d4228bc757821b045a390c4a44eaf9d6200dc75781e29d630d9474389e904d6392450f4eaf875e12f434486850d8e19141c48e5f081e172c2d48571145210445154ead9d4a0abc4fd4e4586ce3912755c9c7055e2882754c6850c8a397a1ecc3d903c93a9e029814f00f93a961b2836706d20a5c14a849d002a0862750c36506ce3a82751c36506ce299c7408a209d4328947408a789d3b3a6c1b383690992132c10c805b12a5384e01484cb07660d9c36486c30d16191438184f70542172c18c89fc9a8b0d941b48d378a46029c1344a8b86ce1b2436186550d16191403e870309ee0c1c2e5831914950e8625f83a093df172c18c8a1c939f190434181e4935b126c1e343a193be0e2c1d08d0e8e2312b47098702864b0c946c4464f81f60ab469b43a1881e3a6c1b2836706d20024005800d0046012401f804b008a084410c821b0936127426484d904d20a7438883a114ea27b44d489cb144a12b413680fb055a078c34486670246060c53843a186ca0da413483a1136a24ec4c78995095a0ecc029826d03c61a0c34486850c86194c322839f00f613d41eb80e11a890e861b28367053a0da4134840f074224fc4a1894904da03ec15681e10d12199c091818312b90e861b28367053a0da41348e9d079226b41e8809113aa0e841d98a8a87430734029837706ca0d9c14e864f0c8619041d080fd01f610e42038a2893171a0c34486410cce02b4091471186ca0da4134898b12ce25fc4bb893712d63a841d982ad00a60f1c38183d70d06190c38846eb8dd61a22327c64f0d0601ec0598e3f03c60ab42568a2e935b26b453489ef12ae273c513837703a209b40478053055a03ec74f8e3e9d43262c4b3897f12ee260c49b896b12de0ddc0e982ad01f6014c04a87031d3f19243444e9d8c5606e4213846a9d370d9c1b48e9989c6019c10c4e9780660ae40a78d369acf145c6b34e95810a004c05e439b89960e6a749c05d06fd3a46261838a9d1f05dc30383608b4715c42d1457d86ca0d9c088857d05393a3628b85289d1712e47254e8989720e4a689c0491a2509861b2836904c1131e02584c71a2122ae17b88aa9d0f0d941b48dea8d4715a407d8e87051a1a8c35086670e460484186858e9d0f0be417b8e85824236dc2c74e83832e0d6a740c573052d39fe2608d849cfb0d0c4784e7b808e347273cc019026139de1b38e758bd20c62739c4b70b5139c61b38e6f8bce0c62736c811068a206a130c09b04c139ae01f8e69897e343a69bc1211a6e1c0a733c5cb063139961d984cb00a60e82731c4c30721398601981211a6e079272fc3af0996363a72ec43f1b45396e21f8e5989ae0dfa72bc56b01fe0ff272ac1070261394e261842f072139461b388e591ca0bdc3e44e4f83ce163c726c7090d0d391672283169c9700fc6874e498c2a0d721c1c5710705391e17a82f70f4939161b3862f062a17aa721c36706d2016c1084e41869e35e26f9cdf303c5100e24e83ab080611322bbc57b0aed38fe01981e09c7b130c6904e1781a2385a71dc5b1027a10f239bc07d0e6e079271cc1730c06) (q (ReplayFast.packedGroup 6 0xc844ca49f386ca0afc4768341113126d64da899d083e28aa2d5c4bd0b5526d64da8995083e09844f94a378bce169a4cac261132926d6153832106ca0e1c47549b18c7a174c1b989a18d7a1cca4c1c45b1205252e1b28e4891c70d941b388e30686203a4a1c64d0d9124d60a787a680f301e44dd8e7f12e501e61448079096612c4751407980f225cc1b28367052a24ce0068019017d194e00980be85e700e474a41ef801a06ce00c80bc80f3280401b86af0afa01340d982ed043a01e44d889a5137207bc20b856703ca1a1c384893480f301340d9821d140200dc15c81e50d0e1c241798943009a00dc070821d05720794344865300f224cc2b989ea9287108c4998565126b163c2e589c692670d941b3829685e7013401b821d0572079434486870e12199c34186e50afa261c07e8419024626944c6856707fe164423b89888367280435782f31306038401b857d06ce268449a89331286108c0d98e75150906ce16281e50d061b9407e81b30ace120c1fe4943934a0d9c73a8a90926700dc0ee804d03e6291c4998a43129610640d9805112a6292c1d884b71476178c26b8942926b268401b857d06ca0d9c49a8933148606cc7408a4a926b00dc2be89a513f224d45428a9103670b140d981e4934326d473b89a093f309144f8c36713bf17a418d49dd896a08d24d2c36506ce3a024c1c21b0e630d9c18a89fc8367159c20d80fd06f601340e786830d121a1c37286670e120ff41ff8d3f0242163c2c885b1027a17b423b815d038218d42ea8d350e62014435881b30c82024c22f407980a2053c03c46af86ca0d9c357495b83ca08744fe4943848e1422179c36506ce1abc17947018b9e163a179c9a50afa0d941b387011362259c179841712b50bce01b8375009a13341108367128624ec02883b50e4a1b0436486c30d1a1a2c32282030e06363c17985cb063226824adce811371250e1b28367052a005401c8d408e03269401b8375009a1334110857d039e277c38186830d121a1c33386c70e12250c211872507120ebc4c1870112b629b438bc03901e63242380c6e501fa159c69f81210e0e0ff41ff858f0b22070409e83bf0bda11d438b85cf0e0205524c1c6e5009a073c4c3893712fe03f42b3805d0e0e0ff41ff8439077e0ea41ef898292870d941b389431d0226324a1c037009a088438186890d8e199c4ee894306ca0d9c1b4809b04d2127c14b494386ea15f41b2836713e227e407e84190ae6048c392829d02ee250c00680191aa9277601b804d04421c0c2be836506ce27747408a8893bb0134266836506ce03f420c89dd052d27ae079896493bb15942b989dc93bf0d941b382c5052e15cc50c49dd86ea01340e786830dca1c1c1ff851108b2359c54049a585120d941b389dd0d5e3a8c16289a493bb15f452e837b12fa013426682210512073c1b2836706d20a5435782971d4603dc00c89a50aca127c019841b04d21c0c4f586830dca1c1c1ff851108b2359c52d49cb875e28124dfc07b0e2613d24d4c67d0df638ba4aec96f1a8a260a4abc4cb09e91c5602d82e288d715c46cf43a1896e10bc68841ef85760b144d0404d93be0d9c1b483a103de366411b823d08d6255c026895d0e2a00dc015893e8e2b0d9c1b48d99046e26ec38a82a11d4a27ea38ac4b306ce0da46cc821b03ca1a24363836706d2136410c80150012366411e87151c46259238ac36706d2136410c801500123a6c4d48a7907621c541c449a986ce0da426c8219002a0024711495d809a255c1b3836909b2086400a80091c46299a026c95708d601344ae498f8bc614124aeca670d330d9c4ae404d86ce0da46cc823d09b2086400a804d04363a6c4c7869912ba26e234cc03709660ae40f286890cce194c4d489cb024203ec07e89bf0d3225224e5c14f06be25924dfc36506ce15f414e8573151126a625982b913520e1c36249a986ce25744b2498f86ce0da46cc823713ba25762f188e892af11ac1b3836909b208640268d99043608f411b8e9b12ba28042578957139624fc4c783b10056053c21189bf1ae60e224abc2bb146e255c0a789a90762394251bc4af006e0aec0f286890ca61a644ab495d88d628041b3836909b2086400a80091b32086c11e82371d361c542578957005625741c486c90d1626ec4ecc2bb03c925761d88a71079a2754534495792ba0f344ab89d58a2e270625a85630a59254e01583891ae601ea38ac40f02611a6603e83b1140911ae1b383691b3208ec4fe435f896e178c11ac5630a0907be1d089df03de0d7a109c5110d3236220f7ca1503de2804109823313fa3a6c11a871508d6084c11989c113aa0d9c31781f112a527560158e9b046a1c5410982330436011c4fe89991d4e2812109c36706d208440048212938308d44a249538bd623a2109c36706d236bc1094715875e0ed44a9446b8caa1c5474d84c108d6086c11989c11476132c27a85510a5a145c52283cd147d270632a87151381271e1b388e893830d9c4e085cb11d12706235821b06ce0da46c784c9043200246864961893614c2235c36706d2084400480c483df271c0f7846b13a907be0eb836706d208cc0f7446b938e298c2578a911d3629d411a896107620d945238ea5145e11ac4e049c789562802235c29f08d508d611a8e4286bf0e841af89d9095a12ac4e349d994c6) (ReplayFast.packedGroup 6 0x5f6011821312b612c46ef840f04ba0b140038567097e00fc005817d04da09dc147c2c50962159c0c181230a62199c30387270b2109de2078b0115d6099c18f828f0d421c8c055417d804612c42078677058a07342b3803f0e0a1c6c34186890d0e1a3435086e50cce1c241ff83fd1a7e16442c78481027a05f40bc81830bda18d42d88b01051e0a3417e8d3502aa19ac35286ad0de2192c3128e311c0210f413b84cf04420c3e02a820084bb012401f8aac842703f4024803f000e002c07f8aaf127600341fa8abb07a22ae41e48e39053607ee2bb83e1078d04e625f8530815716443038530800f00fc0248517000e03f455c83d11575001e6ef895b0a2e127c2878567081e00fc025804900460034004837b000e2a9c55c81cd0962024409c86830156257416082bb05360a645598ab1063e0ca41688aab155209b412e81e304261a5c0fd86488273126c287837b0dca1c1c32083fd08720e6447140ab83ce09b428c8aaa800f145c01f804b12ce256c2588ddf000e0ac40e9850f0ace103c011837b02721c1438d86830d121a1c35086e50e0e199c384828d07fa34fc2c8858f05fa02ac0be8635099634d209cc26d007e14645714007800e25e425882c5009600fc4b7849b0a1e159c20784bf00460dec37687290d020ff42c785cb0156132c1cc898b0e0a0794136821b0a12146457640ab8012126c21c837f0a2e00fc59183d11649001e01189790962103c33b82c5009600fc4b7850f0ace0dec334868b1a7e048438281e502fa060c13680ab000e04e41a4848f0e12191c2c8858f07fe17b431a830f0e76183a1a4c21b093600fc00481fb0dd22c3428c8ae506922b62374c567081e00fc01180090dd20ff421c839906fe2c924bcc04b007e145c4b3496f839a074428c8ac092cf2b3c4b2c3d115a525764ae82af05622a9a4aecaaf058a2b124adc03f15fd25262b18529093614542898d7513b919de13886769223048c1ff86e50cc1238e1bf8ab691bb0b0413881e691b70b0c0c08d3e8d8f17dc233468f8a3214c233fc5190a5919de15f81811a72079a327c517078d193629183c88707132c1d98053073d0d2616882168647133454d43218c9a1a02179c3ef07550b2e168829885171bb4334812084d3171c7104261892612441ef83ab04ab004c1e341fd86b236520fbc019018506364bb81f7054206320fbc433131212cc01b804d03ee25740fe89870ae239c472e897912fe0b2410e84d100aa0794101868f0d0907f620880ff03f907de4c4862b03720ee42368383130e10444c1418d9ce225e20adc9bb00f2056c2078a01006e12cc0c6825503ee25dc4b3897b13d20ab407d81e70d12199c0918185131107de13481f7054e0ab44d141f793fe09a42598037081e01341b389b50d061a24372866704c20b244cc80fb024639bc0fb4269896600dc4ce8a1f057e26d4344866706420a2a130c1b9064509562598037081e06e412a82cb04d2287c1308a33136a1a2434386670e120bcc191c19d11c50bce1918a1f133a0c8450f899d081e04941b3834505e50c8e1b288928643061451542f385ee27bc2c94269896600dc20782691372295407d89b50d12199c0918185151d09a64cc89ff01f615a4259803704d226d2165c255096600dc4bb896712f627a44c680fb03ce15a4134c6830d121a1c35086670e120a3c37f83490b210636500815b137601e40c6894b081e095413486870e121a2433384b3006e0d941b3899906b60d740bb8607024603ec5198a1d11d2172c2c9428b881e048c07e8429145109a6259803712b601320fbc40f0852290c5228475064106364b989bb1402056c2078079129609544cc81f71456063451783cd13aa289a0fbc94b03ee286212dc9a10ba507de07d804d0ad207dc110821f142a27e44a242598ac614ba12bc72b0ba9095646d899d058a28ca0adc15b140107fe258856903ca0a34350868283ef00cc25881f703c9056e13489bb00f2056c4b3825500f225dc12b896f01f60ab4259803706ea01341b2836706d2239c47688d7051607d40f286830d1607fa12bc0fb055a09540fec04d06ca0d9c1b488e711da07f446b4255883e26220adc15b1332107c50841f9838a1b820adc15b132907de1b286890d0e199c38481231d1e16420adc15b13f506364ce8a33058a12cc01b8375009a08840f286890d8e0e2439283af12921c5c512415b929612cc01b8375009a236c4cc80fb031a088432781e50d061a2434386a10cce1b1c38481230e4a05dc0e081f70ad216442c7828f08fe18d40ad41f792ca27ac179418d9296266446d833d031a252c50c418d81f612cc01b8375009a073c1b283690ad2063438281e504aa07dc0fc81f511ba095c12c867e831b15a407d86830d121a1c35086670e120a3414786ff024216442c782c905960c8c0e0847f0c6a06342ea872d0ced07f612d81fc91b70abc15689b883fb12cc01b8375039e07d40fe89ce84ab0d941b383691222236c12a88a693e718544f9432181fe15ac1ff426993fe26ec03c81b9064225dc0cc82a713d228fa0ffc04d039e0d941b481ff03fa1a04320850f011a09a251fc3651477224c1a187f893d309ac743896e864326ec03c832114010c46164831084c309ac13089e893e712f428b8530936b079c135899584c22792190c365136a27cc4ce82a711da)))) (q (q (ReplayFast.packedGroup 6 0x299e6958a669a5b07141a6836e9a43075c0ea82468c4b18941274679893a127c2a7425b839218f47208479069e096c35a861d0e1636420c5c117069a07040c5836e88fb04640e4835508fa35e40c5c6b70d7619bc33c818a9a2f0c0413c4a3b94760d3419f87fc99570b9c17281450429096e1868dfb0b0a096a654c041025532460eb81db05c9062e0c581509903134c2824c298a2614b249fc549127d309e404835511a1174e31a85830ba53066699895a84af095c57246ad8392045c1a686ac91570c344554c05984e0ec461042578b621bc412b4c0389d613c441e4bdd83b2075c52d4bd994da1ee43df811d0f312f4e2d885d48c1b160c3064bc58c3a3642493c927124a161c47e4bc382361faa2c4c58904f12e6e0f982488ddf1cb438586ee884b11e41c3811b0b1210940a84b23861a0c0c3dc46ef8b0a2c8a212c4250dde19b25b0c0b10ffd2c9e0a482ea960704fc21d4aab96062aac40b4b03822e04644824aab823620aa536caab14da1fe2555c117023222624a7c94f0ef12a6e102824892df25bc5558b031875055e0ab8a9a9647182c30e85d296070ac41628c048def04f45728d5102a91b7e08d889e8ce704ec1cb85b5087a1bdc37d86df0ce6370c0d3815495cb04f457242cd82760b32580c46d08ce05b46cf4aeb8ce2256a572c3970b6210f2555c96f174525e64bc8aaa95b30e5c5e94ad78496081418c82508e5f13ac3974ad39bce35e2567c3b507663062388c4cb0e212b1668f814a8b6716cc17e85d48d4b072408b834d0d4a054a560c4d107452af6682842717b603f46764abb82920ba255cc68b03c51cbe31d872e951700dc0f2495d802a0212187c4d1061d06ae0868a8a82af07744ae8abd055a2c0a0a9c157034a054a0c5c1ab03152ade1d580dd04fd2ace31e8aae90a7214c177884a955f07246f84aab98522e6c1588c029553027405f444d80b211320f4c23f03d12a9e0b9833a950b019c10a406380c62a1254dc95d15ad2a465938b31075e2c82547c065088e0dfa545c32b05352a2631a85850ba506ce02081b2950b0b5c10b4a458016291241cc05312a51eee17c87ba906b20d441c883295030cbc1334839872e20e222fc36f08be1ada53cc39708791c4e0dd80f480f71c4c03d41b3832e06cc0954a759c22101a536c11b1005299e2d985d494c701746cd4a5d869e227a52dc0d704fd295e442830d0f65295644f83010f81294e41e883f09d620ca527c27d0a9d28fe51f88b1869e0cfc4584a4d84f20c043e14a4b869a2022523c09b017d29160098084948706dc07a4a3f91460d144494a3381e628be01c80be94570f846b54a2980ba0eaa513c0d701e9289607d893a834718e40d146a3857a1a8a107c1db041d287e0e58de88e0312a4380418d80f206321a4c415069107fe15781fe8cef00bc33b478f838e1e3a50ec63f1bc91ba625686e88e7300cc39c48e38956238a4f7c3651aa5236e01688da81a3034470c49eb8396381229fc23d0a7d27a61a88dce8d2f00a434b4323844e0c8a4e7c1c51c151c961ba872493730d741b18167067504ce68f8132936b00ec098453f896e178c29f49a389a613543194311843a0a8418842cd8b660b324cec2470976093a4cac09b012e0a0a4c5c0650751100e0da819a828700540a184029313136c1d5498780c206fa4c1ce2912ff08bc716497d81aa06fa4bdc0fb10a925e64bc82af055a2f624bccbc3058a32a24b7c96f19560b145e2496f855e0ab45ee4967848635c20c6c18d12f92596026821f128925862bb829a92b707240a8493f8a8a12923a0c6370ab11c6604d8266834711cc2f68d2d1bae1d040d18718927715a414648e3875e36f242ac0331a72079239dce1f0e571bc439547398572079239bc4bd1b02185424f852a8e4f009c753434985860d2238dc01907950e4e26183928d8b08b425682b91d2e000c3624707857a1cda382c41b0b1d0d260c2860906911ba611681e48cc739340f246518ca2198a370c49f092a14c21ecc03707b11ac614c833a8d5b0544352c67106dd08062668051044e080234bc4ad1a9d1a5625681e28d031464133466989560ed411684f68c9701241c641e7895a00bc0f34649820a0a6a323c4c50c4b00f4686439f80aa13441cf43498ace0d2469f460f89222582284c4bf1a410eb61c6800d0759133e24f8406891f15cc14d404b8096345a22fc72d0ba90e662628d84869336dc2c84047808e07c2192cd2101e90c7e31f836c851f0ea41d380090922343a144c2c503c909de28b83c284bb01741d4421388fe02c40e1863706aa37d437041fb8b6204f431e830d06e61adc33786f50e5a055421e83b30ba905f66408b6082f3075c0ea82488157019c6ec4007807e012c024800d0016377c4ad8007015624fc0bc895d04260a6c0be81fb159d084e56983f51c720f241e88ace82f3012c01f8049154e03f42b3840f0046002c0be8acf079211641ff86ed0cd205e20bec04b007e25920bccd3f03062b4a055c95b0ace377c2078023039a12c4109825d058a19dc0be8289015609b438286830d121a1c34a86e50cce1c241ff8d3f0b22163c0bc81830c6a17b430787410e721ac4356832508bd02ae0be80230426256c6ef840f04ba0b140038567097e011401f804900160a3c05586671a7e2bac133832910a902ae25887270155) (ReplayFast.packedGroup 6 0xa9e5e882a7178d372e6e580e49cdb207c7364e8386ca3a0a75ac2a504f10a762bb829c9d63103c757c08b1b853ab625e852c83f302d40fc4e85869a09e2488c4c104a123762b380fd1d09069e25888dc81d703f433b82bf09122442072c0e5034e03aa755c63b0d6e154c35c4ea9827619f2753c2b117f51b4e36980d08eaf07243ab4ca78a2e0f224b5c4ff0a0212920c6c18d12d52b1656281be97ab07745cc8ca7055a2f5255fc4ab157d1f8618487e083470eec0d144938936124c2824ea58b7a0b9a60cc63d027a30645e94ea38032002c0954ea186ca06e473d835b1cfe066a74fca450c9d3a7668f89b49b9b373459a818516b50a3626682c9044a13dc387868d0d42080c001828c811f074404786408cc712c433185908ddf18e418186ef1af13a5607e841b0ace0ffa37ec1690339167e35981671b2a067402087548b2f1bf437941718b3e165c252416d82e205b20c7c301031d17fe1c084bd1d2905b60b680208bf717ec2ff84a49d3712c4209860905821642024c0491a213a5e28b80a50791119e28a851708cd3a5628b84a49d1f109c6ef4095890a120404a8511078139de24d852c9ceb0af438049d98456276272fc2c50dd124ee07d82c912750e6e24284830735397611587389ab7356c728c481090603f41fd4c5980a60e7262bc5950b3624fa566c3670b7a18ca167c5af0c5a0b3c0f982848c9b029c326406780ce2b32602c00f003602fa5e0c05f04312e665cc82c5055e2f025b0c5091a0a066a573cc5718b20ecc573476996c21e0c05a876896c302c405987f8959f02cc5b04acb95962b3c6024e4f8ee201cc3d24e438f9201c43c54acd89c60eaa565cad515960ebc566475f80ee01d43af4c01917e22542c288bc97332e641588c009c83150c6978e410501249e2bb82968b07249c2c188f50b0a248a2c4c4b11c9d160e2c185888af3348c72183c68aeb15e42ba8632983b104c60e4e49882e30c242ac2c510a9391e3278d231c87036c1414e4181b6099a2b7c241025d15b62b7856d0c6538d611c80889c5f17e419d4e2d896a14122dbc5b90b6e1292711c373035e1adc337890c9c4336cc2db85950bd5387e0e58e3501d124360e3890c9c3319c46d74e13833602a40ad46a586021a9247ec5870b0623f2705c5371bad37966f2885a9a5b0e9c6968e0589be18ca700c9a30a0937d605582850a9a34b2677c411083a33ba6f8c4eb109537a66f488649bdf12446884ceb99d633c422d8cee915f38d4073433f9bde226419f88ae9bdf0d2c1a088ec80c312740304dc39b86321464d8423177137b620f8c82946b124451a4de9908e217443189a10ee5379e64283b515f5379643984eb10e1378650089cb939628526eccc85192a10645dc4dd78c7e37841b641258966106407e8e60823f0494000811e83c33a7c0f044d389a6263a6e6c183030e2eba6e2cdc516cd314627785568a3b2d9c1368c5089bb147426e4ac78ac22b1a637c5f708d90b3617e82cc8a7714ec6f641438b7e050a374c0290dd12aee2e38aba950b138c5424a2b8a3628aa359c3590d65252625a894898d331bc63383af18d1113602e844c93130f944c44da9827637ba5f1c4b50a592f860aa867106d52d4e5f0826b04e22d4a3a2cbe30e8a36a26e1cdc3177a10745d84dc38842107c6444dbd838a293a6accd591b5d2f9e431830d0f51293e5f38dae89bb13745274c3d95de31bc1138c3c915712b41d98053115536de3d1830d107d36ae26d83e50a9d35666d585549aaf20cc1a887e699d32f9c6e64c4598de319c1da8aee988301dc0aa4a9f953e0ebc5514c0d876a0ec46744beb89e213bc49641fb839207ea5f3cdab1b212f865f5826f16852cb620e841116592b1e25f8c28957f12bc61d422384462b8456a8abf044a2b1a570cbe1045608745704be198822c3a111cbe1045e088c1148be697c3087c5f082271819087e116821f188931061108adc8e8f1d1c25884b319112b6e6208afd15b62b0a620cc411ab22f7a620c22d043e3102623cafd04562b0a41ccbf710722fd25f1cbe31b512ed65da8bb9079a2ec25f1c41b0846320a0fbc00d03ed2b6e116822115b516462b3859095bf2f8c58d8ac904422b7a5f1cc47182a089c5f14c47843e08b46234c8b98a231ec1358bf8915b22b457e8af5075e2bca456cc8b07660ed463f48ab8052355c0f2481d98ce31a41d88aee868720741a88343115920763ff834110391eee45587bb0f8536be31f83729b372d9c2e78b689b2318fc2ac4d898c52185a3a2c745176d2e1e1d88b868aab18fc2aa4d819b5637326bac46d080d2abe31f8aae9ae7146c1f083c29ae301541014d5580e6054a377c6b70dde1ad20c7c117031d2f1612882d7049526862c2863503960c0c72089a11c3d2a265e28a8883df07bc65447639aaa0c0418187629aab09e4186875e958301545604d53807202126a8c1c5069a117a4abc3af12ad25e61d789789a9f18f41b74d458ae60a6222fc63d08bd01a606a8068990312dc6404d2d89b60e9a00bc017002600241058d0b00d1327e6598bc90562327a40fc33f069a0d3c40f46ad827a1ab22aec30d06061f220c7c34d1a5a15740c74d418132025c0df406180c20eaa69ccda5043121160c880c288fb0c3423e45d58b6204f442285d49a6701640a54d2b82322122238c34d08e1)) (q (ReplayFast.packedGroup 6 0x18ca573cae715da31245744aed875e0ec45764cc58a6217cc2524b158b6e17aa3b5c0b501661daa589cb13162a3312146c5cf09520a3277bca4303313bd6052864e9de716f42f54ef183e601342bb82df1be61292761c4c11d853bbe0db819c96f30d4c483482d8c4e17aa413c35306a2209a299c35306a220b2107c0d706d202e40b386b31bf2083c02f853316f13bb60a581be90ab03f442a4ccd897a3b842984b15999a0ed458a4cb399660b145e44ee18a4e36743088ee09dd716dc6bb4ec39d8614b2774c045017d111e22383a89dcf29145194ee585a23a624dfc051099a26fa60bc2bd182d141625a8e770a093b8e6a080be9dc336942524eb9897a14c2753ceb91d4d3b7e15c82bd17f52de6084814a89ab2de417484d50a093ae61628eb89dbb32fc0c18b6e851312c40198288989f2fdc627826d16bd3b6e2bb829888cb11945c94ed9857e0b045de4ed7967e302c0c18b949dab05bc0b58020908b135c54742a7854e21145cb4e0384be05bc7018282956712fc008428795660a1a597c3b5045a0f62512c2b114491bfe21186ff165e2c3a769c03b1a49381e05181be988f06fc47d8d2492ff25fc623460d8c6a1832193c1c5069a381c1934a758aea29d2768c1911a4939d603283aa9a3715a41648a251a3639d233dc0090cf5136601482290cc5133e26c85068797133c1e54ecd89d613bc3f94e138bd20c72702c49f092a14b26a5c4bf0a59194e004865297ff102c2b885f30c2d2f861c6838b0012352a071c1c701c500f601e808891bb0af40a788dc943f1a5c34186850d1a191419182c7143d2bae09d8be0855f31c45f882af18b9287e73384f6930f2ef45d582af172118de0dc8e1280cb01944c345238c6e1614181860b1bfe0c7a132c0af143d029e053852304c92b4e29b8ce8908b305c1588bfe8f3f383c07a44fb8c720d4c56943ff81fa0ffa27cc099108907860e681e081c7033409e807307ba038a26dc11b060204f4575836a890f13ec24384f8892f136c702445d88ba125a008c0110f3d3afe0088ecc8b2b00442ca496b802225aa0b8c01102e117ee00885fa82db00440b649098022242247dc01111f538860088e208b6f00442db4c578022315a485c0111215005e0088016927f004449f4e37802238da6b2c0111ac9362e0088d8a841f00441074db3802236ca29ec0110a791cd600887349aef00446bb4d6d802235b26aec0111ab907b600881ec9a1700446854533802214ca2d6c0110b5900860088020894b00442524ea79d4e2fba5f0c1c917c12e4e0dc863286db0d4c1b645558a721552570c33d1725276625689d889a712dc269421f843e2b824c1c06b13051ab631e86ac9b6b05ac6da41e3806e078a4b2c9651375069e01781a6957f12cc55f4e5d895a39726d8c42f1d2135460e58dae9567004400d8db08d5b0c34356418f8392063a455c3031aa1096e183825a83170c040c5478f861a2aca10fc229043d11c611688aa85fb0bf43c74327838a11c20b0c161064d39f65a8826b1679340e0598d029cdb38bc1ad4c05964e115a2cbc455063911762cb845c97bb2f740eb85ef03b21cfc1f9401b8036128e25184990a59006e602801b0946003c1f68e69078e05f2602c3f11809381e33a86b506d537562fb86168c4311141bf436d8c720db21eec3970db61bc41ee862114f137367608a5a9b6b0a4419d4bd3887e02aa395cbd30e5638ea6a1c5d90c6502ee4f680f31a86016402b80ba9b3b15842b64d91896612ac5fc45b98b7213926b8ccf518f9332e6e68d9c81d706040754b139ae22c4c1d98cca9ae30ec41d78b1a996b072470c895a961f12bc1c44add876632d24bccb9912f225ba0fac1f515b92c2658483af161d32f61d883b51979125e2da84969a03158c4564ccf819a3752369c5390da6364262dc5030bd531261da8c5a96f316f41744b778c4e185a0fcc15d08ea0d440fc4b0396ee0f345bc4723861a12860e48dae892f0fdc58143819a1a092a1bec7230b21004624b84a106fa0e04296801102f92f1e6248bf104da2d62071c65701c52a2e31c8e1e8a770e5c29d481f89662a2a36ec16706651006241848108010c462e583108db3073401780911c0d134675f881e83c712cc0f143d589a235c2068c0d107761b7436c83d4854f2f1c153401d836a0672008c01d00220fc405f4cc981be3402655ccc9079e333a172c5bd05ca36d46554c079bfa192c0cd481f9cda207c73e4b9397260b041534b93980e2e941558b92980f0aa41618c069d9f18cc2308ec89d9b12f43cf4ecb87be193a764c57508153b1e309860e9d8b114c12e45218a4209925eac4df0b763a4a53ec3d3079e29f25cccb9917a937ce28985150c651f362598df28f3f362c252851905050476555879f023a1f32761c5130a3237222cac5950b3612926f9c0371be60e22760c5ef1a453afe1aa8e6c84c71464131417b81b2034c1e340c3932a030a07cc17b01f2048a131c68104c6027c14243d989660f6275ec0d7050900f6042803d04913aee28c8718851b15a4152828c8ebb3aec75e876f00ee1d7275ec07500e61e8a75dc8330f0a01c43de4b278b8e2c9a75ccc63055a2ef25eacbd518452b3e56787849d6f0f7c03343c581420f8c1e249ad84c20f7c6878009001626b41d54bc7855e0b041628bbe854f0a9c15682bf1949) (q (ReplayFast.packedGroup 6 0x2b0a2c9c05f004116362c984890b19047e328811e85eb0bfc18482f50f8d32ce1528bee95c332cc60448f785762fca469cf5305350fa667b8c64806300c41e3846307d206fa369c8f711a623e436988f282df05bc79c432b85a60cac0df416f803205bc0df42a795c20a9a299c53311920d544014273816a09ca043c08901e6021a37fc99914321bfc4fd4f6b832a06fa6ddc4911b750ac65d78c7d0562317a7accf5917213d4e0848f52988f075c16b8c469ed318bc2f54f67906622f427688ba9be312f46f986110a55021e0438df082df0bac0b7848e878700c41e14f6592e62ede6468a0096472ec42088bb688cb11945914f6386121f2a646c3d314212fde5d98bf719193cce08681091e660a5a6f8ce6b1be12fc676f8bf1175a0b146384f6184f213c442384ed11f137c6044817d07de193a278c4f11be13d7e5d68c710562317228fc7cb0612212228dc6790ad900c628d851e805b00b401a803116693b7e76f8b911ebb0aec5de4bf7858a2fda7acc2c317f53cd67ac8bf89e4f3cd468b8f2697032b345c04f5b803635da6e3cdc717e53d665dd82c5193931561b385bd1be5261e7538986953f0d9c54f4a57806e31523f0ca5706161f827abc05d131115fe31686290afe24fa7aacc7d175e108c6394391897e10c41c84ecd9bee2bb45f44507896a141c24d8be2905f3b3441784f10fe13d266c58284805b2d740168bb098ab00c459e4be798aa2f9a782c4bd1ac539de6d284a499271bfc5f74c1b892239da5a2cc8919260f3c5b44b43968a306c60f83d11685306e1e683cf16912d165a28c1b07a630aa0b8c5db1be605c2761cc6b16b20f3c6334ab397ba2aca75fc3f11d85346e15e8d1a89b30aec26c426586a2099246ec41b11b913ee23984fa80232f740084a3b97ba3afa122c2451c250cd619a8a3a96370d2c58d433586960cd2701c5251e091bfe01a86fe98330c3460c455b8c7e156a39acbdd0e69087610e89fc8af715ec7a440db81b6380a715c0371c5536de2938525003612926d2c1f31b491b661bc86d88b3f0d642cf40eb806603aa5d4cb91175209b459a4bcd857e0b045e647c38f8636da3d3cc8917ea0b145d843bd8f4e0ef2648c2e71922342a472c6410d820e223ecc3010fb11f4647282ef06021f427a9c10d037d0876026821d13751ac600c816f0d611e9e17783010f4d050e14a8143052d2c8e7088ec8949b2c8c5264d17861a345a7a8c0f1037d3d3e1248f4d8e3e093a743c1f3009a075c74345c38b8618ca78ec3671e393cfe79f88a29d4f044c7534f4b83921bbe1a786ee9e930cb414b4f4780be0852010c0b70172008256dcadb043607aa7a2c32d12c118160b486049e8722644bc88b49e83051c4844f3f86aa1fe2302c1b91726059c3024155827a055260ac8bf06aa1ffa0aac15507ba19aa58dc34f069a2032564cf3f159230541148b1a959308ac1178ac89e7f32c4604822d160939b673683628b83170427247c386160c243e14f3d9c7210243014da5809a36926ffc98b1bfd3cee5938a8504d137fe5428e33074d136e0e484da8c1718e43058dff1bf53156184830b0fb1313662a826b15c731341da8ae298ab2fd41da8ac297db006c0cf81a1007623ea5abc16d08d12c666098b19045a334a137cb4904de2fb240dc27104d62d5a408c34b06a6206a19ac34106a220420b5c33902d63b6c19a4b7b98aa2dec1368c12831b06340ad4f3986ce342c01081bf021a0baa776c0190c9d252e25e894b1dd93cde14c89b89ddb3c6c4b74e299a0e3bb24bfc97f1c513cd617f830b04f11e3e09e878e98a72da45fd826d18a53cce1b281be9e632d745fa826d18993cbe02081329e5b394c2f54f2b885e169a4dfc227137d237601388dc9e53130c687444780ca111c0df4f278f4a0c0c3da4f2598f62bc41da8c729e472fcc63d822d15e13c865008945076a285278fc64f02f93a1e1068f1c9cfb2d9c5ae83af16bd371e5d782c518f92fa66e38e7d04e209bc5f44df79d0e37da78ec5250a4e07b454f4f1b8c2614542984df793ca37dc4b94ec783e6013410c8ec71a712a0673f82508147028c5404f198eca01cc3f34f178efe01cc431490f921e34ba780c56d1e013c5605182669e2703b468f85ac9c3702741f54d85933a36141234d639be614b251ac4b51c5a28d43098e0089f3010427c4125829e0492300c27d048d17f62fe860112d529c66b18e1a94d329c41e68a688b7f16fc3194db38c2a12f46f9852a921302dc4844aa79a160c62301c603154d18166f986048297004c0a545bf892e0dfc2df8db29e2300241c04f0f8aea367a785cf0b1db53bae7758318823b2aac08e87dc9c2b385424a86489e1b01941bf41759e1235040ba4f0b85be0b541274f0981de06fa5c3c5250a4e184c54fc5c10c652a7654e8a9f076a2e1a5c1c1f719512e066d28216953b2e045c183b315393c1e28a8e1b8bfa12922e1ce1b0b861292782c54300360da42938eea9e07113c77c4f018aea10da77fc043148d3bf62ba8e2f9c22367a48bc7dd05ee245a5ccc497075517161ad83631db638ba2e0c5c50b821292236c16d08d9147e28f863292df176c31942818072291a0abcb9902ae0ed44b7426384c60a0277dc5190949052e00c814a9df306fc22b8ac50296384421b432f865e3126051868095db184c3194ae98bc2) (ReplayFast.packedGroup 6 0xe9c0048dee89db20bc3f3882509da208a5f5cde517d6386a63bcc7918e60f3463b4cf7869a2262601c8ad17771f9c42c88611aae378a58dce0b12350a2e1458d3a95cf20446d383348a9f153c7ad43339cda0cca565c4c10a59193606f864c8dff280479086fe953b2eec1da8aac90232c6c408482786960d343ff434386863684413481190223cfa547ca8f07d5294e5298f67180633da48ccacb15ce09b454e43cb959e2b2c15d8918821f043c1e544638c4e37c21e5c0a508c60f2a6c6c4bf0a5a30a460d8e690a2e00246c64e218a5e364660d8cde82df0d9c0b74c879b222fd42568c868a3b14745fc4db997f20f6464345c18a4e14942e08f1c99af12f466b45ef840a17ba5efcaad17be2bfa6c5c98712f520461a888108b93306c2e48f049af70d9c16c8f049ac3261c6674cdb86ba336a670c9331879324e7108eda8ca319445794c6180823b8a4bdcc9317ea2ec44bd8c6099270f646498bfa992f10742088c9699af38142d445a5897a1b842d24ccd97162a841168b4899270f646498b908c07180c16a8d60995f0dd41bb8cd6994737cc670460b8b0a182a621cce3078d30f60208130885f10bc2634b6b9ce609e220bcc95082e326a54acc3d152a060c1568b6a987b304c1568ca2943f12b450f4c1f91d23b0a5aac52516a925f64be8652982f06e476842c39b720b0a607c5e318792f765ee8f4891630d2c4584bef8c7235ea5e4c1d91df52dee22a8f02943f089c50f4b6d83ae3332107c0b7041d2d560eb8ee0966f076c7784523869e148a575c6291e89182e1a7860a90370bdc575440d85861034650426f903609bc5bd4187963a061c0c28b3691f723ec0cf4b1f82ca067a58ecbc9195e060c5b64927924e2c7c58e8c1e96a709c45a9826b079a2d525e8c0b10f0d2f361ec8b3c974f2e9c621410d85320a5c0868d9683f3205444c8905120618fc0fc4ba59d82029a5cbce971eda329a449cbe908b922461558bee9037206c5bd445d9126226c44c889d08ba22425cacd8b05050b0e1618ae197a22b8460b8b9695c30adc15a8ba485872b845e68c0f05862e5264fce791c912f4615c82b305762f42588cb11160e105c5854bbf977e327a62ecc6518e20aac62e4e799cf22ef415a8c7c9cf30adc15e8bae9ce70c343cd4e4998ca31c41618bac852b3d4c14a4bcf979e304c1628cd49847308414b416b8a2a0d9468c816b18430d9c16a8df297bf0b14561473b8b6204f439d843c974f2e9c1628bde8a23144463b4c05980a0c62590c1931a0d2576006895c889b113422b4abf96422afc61184a91841262e221844113152ae60178ab89c4b0b5419686329c430d9414a4e1b924213b44914e019d3a06626ffc4ad0ced37d670d8b5c9bdb092c18e4de780c23a62664cb271bfd14a6249852880c3236403040df9bea037406f83a89933114c18c4ab79bce3262030c06100ce124455b469f889e1a7a642c6111c01047e08f807c9907290c5e04413990632242098c848c9b23643268cc89953376420a8dec8e6b0f840be41ef84960c4c74c41039952040c0f7451b8a3616a2081c10302030404784406191b2019c39a806104fd381e102824a9287250c1914dbd802206dc0cc4dab83e601326cac0a10c9d0cc616982d506622e4c0df4ce199c218ca580cdf31b5618ca202c4051b3e3bb458048418a7214dc4204cef88a60c72671c00b1cf133866d2854e99bf07b430b4331837e0cc44694cdb852e0a9a60ec18117152cb675584a096432afc25884ad19c51176237845c924f2cb44938c1c963b08b458e4b1f963e2cb41168b20999f241470588fe998f14e46de4cbd8aea368a652ce25110d307e6778c1e98d711ec23c87f4983b30746114c1f99be104c6714b2d9872392460f4b2199e2338420b8cec963b2cb458e84131641319e1e883d3198d30d66e88dae80e31f5c42d80710f212a660e48539149d192667f82eb034236543244927883a104461a46798162039219cc339052e19e44934339867205ac0db8679153130367998298952b304c5cb818316812a4654a822f169524665488c0d19b60ecc67142f985f20c0c1778918924b22d43c88925199e246a5b9cb7310650be613c82f911cd2efe63382bd054a2efa633cbd10546329261ec4331ce52b761f38e74813f027c70345b9820a258224dcadd0ac6006c24d83ed0ac2093c61e8e210b720ba417a4c3d8ac6093c1f6849b08a62b7430783a7187a17ac2de88ad109d30f625e85d90a6231546f98de1109d126e2b1824f093523762e784a911b9126e56e85630e3a2f9c1f682e9115909561d383a90936095260ac45307512c266338b5907a631b256ec563188a158c1f883ed049e30f44198773016631b46338b59079a162c6354827904e3052567cadd197a2c223b5c76b159d3b3e2208ece8fb31e6417b87fa8abb15743ec82789c372d9c1da8a969973025c70d4add99722b745834223843637041114f6d814206fa2ccc5990b421292558cb111562106c5854f398aea10121dec00906fd012625c804885eb0bd41de4cf789de233a57cca97000e2be23b6c0b501661db25b9c773015e1f9a225c44b1c5d0ba603382e895333d4c14c48f796e62a621f4ccf707d223dc63e4b7396e608b459f498b88ca06fa26fc9a309490ba655d83a71316137c17447c7816a02cc3b2465187b2))))) (q (q (q (ReplayFast.packedGroup 6 0x6ec26f826b12320f2c22e426b8fa23b0a00fc4550b3e338c340801f1a0a14e41fb81b90c5601340cf861703e6338407985e3044609344dd89ff1e422794135883287ef37cc4e085eb097a0fda29cc5d916ed0fde2f58df31e0a15841fb410189f230f40808ce08a03006c7a08cfe89ff18b43188f051b11137e4da8f5112b910f610d808712fd0fde21986110b86350c22b43bb913211641f688970c9622541dd838708de09dc66e43b7889e115444a889b04f229343dc813d183207240a884eb0cd6227c37883ed15ca225a1b9cbe9199601221b0c3ef17750d1648580868663341c171819a860b02cc3c542fb86623032172c98712f509ee25b86110a4a157c2b684de809301243cc424386d218cc4f781ed041239020fac30906e501262a0880300921ffc748838714da022c5d84155827a2432074c1c90b620c344d840498a8a150422b80e90ece1ffc1f888090a8a201413d83b7048601244168acd0ff61f643398656809317740748767047a090c1db8541100605542a283450fc607d4172840900920c143fc40499562012458841f58fc61fdc3fd8d9905f607d21a2c23d07e2202440281c9068a1f6425086711bb90d1627f85011006201413d874906ce2b346bb85fd0bf620343fe8361100e3ce41a283f7162d090e1db80e90ece1ffc1f8880902aa1fdc13d874900ee1f8c0e4843d0fb20d9c2de8acd0bd6139c28084ff1aee20342fe87fd068a090a21ec0e90ece1ffc0e483b702aa1fdc1f888090a721514402813d09421adc37a8d5909ce0ecc21e85ea876f03a43b383f1101215144028541027a1b6a074c545100a05543fb813d038e032c07482ed0ffe01cc2da40e982aa1fdc06581c70a8a201409e87ff00e616d42a081550fee1ffc03980cb038e09ec07486590da215541db84e7105a2b343ec4555870e200a2a0c7ff0a8215522dac6191219155622a880a82ab15543ff85b50ece1514402813d121a19bc35b8d51101201cc0e483ed100203340aa45b58392151440283f1101216d43f1830909421adc33787ff0d3b04f462045b58a8a201409e827b1d7a08143ff81f30ff61f642da8e310d521be453c865787de20022a2c54508a6202a2a2c7ff0a83150417e87668a830fc440484eb0a770c3459642fd838e01cc31e830d1c46387a13dc5350ffe14ec405854510120fc42a085430ece20043fb879900e6071c3ea86590cae19bc37a869d05fa2b9413d87fb100a07cc55d82ed089e29b46aa45458a76202c3ff84eb0a6a1e640e4830d1ab114ee3cc854509ce14ec4048535039215546ac4549819a1f541ee86568a8b1e642a4854510021ffc318862908a611544028d2d154115265478549100218c431484970f321ffc2298455100a2a86536808b072e2eca547c7990e9211544018a8f0bce165440687f914da022c23c830117952a3e3cc8453100a04f422a853b101218b42f586db85da29b465a453b8ffe0fc42a085430ece20043fb879900e6071c3ea86570db614ec22988048aab0c043fc454f8a2e3ab2098c0ef182e3c2200fc00f003e04c2226c3ef1d89090e6c08554847b0fc4282823d07e2021c280867e847b021c11e8a5b0a0213fc1f78e8b04860fc422a85dd089a145c3278e8d0a9e338c5008c8d02b511360798e8b02f902162268084950b36ec71645758aea170c20346218ca612f41f98c1b1e0a30a431083ea823f009c08f497b957e22b44bd48358eba20d457a473f8c1e1b845e4873e94a72ca40038aa091f306ec1f9852f183636245474839967a2a5c1168b668f3f1d745298afc80bf017c5bd40d581aa1e7a2efcaa117160ecc5c24593950a3322238cc8915fe0ed464e4011802239ec008883907e2177c00d8103144e0c4c60d8470820703bc73f81030322347c2c9824a8bbf14042ef8d6290730fc4282883907e214bc1f780111cf6306c07a88f91b2a17d46a5817c954f18cc16c8d389073006c008804101de040c60b81bf016e2a9a306c1971705004600885e90c1a004230ec2a715ce3d540fc460d87e214122d7c69f08ad10f62d7843c8ba7183430e85d28687370c6b040d3801239a2008c0d3107200445f083f118360fbc1258a431dee23e423880670a2a0b446a588ad054e0d0a5f0c3f10a5e375470283ef01de14241258067115a1b4c4c384a785a23032238cc83049500461f880d31072306c70283ef0436038406b8e0700222acc12584a700ce303418c82a708a61154717874508e120e61f883ef0a5e184c60d80d3107223e651383f10496290c65182d9178120e61f883ef0a5e184c069824b1072328c479c2d90bc20c6241cc3ef01a6092c0338509157e03bc1f8852f0c26381410d80e11c0e303418c845308aa10143a2898708e10a3e5f0844f051d1f261f887c911f223cc0e48ad28ca3202423d88c488e322b46dc865110720f642388c7e81a739fc0694d3b8e8a0cfc63b4a9d888638ba069c3f10a5e034c26081d507e23642220ca9d1761034e0698a4307e213040258d0d086e0034614852f1c0a14b478d8aed0a2e11046ba45c5899a080a069c0d31486066a069c3f101a617842608d6281a7290c0ea83f108ae03d451380d30a5e306c2608d7d1a1a14b461481ed001a37cc30b85c70b8901ee03d84f686870d0c40988f31bc623e2624cc4917d12c6e24b837e904b2c6c49048238752) (ReplayFast.packedGroup 6 0x28fa197c01106390bee0088250853b3d4c14e8ed51c510be62bb82fa85373b546cb41c383862f0c3f241c3822e34aa0aec2d5192505662b38704827f12f41438d4281a31e1400b8049038622343b580d107da22ec31f8e0881a3005c3b587850092070c06583f3116615842938525090a034445c813f0772385c371865f13d504fe3a885f7153e22940ac8c6f03722e4c2e186c70b6e22dc1fa88bd027e26a43de40d188ea03420acc017009205640ae8c6f11710a3e14386170a610a1e28a8cc480330064005825f050d0a3611b84ce84d705246f3412584520ae40924269896e263a111c045074107f62b380fd0cca1c242c881210b1e18d40a7872a83cb10ac6d141b5896200a415d822903c9009e01382c5045a198a0d5c23d0111059611c808682c708fc008416195ba3daa0a1c73d04d2050a093cdc71db23d62081cf0717922cdc19d403d80ba00f2034c4331369010e6e58d50803f0e2c1c68491077900766e18d8a802f005c73f8043020605f200bc01f008618dc00e80170c2601a425a89a3185234a2034c043002e007c31b801d0c26008c03484971a5a39d4222832f00c22c02034c01f0086007400b86150c260d6401181031bb618dc19e8e0507e601a422a8453080a1d1409380ef01e62ed446988ad1d4e1f22093c3f31c0a0cf40cd8403065e06ac7a1812705da058475287d082c324644bc87530689049e6678979104901a61f98637067a01a422781270336058c205874504d20be418c8c691049049e31b833d032a03bc7848dc311a6052417c834280d3115c2d78437024e03bc7084043803a005c0118b611cd6065452183f2803b005c309802307e2158429285270ac6006c54f801d009614245b08ddf1c960a3c197844f08aa0c64474825112fe2f1c41a401d802e007c00e8ea10c6d007629380170c26158400d85250c2a040c6ed801f15da170c2db8043033606dc53a801c8087005c30985250ac2149c1f8801b0b862bb42db86150206376c00f89330aea007621b8456802f040c6ed801f034200740ce81b902ca059c0b18a33002e0fc42b085250ac61424771804300d218446a18b6d1bda126a034c6170be61a7c5ff8d3a802f007c0d0819d02ce058c0dc81b70206376c70284ff0a12005c5bb869f08ca34ea00bc01f03420584284819d02ce13fc0b1801b0042306c7028165146606e40db801d0046040c25e86111a8634a42d4844f1a5a172473f8069002e35ec21e88ad18ee20cc423834710ad05861f98023803e05840ce816302ce05940dc81b703421424054801d07de006c1f681031bb6181c7028c1b09fe194c3108ee314661a7c1f58ec91c42008c021837f0e8a12d422988d3054e1e3448288f50f9609e40e3807309d61a4456a8b310cc62caa0b0c3ed0206376c00f833d06b218547028161036e06540b1819f089e363434f419f9bbe05f20b0ce0507de066c5b089331d7639fc34f829b08161d144c388d911321e3446b8903120a05844764103803e05dc28b8cfd033606745b08d67145602746b5835913e6184c6848ecb07da0fbc1f189c11c0a194c519873d1cfe18dc0df8633153a103c5bd82e105b6088c172401f803e040c28b819f07de310a0cfc01f0a2e33f408181b51b2a162c1e3819f001639ec30a881913820edc1b38f691bee1eec4fe41b587da381400f83df07c60fb428b8d051382153c29684c1036a013450089f5139627ec50a8a19051a0edc4fe41b5803e145c67e8103037e2a746848ce3079104c62098c97082d040e00f8433085634246b381fd0206364c0c9843108aa113c73d8ca704d609dc6b983c500260fb41f782e3183604c41b48367076e37dc10c82490f3d04c665380131df22bb45cb82e105b609347938bc70f3d040e74b819e82030924043401f803e040c08081b500360cc402080b706320d9c68581308663006c0cf8cfb068a03d2080c103003e11542f38eb3036a185c3158101033e2fb452141b59a0a065c0be41039a0a040c22a8ce102f9040e08181bb036a39ec00f83b7003609ac198819f0082338405f8653089e10cc0a58c4711f236241f684470b810cc613581b5076e065c18e831906622f12081c10307950ede1b3804d138a0c640f984550bd23acc171824a8207065c6708c61086618ac30b401f8206158429285270036007c0828c9306ce2a7c2fc85b8803f040c1f8801b0a4e14942b083ed003e09ac73d8d0505ce0edc21986150c2235745c9819e876f341473d801f04d6040c1f883ed0ac20b9c00d85270a4a376c1db8613153e307a1dbc6b30226067c6508c49076e0eec44e42e7887a065c0208ce1017e194c2278433148a0ea465088ad04a2211a081c01f04d639ec68283f705ce0f2c0cb84ff0c2e2ddc31585f90b7202ec0808ca10206103c6048cad160a2cbc65842e7803e0fdc60d826b1cf63414089833d09fe185c5bb862b0bf216e45fe845d089e04a41db84df09f202ec786810318d20d044754103803623a479382e7020623e226fcb1f1d863244474445d9a0a115c0808d47183d0fde2198cd6879734140be426b8ac6141200fce7b1a0a11542298eb3003e065c1e58563096a27042ee8e59185231546f9826b037a28041f583f3047a29a453e83b1126d0f2e73d801f0c2618540c9819708aa167c67186811d66114c6828ddb0bd63da42de8ac51636)) (q (ReplayFast.packedGroup 6 0x109c7448d1112e637dc00486d91cb628245028d3706ee023c4f24079806a3a2c4b240479a0a00d201bc9c7006a012c01b8a15008e286401a82ed1a26266422585cb009a26ec10e84b105121a0c34386a10e120564506857d127627ea023c0370d32285201bc36506ce00dc4fd8e81006e27ec35789990afa283401a8a190952173c15e81590e521a2c72e804b137500de01a8037086a139c1768a191ed2173c75a4037809a0b2427382ed006a18bc4cc80471e5a00dc3838a18808f2664026822509ce0bb403d40379ca600d60268a01006a00dc4fe8225176e01e44b9818d13f6011c4cc84170732286203dc1f306ce093c49a8944806f013401a84cd140212ac273836700f607a44dd8037044203846fb86950d0a19140cc83190b9613dc2268de08333280401a84e700f607a407089731bee078c2a883cf183628241a283471bc10386054841280f7013401a84cd09ce3c844a280e100f606644dd8a1f1bee02cc2094199837207fc4b980b3016239ec7508199009101ee4a280e1006a01341138a010056139c79084ab03e60d9c4df807b0aa2172c18b824b03fe0d144b941ff806a139c054804701820e6403c81770dfd038601a804d044e28041b380e11cce01ea0f1c04d006a133450084ab06ce07a44dd822103c61a143228e6709e5056e0248203133100d60ff8a151402266401a8bb712e601e40ad89fb0732112450c89fd095e108c351444b858a0af44dd89fd089309044f841ff808e3d920c6c15b008e06344dd81ff057626320ffc04d099a280403c818d1376056c01b8703008e1a0c4c689770d1a0b240ff44178846346a03dc051005612ac26683b500f504b64ae812c831b0634209c04702b5103621f846a88170fc43d9437586ea014c1d888e4880b32944324403880606140c18b7c88073074669428b81fa0a2a1fbcea90e6616ca0c0c18503022e321facc671955080e0c089fe83ff07fc00182028797011c789429b80360a6a0e9c37b03a50f26255895683eb07240fa43c78a421d0a0aec62d02b90a060798280878b0c4c04343bb8c562baa1bcc05f148d085e1bc8cae80bf0fc402f4211842e12740eb8491172a0842018c62d00610e860ee8b5285f718b4785416b8a2605aa166cecf1e1d07be0f78250841f075c107429d803623ea13ec49f184507661f8805f1a32369c29541018f8e0124058876e818708f408040a780220c52051ca670599017e29780a701ae0da41dc83a118363afc7028ab300be021c1f780f501aa348c75d81f71aca17e46e9869f0c2e102c19483c480bf029c60d80d71c0a2acc28c8be31d7e0da41d082fb00be3734079817c80bf029c75f83a106d214645f182fb00fe020460d80d71c0a2acc1dc81d903e609f40b2820501860fbc2bc83bb0c26028c576846d1ea2017c224844b02660a741e2c745130e07e21ddc36916ee3b4c20685eb07750ef663c8b5b07a631ca1ddc27911d2061c3cd880f102e1cbc4094293852612941068298814f029c6bf867f097e05f20c3c187163a2dc40c08bca8773005c29743b781ae2f721d0c4bd0cfd0e2e2f4850a86e70cf40d0853286a7106c013428d89760a320f6c1ed1a510d1e1ef8a28804714bc1f9802301810d1629783f300461daa161c21b010d0ade2b18506854f0a84631425d87be162a121ca5319da0ecc67241b39e6214741d78c4e81a3034402585271c96158c12585611d0e14940f9804d16da0944687800d001600241c782b7192606cc1048e03063106ce0f9804d07e235f45538ec71d322fa42fb81a1054e012444a889d0f0611d405885de81a3158c06885610486149c292801b07da005c227825d0b8206cc2db83188367149c29289ef06b613940d9425d8752097478840d18ac207cc0268243056e149c292801b1d0e3bac2b1823904660fc46d284e109c608242fc8deb1d9a22b40684243856e149c292856300360d1c2b083450c4e07b430986110bf2090c6f5835304923b3474384e305861eec634889486a7149c2928561068a17dc1a382b71a1a1c7c005849b07923a1c60f43458a4a158c00d8353068a16646d28f4c868b0d4c2938525003615842b186171cf60d1431243538ac2158c1f88251049207cc6d2804d1b6e1c547804347803616dc2ce8c5a868b07cc02686131e0239da173c1a106e50ade1f8801701810a3e0db819a8367006c2cc828e817710cc0458017146d0266023829f0132025c00980bb086610c40d98b7b008e350416b8e7f0182005c2cb8949049506ce0d980c1008e0a7c04c809700822aa405d8433086239fc6a088f90ac6126c02f82dd07da0b9a14fc041017d091e2bf83ea83a7074c51040ed98be31f41528c64810b317414f82b718c5011e7418047010a18ac30b852e810b0fc402681f3010a03b473f824b0357194c4f640ed810a011c02681f31b823914682810109350216042804d03e60d9c0d58d1313be126a042c4fd0a062772023c047010a0d9c17a8731010b01340f983451ce20d1c1a285e3086639c425b804d03e618bc020824701da021400b85a2868f08f412343459ce20d12076c041025a257411e80ec868b2e6c0264343847a0d0c7a840ed81da3cbc1a1cdab0201016e6a9805b020109ee25e827b19090d064ae8d5319e6016402b8d4886771c6478a8198866322c419888a3068223c2198c60706a6) (q (ReplayFast.packedGroup 6 0x241206dc36b17de0d444978017105502e61f880b5118a20dc3df863f03ea0c240e486b70cde22d4277869d1186114c29d88c6816b006c1e180b501b602e41f880df01f604dc104826904a2131c622413787e23af4269824e81f70fc42f380fb1d7a18b4640824b098a0e642f883190e260baa07dc209040e08ec1f783ab144e37f445640df8172037c73780b901b6037c48983f112421f5c25086b70e5a1a9c31f858101f6248c71388a10ba103ee05c80d707e224843eb84a10d6e1a9c06f891302760b3c24b854b0a8e0f542ca84af18c9037e1f888b50bde23d41a5882481b7035c06d82050885036e06b80df010201ac05c83f101f6036c0f8815f026e244c40d87d6826f398c11e8c6900be379a07dc8c50f7e229c0e48da90941036e19e80d706960d4406d8814817302e451382ed026e08141cc815e81730bb409b823d0c8e2a6a05ac3c3003602e419f83f107de02d407d89170402072417b8ad3122908063ce8de30fb504de24e87d305de1f2a07dc2ed00be23ba05ac33f0172035c05a801101bf059422140b587de0fc44128c6d01be04dc4158475016a11fc4958b59125e17dc70780f31bfa03ec1d5881c826f0c7c35a869b1bae14d429b8dc91052094c13940df918a382c46040b981be02e400b835c81bf02e406b825501be3af413f85470675037e06b825501720cfc1028207052a036c07a801107fe37f45df80df0f9623d424e881c81b7242c079842e81730fc405c813701b6083c297413787e20d6429740b981ae37e409b833f07e23af413f862d04be02e41948255066e01ac11e807f0102080420982ed02c6261c4828aaf0f95104e2f58456866f03d40088d848173035c13f825f1d7a18a40b38337082616b407a80110c0202e44ce8d0c867f123c19f84a5067a036c10784af895e0d2c5bc44af91920d3c44c420f81ae083c35980f5082616b2252c4a506a233da252c0490696205224ec30105ee239a24bc05f1b91123e06b844380be09fa0afc0d71d7a057c13f43c3911e0f0c3e281c907e2238456983ef11bd0f0e1a588d6874f07a42fb83c284ab095401d804101e909ee0b984571c72110c0df4183803609ea00ac3a9074e00542478e32814f30c40c18b9e806b00d40534133806a04ca1a0c03506810cbe01a832e83db00d40f6427b806a09ea236c0351641058601a8160813f00d404f4163806a058a235c0350a01004601a801088cb00d458d42f9806a0be2195c0350655118e01a8aa688bb00d428d444d806a2a7214ac0350529112e01a8e24889300d47a34447806a2e1a21ac035131510be01a8e00884300d465e4339806a0ce2166c035059900c601a8030883700d47874417806a234a209c0351ea50ffe01a890887ef00d423143c3806a0f0a1fac03517010f5601a8db2879700d45764171806a05c21d0c0351ea10dde01a844682eb00d40ba42fb806a0bea1b4c03514690d9e01a85be86cb00d45cc4347806a25ba192c03516a90c6e01a8b6c861f00d44be42ad806a29d2032c03500c90aae01a8d9c855300d46a1426f806a37ca12ac0351031089e01a8960844b00d42b64223806a34b2110c0351781087601a8576840700d46d64201806a35b20ffc0350bad07f601a8d2483d300d431941bf806a06fa0f1c0351df9074e43f84eb110104360868da6837b00d478241b985520aac5de419d806a349a0ccc62714e106361e58086827f00d409f85ea82f70c346a7415f87e2153426e8601047a09220adc03515d103ee01a89a31b4a093a070c0e11bbe2bcc57d83d3079a2a5c57b858b07da14ba076c3f10a5d038600b8afb1042038454b80b107a21e440478af681c337f457983cd15ee023c06040cf87be0952051c21b010e2b6a047c51707de05ec2c580f4810b209c44a8351102501ee5a1826f07420fd458140798fe202bc41e4051838e3864486404d8eda2f440244047810a03b201bc75712b500d601a8037098e00dc75080470c560d944ff804d0c2e1342026c035037210c40ce4047806e10bc01a4037809a26ec01b822100f2285201bc07b143200d47298051008e172c01b89fd009a07cc6f640478b9601ec50c80350446011c30a8f2a808f37dc4b98047037206740ad4051808e26644dd803713fa01ec50c89a513f60ab402885e504f101460268a15099a26ec2568047133200dc4fe807b143226944fd82ad00661c0c342864509e61a0c34680fb006a130c0f981bd1ca638f42f3894504960c944b9805104021d3c3bf808f0a1901ee4dd8047133200cc02684b1058a01ec50a82210e061a1c38480a3141a15f44fd8569019e163c2108a10819f172c01a80a3141a109c026807b006e27f40f9836706361f3c12540a3809a26ec03d8a150442011c4cc82c500661c0c34486670d061b942b3841b0cc60ffc69f8477142101ee4dd804713320b142588033006e27f402684e700f227e414489450d061a1c34686e50e1201ec4fd857d141a159c07e841b0cc605641fe8e610c6a07f405183d480f726ec023899900f20a2434387090d12199c34186e50d421a34026803713fa27e44a2805109ce0b142588033126203ec2b48a2500f6283420d866303a60ffc72b8d3f02b2398431a815f03fa07041fb80cf061d01ee026803713fa27e44a280511376011c4cc807905121a0c01a84b9058a12c4019836506d2) (ReplayFast.packedGroup 6 0x1ac041848300ca276c4e1843f17a60ed4117810680cb020c07b806b014a04ec03280ff090610fc5e98111151904ee5e9821e80cb03fc05280f700d6020c2418065149210fc5e98111876a041e126885c80cb00bc03284290819019607f80f7020e044409d881f00ca1a1c1da86ab136e28c45e98147029e0c444f1413b85720a844cf406587b2107c1e6806481ff029407b806b010600bc241820114ca272451c8a61045a03fc52f8429087e10345e98409049a27840a08a230592214207fc20114ca03dc04189c9045a12b40528a390346269c09d810514460a8407f86eb0dd104ee0178201134e10cc09d41a38572053c07e84151cc1029610480a5151a08c41e6825d14fd029601780bb0bce03dc0a38a0f021e26cc20880a4828f06a401740f7828e03dc0d141a9885210fc22b40f7800203dc50341a3800225544af8231079a09744ac4147800208c401781471ca61c5c52c4147846200bc71e8950821f10646ad872481ef1c5c11840bd820e01046df801b0322008471b8147037d0296017848109061c94360868d0dca0fec07f80f7133e351416382d10345020e73f823080d312ac01583890d861914364868b0d821b943118481035206c430d8483045a1a5c50783fb07f2000c24589531a0613d201cc4b703be306c1fb81ff1c59000611d80010462016c01c83af0762258a01cc20103d900060008a0f041208c401c805b81e63b9a01cc03900b600bc2148571046216a42f385e3149207d44b186cf0caa01a439389b700823952034c231043635bc0af403980b600bc214857109ce12ac26580a50c861c3c01c85a900d2172c2f384f702be270c334894c80730294321870f0996016c01784290ae20e54118803901e60b0c00d83c91b1e15442e583f30b46005c49f8cb9017901a6118802f0b5235bc2e5821b09ed016e25e802e800308c400080451e5200ba000c001005e016c4d3843304a5016e03480010462121472886e70d9a08ec02d8a6501e60e0c4a8405b8476043c4f08231090a29941c18951010638d402d40698002103c1298069082a2982129c0010462095407f86e70d9a043c4f0825904a6254212cc02f090a120c0298e6507462994264835e84ab044c51181050275068e1918992827708c461e8069846200bc1c989a6800300042088419081e01a407f86e70d9a04ea034c9b3046201043aa8a2c8003000436086430dca394409d4001805e120424181a31ca20fec1fc800101ee12242b28389075e0ec4034893d181e258a034c069047626da034c069005d068e37386cd034604ee052810f046200bc09d82550a7e08f44c984330681095611889b713c6094e0798714827704ec11d8963075e07d20d1c6e70d9a04ec0d182530476258a129c1a30dce1b3408786ed0d1608c4079823b13c6020c71a89db1492021c259821b0e7108ee0c1802e846325d410483d31425060e2f1856303062a12107c017011508260178db1140508160b4819a83cf09c415f81e683eb0e6c0fa896281ff15ac07f8400840336c401741a3875e068c47141f5890a120c62c406580ca26ba0f8cd4d161d043e24284831581019621f83df0752043c03241ed94ca0ecc4a841df8ac230a204dc4b50ac6025612c8c1b185207b2017c02f1416025404d8975079e280a04aca1b0136077c01781f5158e012c04a89db0ac607c44e04095858a0254144821b056e285a04ac0950ac6285a04ac6870e121a0c3658ddf081e12fc6a5852f0cfe181c2c685cb092629fc04a89f683eb07d4682896883eb12fc242848100960e3c4db89af1322158c4e082b7012212c433f850f0436265c1e0826d15721b5a0efc02f013634140ef89af12d20f444d941df9436026c0178ddf1cd2003c0058009009612fc7258ac703be08040fa89d107a2275a100c95907a2257a0fac4811cbe1a0c3728e9503ea120434186e51d2a0f442138a8283bf12144c2896d1272397c34186430d960e0c04a898112e2146433f82670a6217e41b3402f8a2e026c50d89c10402130425f826112ea285c4de8a03140e00bc0ef841d1425080628b89c10a5a14c44ba8a170c0e08044a38205140634140258ddf084e266c4de840f004e283a102c3f10a2e270450b83b5002e1daa100c3f1148a0fb432741f5884e29ea0f8c515033a124a0efc3af161e068e6a6839a82bf057c4a0822f13b5057e115822912c5026e0af858b07de026a0afc5091406282c1e68a128137008c04d83f113ce0304329801707da354c30785090b16251c1d58a031416281c04a86d5027502961d7839a8137286c052805f01363ba4140856306f23bfc5018947137a285c020899b08460b1459740a580be008a050cecb07be0284052837682771214241805307620e7209bc2e105b6126a07dcdf9082d037e0e588ae81b7241c48181a311fd02e61808848816b02d406d87ad03920fc443880b901be1ae438680fb10ea0fc443883ef0e8214dc43340fb8f5a07241f88871002e1fac1a88ad307de219a06fcbef13d221d400b87ea81b702e405a80db05fe3d8a06dc3ef01b6037c0e481c501f61e7439080170d7a0db43ef40df8c7e36bc35c870d01be36bc35c870d18a103ee3eb855b0fb5037e48d85370ab1036e1f887dd1242072406d86b70cde037c34e892881bf0fc43ee81c901b61adc349892100ee114c5f5823103be)))) (q (q (ReplayFast.packedGroup 6 0x30c0488b270b5d043607881fc821737541f8844f09fe10dc07882ac8213017c38f80f305cd01a602f83f10a5e005c7358e050e3e0f1422a806901160d6c14b8109002e375430e41098bb606f2034c3f10a5e005c045805f1c0a021c03f8081021a17e4358861500d23b542d6833302120e82061c3f10a5e005c07880c3089e335c13d835b1ba9030e1f8852f002e021c03f80810186006c0b640c387e214bc078805f0e3e06fc6378135021634cc2a78dd506b639b416e832b018502ae13580aa8243064c0df40f99556022c5d74093975a024c76b40eb8ebe393a049c2c501ee31c2007c4b91a1e003c04d403396e22dbc5ba8033167d02461958416809f12a442a402783d20cb411340018a1212fc68780090002009c3098465088a26241e54027800212fc687800f00123c6c29786e10c1e14f41bf844503d1007e28c868f01a214b2000c125097e343c005804b1a0a39ac0128ddf081e024c00f8db10002009c027809109620b0474d860906921ca4331868b034e2a4c1168b3a81232ef40c080fd057e048c3328687012203e407581e708b2329c67540f9954a08b45c74091857e38fc3818271171d013e6d8804b1a0a024c7358125003e00040138ddf175e013c5bf83d1135a3342027c40f0126012c019821b15922b7c05584510639009e027802716820f444d68c10809f2d341e889ad185d009e012802716660f444d68b9c804f0d242548b4b07a226b4616400186f612fc687800b009600946ef840f14a600045a48c13174230e461b88db01fa159c25486610dca3a541fe84590872329c0558c2b17ca02441df813e8003000476c8bce800300941ca8001175e2c6466a8cd301fa0a24331856709621a0c3438e610dca1c2474a83fd02b217b471d85cd1a7a1bca000c001177a33c45c680fd1bfd0006012839509622ee407e80010cee19945c586870dd100062b3837b01fa34fc46d80f90242100c0bf8ccd029a1ba4013868306ae1b942c48e9507fa116471d8ca70df62e240278000824b007c64a8125003e2d8a092c3d1003e26b46474093824a35a200fc43f084e007a027c04f0126078209fc1cf1201049625c84d71a2a08d400484511cb1040e15d82a681b712d448840a597b22eba04ec52f07e21dac706408385822242023c563002e020c052809d05da0d741988c7d18f61c1c2e78baf04f2011c70a83e8813b059c06d80a50106051c2b180170ac20fc41768f4f041a29343b1801b0dc202cc08184c104a202747738edf1b3609e206dc08311d102960418147002e169c0928d868107020c00d82ed0ac6125424f82ab1629020e04183f100360bb42b18561014a01940a38017027e189c2dd85bd0bb2057c38f895d1cd62f5414c87d112f20fb422a82051b3e1d141b980da82bf093c12884c11a3a2f24004800d1e6e36f410c40a585da158c0a383f10149051e1768f270ac6005c17a85bd18aa3ae42f5412986160c343db402187b6006c01081a102520a720a1c13d038e01cc2a4414188122aec6af413b8ac6092a095c3b11765049606886e08223015c1f5410780360d740cc89b8806700cc083410f9926112c113410785121a2433386830dca0b143318e9508ee34fa07fc03b05c611b409540f785723d7206cc1db01ee124425b859b0b42131418c8cf9063a03fc16a82d300fe02040b7808103b6036471b8a290522050c22b40ff99f237b207bc61507e215cc07f861100be03dc19c8c2107e214b207fc3b701ae129a07bc1db127e036417c40e18f420c0c3cd40bf803614f2000c0010cf9029673d809d84921c541284097930e0b445f8407d99522c8c6ec4069893207540ed8d11130e370c3a940658ac2019425e82a90a2a184429840658a120fc43298563018215847738065017e01040348453002e0fb422a81e3182a1d14456892480d306dc1f88065017e01042b085630ca6142473f8ee700fa056c49980c108a6005c1f684551dde162c20d833d077611a43a2898701b501961f885610ac6142473f8ee7018205dc4ca8065012e086c03481ef1b860b9204bc3f10ac2158c32985091cfe3b9c03e809700ca26540608177013a028c04183ed0756370c17c82e4813b194c06082150107005c307407d905a09441fa849a80d3087449980690626324a034c5eb0b7a0a62032c09919c100be098800580e20382001c19502c1000611d8001046200bc00180051c7a2962002c0830002000c4e68a7701ee08c41da8065135601045398e1d0009019603280830002000c4e68a7701ee00bc0878a6f085229cc20f8b2f057e28dc30a8a5080cb00040018a730002000c51e8a7701ee0ed404189cd00ca26ac20f86c480cb0004001802f00ca10a4118842d017a0f34535809d053d0196000800314ee03dc1da8083139a0016537841100d1000e03280ff014a03dc0358083005e12140838003151a2924543815f024a10444db8433079a29fc1ef8eb7049a219a001c10700ca03fc05280f700d6020c24283b5045a04ec509822d076a00ac2428481090604442088725165e1b0436486c30d961b9432a864507f60fe40028003091a122c03e83c11b1e0c1c520413b87be3adc126885882230f3453d410780ca03fc07b8083046200bc24284810906276c4e989d7076a043c2088991008210cc48d8759123a247c1d283df16ad019607f80a501ee) (q (ReplayFast.packedGroup 6 0xda023c0170091010601888cb0f8207ec45d40318f82113c018801711a2231452e80410062005c468863903920dc435a870b0d6e1cb422988cf061a174a020c031002e11e446840318082233c2288031184e0d8c07c404180622344024847d008100c644f844f006222a41788c9900fd00c652580f90292171c04588c50092045c1ad83010bf20c9c0f488cd02e631bc71c80310f1203040408651167100c610180308083113c46240238046005c01180ed0082011c02884790f6e1e040b48c0710ca02241c3806c80a3010407687ad0eee014405782fd10b5014643a885b08a621b43bb87ad0286219c1f6887101720142036c07315e5011e020804710ea11bc441404788f211cc4374043930e14bc03285a48083010c23980ed0046011c0368455015e18d403780930392010408980990ee2113c2c2894e8133072422a80af05fa293c30f812481271d6c3d281cb0a46187c527404188aa02bc020877b05fa217a020c6fd067a113c22a80af1e963d84020406f815e1df4425844f134221e2036c4551e4d011e011804301da113c037804700d901be22a8de880db0fb42278455015e18d4036875b0eea1de40e48ae5072e1bec39d86bd0c120dba036c44f08aa02bc03687af13421e92036c45505fa02ba021c0ed0f02115405787b705fa2192020c63502f60c3402086b70d72154c43c40418b6207241868c1908be044c19e86fc8047010c011847f0f2e11540e480af0dde1f92011c023008601041f887f5110e1edc31f81c10212115405785b10252101422f81850ba901060208043804631ac3f5847f10e90106021879708aa01043b280af061a1f9c78c80988087008c23f884d0f6e042435680e68047008c1f783f1017a11d423d806d08aa142c021406d90e220dc43381c506a22b4a021c3f118360fbc5dd808701aa023c17988ad1bbe1424682842708aa371436381d2804702f423d80cd00461ddc058887110b61eb403980b90085008e05e847b019a008c22787af08aa02bc0b185b111561e92011c0bd08f6113c0668607012621843b9874b0e9a217431f80b1027a11540578be70e4616c435680e90a76010c06f80370d7613a4037806d01920454011864106f9024e05e847b08ea033406b808908aa02bc285830d063a113c0498dd51b6210a456780cf0d8d024e30386150182038c218804b084e31c40128ed7175a024c3318edc81c72b3c0678ec2819b03343bb80b10f5a216c0a280af08a621b407183ed10cd0516039863d0d4a2122066c1450eb61154057863d07da1eac06682650f4505162278455015e05143bc86ad0ee105162278455015e0bf442e86ad108d035e437885f0ef61ec40398455089e02bc43b80d70f1d039e22a80ae81af0d4441d40bd817a1fac23787ef01ae022c3cb81c30bee1fac3f38387010e039c78c83ef08a6377c3f4822315b21fb2073cddf1569035e3f380bd0f2e1fac1c380af01ae022478c87eb0fca070c0458587177a36c455a40d7815e0fc43f884ed0a7502f63cb8455015e1f9c05e83f1089e0c343f884ed07de1fb431d82570fd102660e380af01321bdc3f883ed0fd102f605787e70eca0bf43cb40998c7615440e38073105e34d2020c44f0fd9008e37c865d087606bc0d280e6804300840208035029a008a01ac06508ad008604c8433032e006c0c88021016e063418781450069010600d80bb0082114404c80b7031a0cba020c0bb032e006c0c880410eaa33840b680bd016e06340df801101ae3cec01a402f915a00ba0ccc1b90561047e029811e832b0d341a580488107020c67a417b839205ea0c9c1bb0899063e0228242803b1d1c00e418783ae0a4a0c0c01b1c4105fe0898a9482f300fc529416f801e2af20b6c1bb08d505ae21a81e282cb14640b5410d87220b8c00981ab0cf6005c29783ed1e3d009e64982df004d02be0b280af0219059608680171d0a1fca086c889021a0592057c0af110a005c3f98dcf0d7619743da816d0efe3c5c33c416d815e221400b87f307de378c435416590c602bc442863f02da1ed40e483710d721c3467485570a6e059443583ef0efd02be05787f3002e22243da83f10efe072c0b78047010e35e435b866f10c63c5c0aa887b089e21cc6ef8387063a2c1a057c83f07e205dc060877f015e1ed40448f17152d05be086888882db22243f988850f6a05b46e889ce82db1fcc444816d0efe22141aa8a1d1086035c23f8639010e03d4054818f1ec105b6109888482cb058c00b84051a2e01460398a8b035e01420b1c7b30f6a13ac3d441618f661df4039886081d703ac721884682bf0ecc362415986ba005c1ad414d87e20ee20a3c3010f4104fe174871c826b2fd456183b517f1040e157810319662fea092c7a9108e219430588628247072c1b586bb0cba1f5435f88d482232f1c0258b08821b0d3c13c410b9b820e640b14109889e21f204bc097174d03ce02e811081e30aec2e787108187250c39240a58976135c11a40918c2207a2040c0b10166012203fcbd901162eb2034c08700fe017c04083f10a5e381400b8069047a05e47a7809105360434735871f01e603c45f48417009202940de81870bb22932052c10b15ce0292048c05f0e3e0d6c76a83430cb639b2034c06902ca021c04083f10a5e005c0868e6b00be381418c810906b618543098db501e2) (ReplayFast.packedGroup 6 0xac00b85a50dc200446978d7d000a158c10d83ed0c9e37e407d821702b20cc400a8511189500d600d8d8702e216aa016c01107e2043402b8005047234bc02c8013047e00ac00b8d7d0dc237e41028017063239bc0ac8cdb08aa114c449402b80220fc401a800501a200b4026802a805b004400d80350a4e149400280d11bbe15840168eae806b00442b18363102200e401a402f8ac600ba01cc011000a158c02581391cd600bc137403587da183c6398c7b015e02741d78a2918e900b66ae8090803f0cf402f8616802b31d461f8c5f18f631f402a84cb039e17142b484a90641004600a852f002212f401680150a5e005c00880c1097e007c39a83f2803f005429784b509820f2c00f8005005f23cc125401f802a14bc1e58011097a130400282390bc2257400f815d1809004600a84bd002100562968517006a00e46d88015021605f200ac035007214bc05d8db1005e03640ec8c2900c2060c296851707de125c00d8c1b050e07a400b867f066a117418c844f08520b6c16c801508ce01440348baf16261b4c03d817f009100e601a80118022001201ac52d0a2e14bc00b8c290cfe00bc060816504fa0cd45ad8c5f0ed61da401a8d711cf6066201ac3f3000a00e4058823f01e60b8c173402f812a0014017801180d20042017c52f0a5a145c00b80c107e6067c29685170a5e025400b835b1ba619fc78d8e05094611541ad826f0a2e00141b483191842171c16c8db51cda101c0db82470132119200fc01f1c0a00b41b48613002e001425f83f306320d6c6da824b00da1a7c6e983e10c05007e002802d1c0a005c1b4835b003e12fc5d2824b1ba62574036869e805b185c00b80c1030212fc02f83bc800b0c7422a8035002e00b40458ddf0182022401781eb08a6179c031806f1b860012037cc1b0a0e01da031cddf0a0e0d14080804d0ed2249c2048156806b14bc017ce1307da00bc01a802d003615840ac831d062a024c225807f0b7a315448782eb0b261b8422a8139032601ba017c035003600bc2b080a906c500be1f68067002e183c0318561005a022470980350126056418e845308aa37e40b3806516c200bc210828e80df022401740358ac6021c03e802d0ac20fb4677831d062a360c0338455006a056c62a8ddf005e01bc0be407d80fa005c370831d062a01942f0864880fb021c01681eb0182158418e8315010a2b3402f80b080df0b34230871a80c30fdc1a3405f866a17e4408402d805a0fc402f402d829a0fc4016405f80c2023415b81eb00be0bb452d80a300de01f45f4833d1bae0fbc420408d829a00b203ec7a3153220c2030c0871486306c5138448805b017c176852f01de383c7028c1b071601840168031009201f452d80a3198e20c2030c38b1836383c07785090a5e021c0f5805f067a183430a861300c2028c1f78365180501860f982150422025c46c8061115a1f22016c38b1836381470780ef0a1214bc0f5805f005a01f610a8a3b1b120a0a016c05f1916021c051802d01620d82016cc4d1aad00ae060801b01362d9c6ef802b16ba0434255802d166a2d940be841f0142291473e8ca70c9e0e2422c83ed07c20f8c360854f02d61b945b48e9516c500ae0608ddf16ba2a5c015801b013637d45b38b6502fa02845af807d07e6153c1eb8b69070610740f8407d81422d7c5ae802b16ce12ac2b083ed1a46193c6ca8b51001602340b581d102662d8c03e8b3501fa0dd2027cb650036026c5b3840f089e02f42b083ed018636c40258e6b1a0a109c05c8b69167a20e459a8b6308fe013a061c17d16ba3bd472385170c9e36540df8a4502962a5c163813701860e9c5a7860f0a620b5c06d8448817b103c00d809b16ce0fcc2978e0518360f5c30380b902fa2d7406785170bfe2d7c2968b6909822cf452b8e2b0d821b24321868b073e0e0c4ec8b4f152e38d45ac40b99b62012c7358d05084e2da459e8a97166a0d4c5b1407788a611546ef8df51d2639f203ac5f50be625ac416407180e202e403b80750ec102e63bb80730f5902be792809c810b021405740a980fe02a418b40b195e231ec79283b3000231d2057cb5b1e462dca054c44706c50266004805d0701025630a85310a26024e30a894b0b49020625a809480ff149c29285b7079501e628e8df5026a09b4571406f80de01fc43887b300f2212c6fd86b70cde0c0408d816102a501e63d9807f10e2221c00b87f1023201bc3be808b00f2030459a407f804601bc0b0808708aa1f8418e8b0c80df102c040887100fe1fc403783ef089e02bc3f0886110d221e431e82570d5a13c203fc07f00de02ba03fc07f08160c34425834f1bf61adc35a872d0e16008c5444081881601bc0578081002e221c12d884a8103102c03780af0c7a1fc4011818b109501be037845508a6021c43c887110c2102c1f78869072e008c1c3808110a60ba45928cd9029e34145eb40819976208c65b407f802e221a037c08705da102c0e483ef08a621e40378861081604f4011886900fe1fc408c81510cd619b41ee8675018e06b40c480a901e901fe2058017110e1094425406f88aa21c2036c95d01fd01460fb8174808f006c66f4041952208ac1148aa2806300c446587c1008e05dc020889f032a136a020c8c508aa0104467404794aa1f0402088cf0062232c09e804711a218e422a88c50dbe))) (q (ReplayFast.packedGroup 6 0x90411b8d85168a12ec28b8026807b012c011c00317e1004e4bf82510026008c55b40378f8600dc01e8025160d00f600583851612005c01940218652056200dc0051b9e1aec32e803d01c9006600180190062006c30b40198062005c22a8dd508a6022c00c84c7024e0e341d68021007d006622a8031010e005c75880030032010457740358006327a018c5d900a200d40484011800a373c35d865d0f9600c40088678807f00fc022405f80021cda02ec00106d1016e0008aca80b300042a74057800219fa022c04515f101360008cd6807700ec0264055955a04ac5d840538002306a027c0030e3e013c5f84051800200aa010c02101d5006e00d8074809f0084086404d804204b2021c0210ed101060108070807b008402640398042257201bc0210eb900d600d8c5680670084060403180421e32017c0210f0d00b60108790805700841f94027800214b2009cbe71de6213a005c52f00030fb40008e6b07e2016c74f817c8003002c01280008017009400580030ac6094473f80db093615840be85170af209dc327831b0a6237540098e871d8d002e01384c1018a002c73f8f1e804f158c001897f0ac2126c0158027108d00ae00185610936089419285ab08aa361a013c3e917e2040c0828026800334041f8800307da019c000849b14c600f2014c003004a2c22010c025004201a4047817c804b36c40034021800600841f780691b8214240a6802b087a00b401280291c1e3052016c3f1177500ae01082b6805314244564025915a04fc6224021804201a40018d2107e20202010c00300d22a0200ec0031e9d003e7af82bd054a2eaa003c0211cd61424001800f0096377c734842702f2009400e800716562b441158b0a804b003c01840218096377c00780211cd6341400085090006103c2138e69001600946058983005d00960128003005a00a461c802b187500b60018ba3174200ae117802e8053053c15e8029168e30cc61280a7045e0ecc08f4029857a053c46e828b186e116422d8ca7185900860078003004207744c140219d1e377c0ee8e6b00060084011800f04a100860108003005600b4014800f19e100b60078cec8057003c66040298ace12c420780211a0a03dc26c81b50c0e1a1c384858f0b9600a45ed816f029e3982014c4bf0ac614a2010c0291cd6341400085090006139c11684ad006a3a3c6ef840f005a39a401580210ace00cc07b81b51c9a1c02019c1dd175a00cc0568854806b08b427381dd1cd600c6001802f84a2008a016ccc319ce057c5de4021805600845d68bd7076603c2010c1cd05120084341402b831e32fc0788ce480430dec07e88dd0c82014c65d401d808223da00cc51f05fe0c043d6401596d603841838146802301cc47a4005800a2414001801106021f72002c7dd120a00144908795002e24bc0e58dfb06021adc33781551252114c377892c800b007422980190fba00544978639125204f401b811d0226072405a8275006213ec49586fd040a0d7405b8004803b005449787dd125a3d2c482401980321f7200ac7dd002a00661808904802b000c00b8011811604745d64005878e3cf2001c02b002e000c3478011000a00642608d7d0026183c2b183f1148a04ec10c8bc5013d000e00e802b002e1b843078011000612fc05f801b050e00b400c80051cd604ec00a8462803b1424001c039005a00ac00b86e10c1e00441f88035005e000c2b0801d0042010c499810f024d007600280110056006400b860f0dc200b401c8051006a00bc001801d0ac6321c1f8855104363cc428e8c5314ae160c20783890d86191424385850f2602cc027402f8056005c370860f006a014400c8005002200bc00b821b003a300445f8c8917f61f3423c8c9a803b158c02a8f350f4e0ebc00e8bf680ab158c1f882e3027622b4238821905ae0eac772808307ce0482017c02b002e183c0288019005e0042028c01107e2194c00a402f802e0fc4176805100d600ba028c8950ac600744564003807209e401580170dc2183c01a802d000a00442b183f10436000c01080151e62314c171807911fa0142001c02d0056005c370801107e2001400180551266194c1658d530275015601580170dc2183c01a802d000a00442b183f1043600547988c531752108c028801d036501461828bcc803b0fb41d540038056005c307802d000a00442b1801d000601e40d983ed1451000e2b183f100a23b9c09d88ad0156000a028c01707e21b741988ee71e49007601580170dc2183c01a802d000a05dc10d801c807300b400280110056005c370860f00320fc40328313006a005410c813b05c6257414c8987027601ac00b83f105da00bc7988be918a62ea4211833d007211543c6403987da048a017c88b11461e0c0658a8a805b00ac00b86e10c1e004400d84c11cf639fc6868287017e00340f481a102ba041a00cc02b002e00440028019098208cc39f4019805600442a1800507e200b41318285027600640b380dd05c628bc0cd402d800a00442b1823915ae0194016802f0022001411c80670ac600ac00b860f0dc200d42a18ad70bc2115422986050336079445683f102622492017c02b002e00e200ac015002200140048d1d0276081c105802b002e183c3708561044200bc302402d87da004200ac005005a0c4c16380d300ae08e402e80590026) (q (ReplayFast.packedGroup 4 0x2754050800f08aa15740218e7c801f009400b803302fa145c02d89d50012000c5848005002600ec6e1801f001e2052004c0170066009402c817c800b001408980090c2a004426283990062001408980170006332c00a80570221004600b8033000a00a415a82b90c2a2fca002c00500062eb4004801117220acc30a8bae802300240188003175a005c1cc805f19960052002c0171a62001404540018002006a007c0010021003600081f8800b005c019800d00060144029844f08aa001c4ee864d000a013c73d8ea304a200dc6be8f27178d00362fb8617001a10ac004400d9c720562004c03d000b000c5f88005001a000c2608051193e003c0108d1d001207aa002c01d004615bc64f812f046e009c002845500b900162738001000a00b40e58c3506021f5a013c40f02821d12011c02700190076006801d0046261c013c56f001d008e00e8027001a008c2b78c9f0056015415e881c8057000414684bb014a211426a857b033a00041f2802a804f259c1228bf0803b00744c381270f4e3cd45f883b5075e2f7c5fb8f570072043a00ec00d0e3e110415e80031889003601a8023004e010401f8d1d098207ac02880098e3e0024006801d11b2056417d826f030d00fe01f8bbc80832ef4010803f98c60a8c0018c70804f008c0978967007a) (ReplayFast.packedGroup 2 0xb000200640038017000600cc6ef8053009a00246ea8047003e2c242608f5515c20032000c33d000a00040038ddf0c2a005c7584001802e012400387bf116a00bc03980008013083c003c009002e00cc0038455000600145268b08800b002c0018025002e00cc584800502fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20772 : (runProg 6 (evenMask 217) (s20772,get4 s20772 0) p20772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h76 h86 h88 h90 h96 h100 h102 h104 h108 h112 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s20772 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5080 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R (R Z6362 u24 24) u88 88),Z940,Z940⟩,⟨Z2109,Z7217,Z2109,Z2109⟩,(R u127 Z3165 127)⟩,⟨⟨Z179,Z5305,Z179,Z179⟩,⟨(R Z1177 u88 88),Z6626,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7523 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3467⟩,⟨⟨(R u65 Z434 65),(R Z5564 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1406 32),(R Z6814 u110 110),(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2688,Z3741⟩,⟨⟨Z688,Z6067,Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6992,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2965,Z4783⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5150 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z974,Z6410,Z974,Z974⟩,⟨Z2155,Z7254,Z2155,Z2155⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z233 65),(R (R Z5338 u86 86) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1290,(R Z6727 u110 110),Z1290,Z1290⟩,⟨(R u113 Z2535 113),Z7577,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3553⟩,⟨⟨Z483,(R Z5771 u100 100),Z483,Z483⟩,⟨Z1452,Z6847,Z1452,Z1452⟩,(R u113 Z2744 113),Z3832⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z6122,(R (R Z723 u80 80) u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1789,(R Z7049 u110 110),Z1789,Z1789⟩,Z3008,(R Z4919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5214,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1011,Z6463,Z1011,Z1011⟩,⟨(R u108 Z2218 108),(R (R Z7317 u24 24) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3317⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z5390 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1306,Z6749,Z1306,Z1306⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z7682 u110 110),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3632⟩,⟨⟨(R u79 Z550 79),Z5963,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u32 Z1502 32),Z6906,(R u32 Z1502 32),(R u32 Z1502 32)⟩,(R u127 Z2840 127),Z3878⟩,⟨⟨(R u15 Z759 15),Z6186,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1897,Z7097,Z1897,Z1897⟩,(R u127 Z3057 127),(R (R Z4949 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5274 u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),(R Z6555 u110 110),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2338,(R (R Z7491 u24 24) u88 88),Z2338,Z2338⟩,Z3412⟩,⟨⟨Z353,Z5491,Z353,Z353⟩,⟨Z1387,Z6776,Z1387,Z1387⟩,⟨(R u113 Z2635 113),(R Z7763 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3686⟩,⟨⟨(R u15 Z634 15),Z6018,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z6951 u24 24) u88 88),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R u118 (R u104 Z2888 104) 118),(R Z4744 u76 76)⟩,⟨⟨Z885,Z6255,Z885,Z885⟩,⟨(R u104 Z2006 104),Z7176,(R u104 Z2006 104),(R u104 Z2006 104)⟩,(R u108 Z3107 108),(R Z5054 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5085 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z950,(R (R Z6370 u24 24) u88 88),Z950,Z950⟩,⟨Z2133,Z7227,Z2133,Z2133⟩,Z3196⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z5312,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1235,Z6670,Z1235,Z1235⟩,⟨(R u49 Z2511 49),(R (R Z7530 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3495⟩,⟨⟨(R u65 Z446 65),(R Z5575 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1411 32),Z6820,(R u32 Z1411 32),(R u32 Z1411 32)⟩,(R Z2697 u100 100),Z3771⟩,⟨⟨Z693,(R Z6086 u110 110),Z693,Z693⟩,⟨Z1736,(R Z7012 u110 110),Z1736,Z1736⟩,Z2984,(R Z4796 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5165,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z984,Z6426,Z984,Z984⟩,⟨(R u108 Z2165 108),Z7264,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 Z3254 127)⟩,⟨⟨Z247,(R Z5349 u86 86),Z247,Z247⟩,⟨Z1294,Z6732,Z1294,Z1294⟩,⟨(R u49 Z2543 49),Z7604,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3578⟩,⟨⟨Z503,Z5840,Z503,Z503⟩,⟨Z1478,(R Z6870 u110 110),Z1478,Z1478⟩,(R u118 (R Z2800 u102 102) 118),Z3849⟩,⟨⟨(R u15 Z730 15),Z6134,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1813 u100 100),(R (R Z7068 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z3015 u90 90),(R (R Z4927 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5228 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1018 u88 88),Z6483,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R u108 Z2225 108),(R (R Z7399 u24 24) u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3325⟩,⟨⟨(R u15 Z302 15),(R Z5402 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1343,Z6753,Z1343,Z1343⟩,⟨Z2594,(R Z7693 u110 110),Z2594,Z2594⟩,Z3641⟩,⟨⟨(R u79 Z557 79),Z5978,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1510,(R Z6913 u110 110),Z1510,Z1510⟩,(R u127 Z2849 127),(R Z4126 u86 86)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z6195,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1922 u102 102),Z7107,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3068,(R (R (R Z4969 u76 76) u90 90) u100 100)⟩⟩,⟨⟨⟨Z139,Z5289,Z139,Z139⟩,⟨Z1075,Z6570,Z1075,Z1075⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z7503 u24 24) u88 88),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3420⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5519 u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1392,Z6784,Z1392,Z1392⟩,⟨Z2658,Z7795,Z2658,Z2658⟩,Z3703⟩,⟨⟨(R u79 Z648 79),Z6031,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6958 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2921 49),(R Z4754 u90 90)⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z6298,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z2019,(R (R Z7188 u24 24) u88 88),Z2019,Z2019⟩,(R u108 Z3117 108),Z5065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5103 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z964,(R (R (R Z6386 u24 24) u88 88) u110 110),Z964,Z964⟩,⟨Z2141,Z7240,Z2141,Z2141⟩,(R u118 Z3208 118)⟩,⟨⟨(R u1 Z201 1),(R (R Z5327 u86 86) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1273,Z6706,Z1273,Z1273⟩,⟨(R u113 Z2525 113),(R (R (R Z7542 u24 24) u88 88) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3506⟩,⟨⟨(R u65 Z452 65),Z5591,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1418,Z6828,Z1418,Z1418⟩,(R u49 Z2719 49),Z3794⟩,⟨⟨Z702,Z6103,Z702,Z702⟩,⟨(R Z1762 u100 100),(R (R Z7039 u24 24) u88 88),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2990,(R Z4861 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5193 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z996 u24 24),Z6439,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u108 Z2177 108),(R Z7279 u110 110),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u38 Z262 38),(R Z5362 u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1298,Z6736,Z1298,Z1298⟩,⟨(R u49 Z2550 49),Z7640,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3613⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5899 u24 24) u88 88),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1492,Z6882,Z1492,Z1492⟩,(R u118 (R (R Z2804 u86 86) u102 102) 118),Z3863⟩,⟨⟨(R u15 Z739 15),Z6146,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1822,(R (R Z7085 u24 24) u88 88),Z1822,Z1822⟩,(R u63 Z3024 63),(R Z4932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5241,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1022 u88 88),Z6499,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R u108 Z2271 108),(R (R Z7408 u24 24) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3352⟩,⟨⟨(R u15 Z320 15),(R Z5416 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,Z6758,Z1369,Z1369⟩,⟨(R u49 Z2610 49),Z7711,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3654⟩,⟨⟨(R Z588 u44 44),Z5991,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1514 32),(R (R Z6932 u24 24) u88 88),(R u32 Z1514 32),(R u32 Z1514 32)⟩,Z2859,(R (R Z4274 u86 86) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6203,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1933 38),Z7127,(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z3093,(R (R Z4981 u76 76) u100 100)⟩⟩,⟨⟨⟨Z158,Z5295,Z158,Z158⟩,⟨Z1093,(R Z6586 u110 110),Z1093,Z1093⟩,⟨Z2355,(R (R Z7511 u24 24) u88 88),Z2355,Z2355⟩,Z3437⟩,⟨⟨(R u104 Z386 104),(R Z5531 u90 90),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1397,(R (R Z6795 u24 24) u88 88),Z1397,Z1397⟩,⟨Z2667,(R Z7850 u110 110),Z2667,Z2667⟩,Z3716⟩,⟨⟨(R u79 Z659 79),Z6043,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R Z6978 u110 110),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,(R u113 Z2946 113),(R Z4770 u90 90)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z6326,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R (R Z7203 u24 24) u88 88),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,(R u63 Z3140 63),Z5070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5113 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z969,(R (R Z6398 u24 24) u88 88),Z969,Z969⟩,⟨Z2145,Z7248,Z2145,Z2145⟩,(R u63 Z3234 63)⟩,⟨⟨(R u65 Z225 65),(R (R Z5333 u86 86) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1285 u90 90),Z6719,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u113 Z2529 113),(R (R (R Z7561 u24 24) u88 88) u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3525⟩,⟨⟨Z472,Z5636,Z472,Z472⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6835 u110 110),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,(R u118 (R u113 Z2733 113) 118),Z3826⟩,⟨⟨(R Z718 u80 80),(R (R Z6114 u24 24) u88 88),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1785,Z7043,Z1785,Z1785⟩,Z2997,(R (R Z4905 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5202 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,Z6455,Z1004,Z1004⟩,⟨Z2189,(R Z7289 u110 110),Z2189,Z2189⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z284,(R (R Z5377 u86 86) u100 100),Z284,Z284⟩,⟨Z1302,Z6740,Z1302,Z1302⟩,⟨(R u113 Z2570 113),Z7649,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3617⟩,⟨⟨(R u15 Z517 15),Z5955,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1497,(R Z6897 u110 110),Z1497,Z1497⟩,(R u63 Z2815 63),Z3873⟩,⟨⟨(R u79 Z749 79),Z6166,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1871,(R (R (R Z7091 u24 24) u88 88) u110 110),Z1871,Z1871⟩,(R u127 Z3049 127),(R (R (R Z4938 u76 76) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5269 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1032,Z6535,Z1032,Z1032⟩,⟨Z2295,Z7450,Z2295,Z2295⟩,Z3394⟩,⟨⟨(R u79 Z335 79),(R Z5429 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1376,Z6764,Z1376,Z1376⟩,⟨(R u113 Z2624 113),(R Z7737 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3672⟩,⟨⟨Z618,Z5999,Z618,Z618⟩,⟨Z1536,(R (R Z6947 u24 24) u88 88),Z1536,Z1536⟩,(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z4562 u100 100)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z6222,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1999 u40 40),Z7144,(R Z1999 u40 40),(R Z1999 u40 40)⟩,(R u108 Z3100 108),(R (R Z5019 u76 76) u100 100)⟩⟩,⟨⟨⟨Z162,Z5300,Z162,Z162⟩,⟨(R (R Z1153 u24 24) u31 31),Z6598,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u38 Z2365 38),(R (R (R Z7518 u24 24) u88 88) u110 110),(R u38 Z2365 38),(R u38 Z2365 38)⟩,Z3456⟩,⟨⟨(R u1 Z411 1),(R (R Z5548 u90 90) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u32 Z1401 32),(R (R Z6800 u24 24) u88 88),(R u32 Z1401 32),(R u32 Z1401 32)⟩,Z2672,Z3722⟩,⟨⟨Z676,Z6054,Z676,Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6984,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2955 113),Z4778⟩,⟨⟨Z926,Z6346,Z926,Z926⟩,⟨Z2104,(R (R Z7212 u24 24) u88 88),Z2104,Z2104⟩,(R u127 Z3154 127),(R (R Z5074 u86 86) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5081 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,(R (R Z6363 u24 24) u88 88),Z941,Z941⟩,⟨Z2125,Z7218,Z2125,Z2125⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z188 u76 76),Z5306,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1179 u88 88),(R Z6659 u110 110),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7525 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3488⟩,⟨⟨(R u65 Z437 65),(R Z5567 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1407 32),Z6817,(R u32 Z1407 32),(R u32 Z1407 32)⟩,Z2691,Z3756⟩,⟨⟨Z689,Z6070,Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6998,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2977,(R (R Z4785 u86 86) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z5154 u100 100),Z35,Z35⟩,⟨Z978,Z6411,Z978,Z978⟩,⟨Z2156,Z7256,Z2156,Z2156⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z237 65),(R (R Z5339 u86 86) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1291,Z6728,Z1291,Z1291⟩,⟨(R u113 Z2536 113),(R Z7584 u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3560⟩,⟨⟨Z484,(R Z5772 u100 100),Z484,Z484⟩,⟨Z1464,Z6848,Z1464,Z1464⟩,(R u113 Z2745 113),Z3842⟩,⟨⟨(R u15 Z726 15),Z6126,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1791,Z7050,Z1791,Z1791⟩,Z3012,(R (R Z4921 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5220,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1012,Z6470,Z1012,Z1012⟩,⟨(R u108 Z2219 108),(R (R Z7319 u24 24) u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3318⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z5397 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1307,(R (R Z6750 u24 24) u88 88),Z1307,Z1307⟩,⟨(R u113 Z2575 113),(R Z7684 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3633⟩,⟨⟨(R u79 Z551 79),Z5970,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u32 Z1503 32),Z6907,(R u32 Z1503 32),(R u32 Z1503 32)⟩,(R u127 Z2841 127),Z3879⟩,⟨⟨(R u15 Z760 15),Z6187,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1918 u102 102),Z7098,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3061 127),(R (R Z4950 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5275 u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),Z6558,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2339,(R (R Z7500 u24 24) u88 88),Z2339,Z2339⟩,Z3413⟩,⟨⟨(R Z375 u40 40),(R Z5509 u90 90),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1388,(R (R Z6779 u24 24) u88 88),Z1388,Z1388⟩,⟨(R u113 Z2636 113),Z7767,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3688⟩,⟨⟨(R u79 Z645 79),Z6019,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z6953 u24 24) u88 88),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,(R u118 (R u104 Z2897 104) 118),(R Z4749 u76 76)⟩,⟨⟨Z887,Z6283,Z887,Z887⟩,⟨(R u104 Z2007 104),Z7177,(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u108 Z3111 108),(R Z5057 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5086 u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z951,(R (R Z6371 u24 24) u88 88),Z951,Z951⟩,⟨Z2134,(R Z7234 u110 110),Z2134,Z2134⟩,(R Z3199 u54 54)⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5313 u86 86) u90 90),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1248,(R Z6690 u110 110),Z1248,Z1248⟩,⟨(R u49 Z2515 49),(R (R Z7536 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3496⟩,⟨⟨(R u65 Z447 65),(R Z5579 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1412 32),Z6823,(R u32 Z1412 32),(R u32 Z1412 32)⟩,(R Z2698 u100 100),Z3773⟩,⟨⟨Z694,Z6090,Z694,Z694⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z7031 u110 110),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2986,(R (R Z4816 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5175,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z985,(R Z6434 u110 110),Z985,Z985⟩,⟨(R u108 Z2166 108),(R Z7268 u110 110),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 Z3256 127)⟩,⟨⟨Z255,(R Z5350 u86 86),Z255,Z255⟩,⟨Z1295,Z6733,Z1295,Z1295⟩,⟨(R u49 Z2544 49),Z7631,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3585⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5844,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1479,Z6871,Z1479,Z1479⟩,(R u118 (R Z2801 u86 86) 118),Z3858⟩,⟨⟨(R u15 Z731 15),Z6135,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1814 u100 100),(R (R Z7082 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z3016 u90 90),(R Z4929 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5232 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1019 u88 88),Z6490,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2231,(R (R Z7400 u24 24) u88 88),Z2231,Z2231⟩,Z3327⟩,⟨⟨(R u15 Z308 15),(R Z5405 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1356,Z6754,Z1356,Z1356⟩,⟨(R u49 Z2597 49),Z7694,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3642⟩,⟨⟨(R Z562 u76 76),Z5982,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 Z1511 32),Z6914,(R u32 Z1511 32),(R u32 Z1511 32)⟩,(R u127 Z2850 127),(R Z4213 u100 100)⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z6198,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1923,(R Z7114 u110 110),Z1923,Z1923⟩,Z3071,(R (R Z4972 u76 76) u90 90)⟩⟩,⟨⟨⟨Z141,Z5290,Z141,Z141⟩,⟨Z1081,Z6571,Z1081,Z1081⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z7504 u24 24) u88 88),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3432⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z5522 u90 90) u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1393,(R Z6789 u110 110),Z1393,Z1393⟩,⟨Z2664,Z7816,Z2664,Z2664⟩,Z3704⟩,⟨⟨(R u79 Z656 79),Z6034,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),Z6960,(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,(R u49 Z2932 49),(R Z4758 u100 100)⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z6310,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R Z2029 u111 111),Z7192,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R Z3119 u128 128),Z5066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5105 u90 90) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z965,(R (R (R Z6387 u24 24) u88 88) u110 110),Z965,Z965⟩,⟨Z2142,(R Z7244 u110 110),Z2142,Z2142⟩,(R u118 Z3212 118)⟩,⟨⟨(R u1 Z207 1),(R (R Z5328 u86 86) u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1274,Z6713,Z1274,Z1274⟩,⟨(R u113 Z2526 113),(R (R Z7545 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3510⟩,⟨⟨Z459,(R Z5610 u100 100),Z459,Z459⟩,⟨Z1429,Z6829,Z1429,Z1429⟩,(R u118 (R u113 Z2727 113) 118),Z3799⟩,⟨⟨Z703,Z6107,Z703,Z703⟩,⟨(R Z1763 u102 102),Z7040,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2991,(R Z4867 u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5198 u86 86) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z998,Z6446,Z998,Z998⟩,⟨(R u108 Z2178 108),Z7280,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩,⟨⟨(R u38 Z263 38),(R (R Z5374 u86 86) u100 100),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1299,Z6737,Z1299,Z1299⟩,⟨(R u49 Z2551 49),Z7642,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3614⟩,⟨⟨(R Z510 u90 90),Z5907,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1494,Z6884,Z1494,Z1494⟩,(R u118 (R (R Z2805 u86 86) u102 102) 118),Z3864⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z6155 u110 110),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1828,(R (R Z7086 u24 24) u88 88),Z1828,Z1828⟩,(R u63 Z3025 63),(R Z4934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5244,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,Z6522,Z1023,Z1023⟩,⟨(R u112 (R u108 Z2274 108) 112),(R (R Z7410 u24 24) u88 88),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,Z3357⟩,⟨⟨(R u79 Z328 79),(R (R Z5421 u90 90) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,(R Z6760 u110 110),Z1370,Z1370⟩,⟨(R u113 Z2621 113),(R Z7727 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3661⟩,⟨⟨(R Z589 u44 44),Z5994,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u32 Z1515 32),Z6936,(R u32 Z1515 32),(R u32 Z1515 32)⟩,(R (R Z2880 u40 40) u54 54),(R Z4394 u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6211,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1942 38),Z7128,(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R Z3094 u44 44),(R Z4984 u76 76)⟩⟩,⟨⟨⟨Z159,Z5296,Z159,Z159⟩,⟨(R (R Z1100 u24 24) u54 54),(R Z6587 u110 110),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u38 Z2356 38),(R (R Z7512 u24 24) u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3439⟩,⟨⟨(R u104 Z392 104),(R (R Z5543 u90 90) u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1398,(R (R Z6796 u24 24) u88 88),Z1398,Z1398⟩,Z2669,Z3718⟩,⟨⟨(R u79 Z660 79),(R (R Z6046 u24 24) u88 88),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),Z6979,(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,(R u113 Z2947 113),(R Z4774 u100 100)⟩,⟨⟨Z917,(R Z6334 u110 110),Z917,Z917⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z7204 u24 24) u88 88),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,(R u127 Z3151 127),Z5071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5114 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R Z6399 u24 24) u88 88),Z970,Z970⟩,⟨Z2146,Z7249,Z2146,Z2146⟩,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z226 65),(R (R Z5334 u86 86) u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1286 u90 90),Z6720,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u113 Z2530 113),(R (R (R Z7563 u24 24) u88 88) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3528⟩,⟨⟨Z475,(R Z5761 u100 100),Z475,Z475⟩,⟨(R (R Z1445 u76 76) u96 96),Z6836,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,(R u113 Z2738 113),Z3829⟩,⟨⟨(R (R Z719 u80 80) u110 110),(R (R Z6115 u24 24) u88 88),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨Z1786,Z7044,Z1786,Z1786⟩,Z3002,(R (R Z4907 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5203 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,Z6458,Z1005,Z1005⟩,⟨(R Z2212 u44 44),Z7291,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z294 u86 86),(R (R Z5379 u86 86) u100 100),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1303,(R Z6744 u110 110),Z1303,Z1303⟩,⟨(R u113 Z2571 113),(R Z7656 u110 110),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3618⟩,⟨⟨(R u15 Z518 15),Z5958,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1499,Z6898,Z1499,Z1499⟩,(R u63 Z2826 63),Z3874⟩,⟨⟨(R u79 Z751 79),(R (R Z6178 u24 24) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1873 38),(R (R Z7092 u24 24) u88 88),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u127 Z3050 127),(R (R Z4939 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5270 u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1037,Z6538,Z1037,Z1037⟩,⟨Z2300,Z7458,Z2300,Z2300⟩,Z3395⟩,⟨⟨(R u79 Z340 79),Z5436,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1377,(R (R Z6765 u24 24) u88 88),Z1377,Z1377⟩,⟨(R u113 Z2632 113),Z7740,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3680⟩,⟨⟨(R u15 Z621 15),Z6006,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z6948 u24 24) u88 88),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,(R (R Z2884 u24 24) u40 40),(R Z4734 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6223,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R Z7167 u110 110),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3101,(R Z5029 u76 76)⟩⟩,⟨⟨⟨Z164,Z5301,Z164,Z164⟩,⟨(R (R Z1154 u24 24) u31 31),Z6607,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u38 Z2366 38),(R (R Z7519 u24 24) u88 88),(R u38 Z2366 38),(R u38 Z2366 38)⟩,Z3458⟩,⟨⟨(R u1 Z414 1),(R (R Z5549 u90 90) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1402,(R (R (R Z6802 u24 24) u88 88) u110 110),Z1402,Z1402⟩,Z2673,Z3724⟩,⟨⟨Z677,Z6058,Z677,Z677⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6988 u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2956 113),Z4779⟩,⟨⟨Z927,(R (R Z6350 u24 24) u88 88),Z927,Z927⟩,⟨Z2105,(R (R Z7214 u24 24) u88 88),Z2105,Z2105⟩,(R u127 Z3162 127),(R Z5075 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5082 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z948,(R (R Z6366 u24 24) u88 88),Z948,Z948⟩,⟨Z2130,Z7224,Z2130,Z2130⟩,Z3175⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z5310,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1180 u88 88),Z6662,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7527 u24 24) u88 88) u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3489⟩,⟨⟨(R u65 Z440 65),(R Z5569 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1408,Z6818,Z1408,Z1408⟩,(R Z2694 u100 100),Z3763⟩,⟨⟨Z690,Z6071,Z690,Z690⟩,⟨Z1712,(R Z7005 u110 110),Z1712,Z1712⟩,Z2978,(R (R Z4789 u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5155 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z979,Z6414,Z979,Z979⟩,⟨(R Z2162 u44 44),Z7259,(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R u65 Z238 65),(R (R Z5342 u86 86) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1292,Z6730,Z1292,Z1292⟩,⟨(R u113 Z2540 113),Z7587,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3572⟩,⟨⟨Z485,(R Z5773 u100 100),Z485,Z485⟩,⟨(R Z1470 u31 31),(R Z6852 u110 110),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u118 Z2781 118),Z3847⟩,⟨⟨(R u15 Z727 15),Z6130,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1809,Z7052,Z1809,Z1809⟩,(R Z3013 u90 90),(R (R Z4923 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5222 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1016,(R Z6478 u110 110),Z1016,Z1016⟩,⟨(R u108 Z2223 108),Z7340,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3320⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z5400 u86 86),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1308,Z6751,Z1308,Z1308⟩,⟨(R u113 Z2576 113),Z7688,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3637⟩,⟨⟨(R u79 Z555 79),(R (R Z5974 u24 24) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1504 32),Z6909,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u127 Z2846 127),Z3880⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z6190,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1919 u102 102),Z7104,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3062 127),(R Z4959 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5276 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1072 u86 86),Z6559,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2340,(R (R Z7501 u24 24) u88 88),Z2340,Z2340⟩,Z3417⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5511 u90 90) u100 100),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1389,Z6780,Z1389,Z1389⟩,⟨Z2645,(R Z7783 u110 110),Z2645,Z2645⟩,Z3697⟩,⟨⟨(R u79 Z646 79),Z6026,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2912,Z4751⟩,⟨⟨Z888,(R (R Z6294 u24 24) u88 88),Z888,Z888⟩,⟨(R u104 Z2009 104),(R Z7184 u110 110),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3112,(R Z5059 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5087 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z952,(R (R Z6378 u24 24) u88 88),Z952,Z952⟩,⟨Z2135,Z7235,Z2135,Z2135⟩,Z3200⟩,⟨⟨Z194,(R (R Z5317 u86 86) u100 100),Z194,Z194⟩,⟨Z1259,(R Z6691 u110 110),Z1259,Z1259⟩,⟨(R u49 Z2518 49),(R (R Z7538 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3498⟩,⟨⟨(R u65 Z449 65),(R Z5584 u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1413 32),(R Z6825 u110 110),(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R Z2699 u100 100),Z3774⟩,⟨⟨Z695,Z6098,Z695,Z695⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z7033 u110 110),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,Z2988,(R Z4819 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5177,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z986,(R Z6435 u110 110),Z986,Z986⟩,⟨Z2172,Z7269,Z2172,Z2172⟩,(R u127 Z3257 127)⟩,⟨⟨(R u38 Z256 38),(R (R Z5353 u86 86) u100 100),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1296,(R (R Z6734 u24 24) u88 88),Z1296,Z1296⟩,⟨(R u49 Z2545 49),Z7633,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3589⟩,⟨⟨(R Z507 u76 76),Z5850,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1480,Z6873,Z1480,Z1480⟩,(R u118 (R (R Z2802 u86 86) u102 102) 118),Z3860⟩,⟨⟨(R u15 Z732 15),Z6138,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1815 u100 100),(R (R Z7083 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z3017 u90 90),(R Z4930 u76 76)⟩⟩,⟨⟨⟨Z88,(R Z5234 u90 90),Z88,Z88⟩,⟨Z1020,Z6494,Z1020,Z1020⟩,⟨(R Z2241 u111 111),(R (R Z7401 u24 24) u88 88),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3328⟩,⟨⟨(R u15 Z309 15),(R Z5409 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1364 u31 31),Z6755,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2598 49),Z7702,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3644⟩,⟨⟨Z567,Z5983,Z567,Z567⟩,⟨(R u32 Z1512 32),Z6916,(R u32 Z1512 32),(R u32 Z1512 32)⟩,(R u127 Z2852 127),(R Z4215 u100 100)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6199,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1929 38),Z7117,(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z3082,(R (R Z4976 u76 76) u90 90)⟩⟩,⟨⟨⟨Z146,Z5292,Z146,Z146⟩,⟨Z1082,Z6578,Z1082,Z1082⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R (R Z7508 u24 24) u88 88) u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3433⟩,⟨⟨Z380,(R Z5525 u90 90),Z380,Z380⟩,⟨Z1394,Z6790,Z1394,Z1394⟩,⟨Z2665,(R Z7837 u110 110),Z2665,Z2665⟩,Z3706⟩,⟨⟨(R u79 Z657 79),Z6035,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),Z6971,(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,(R u113 Z2940 113),Z4761⟩,⟨⟨(R Z913 u86 86),Z6314,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u112 (R u104 Z2064 104) 112),(R Z7198 u110 110),(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,(R u63 Z3127 63),Z5067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5108 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z966,(R (R Z6390 u24 24) u88 88),Z966,Z966⟩,⟨Z2143,Z7245,Z2143,Z2143⟩,(R u118 Z3221 118)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z5330 u86 86) u90 90) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1282 u90 90),Z6714,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 Z2527 113),(R (R (R Z7553 u24 24) u88 88) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3517⟩,⟨⟨Z460,Z5625,Z460,Z460⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6830,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,(R u118 (R u113 Z2731 113) 118),Z3800⟩,⟨⟨Z705,Z6110,Z705,Z705⟩,⟨Z1765,Z7041,Z1765,Z1765⟩,Z2992,Z4886⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5200 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z999,Z6450,Z999,Z999⟩,⟨Z2182,Z7282,Z2182,Z2182⟩,(R u63 Z3265 63)⟩,⟨⟨(R u38 Z267 38),(R (R Z5375 u86 86) u100 100),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1300,Z6738,Z1300,Z1300⟩,⟨(R u118 (R u113 Z2568 113) 118),Z7643,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3615⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z5943,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1495,(R (R Z6887 u24 24) u88 88),Z1495,Z1495⟩,Z2806,Z3866⟩,⟨⟨(R u79 Z747 79),Z6158,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1834,(R (R Z7087 u24 24) u88 88),Z1834,Z1834⟩,(R u63 Z3037 63),(R Z4935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5245,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1025,Z6530,Z1025,Z1025⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z7440 u110 110),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,Z3359⟩,⟨⟨(R u79 Z331 79),(R Z5423 u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1371,Z6761,Z1371,Z1371⟩,⟨(R u113 Z2622 113),(R Z7729 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3663⟩,⟨⟨(R Z590 u44 44),Z5995,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1516 32),Z6938,(R u32 Z1516 32),(R u32 Z1516 32)⟩,(R (R Z2881 u24 24) u54 54),(R Z4414 u90 90)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z6218 u110 110),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),Z7136,(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,(R Z3096 u44 44),(R Z4989 u76 76)⟩⟩,⟨⟨⟨Z160,Z5297,Z160,Z160⟩,⟨Z1129,Z6590,Z1129,Z1129⟩,⟨(R u38 Z2357 38),(R (R Z7513 u24 24) u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3452⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5544 u90 90) u100 100),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u32 Z1399 32),(R (R Z6797 u24 24) u88 88),(R u32 Z1399 32),(R u32 Z1399 32)⟩,Z2670,Z3719⟩,⟨⟨Z669,(R (R Z6047 u24 24) u88 88),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6981,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2952 113),Z4776⟩,⟨⟨Z922,Z6338,Z922,Z922⟩,⟨Z2083,(R (R Z7205 u24 24) u88 88),Z2083,Z2083⟩,(R u127 Z3152 127),Z5072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5128 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z972,Z6402,Z972,Z972⟩,⟨Z2153,Z7251,Z2153,Z2153⟩,(R u63 Z3237 63)⟩,⟨⟨(R u65 Z227 65),(R (R Z5335 u86 86) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,Z6721,Z1287,Z1287⟩,⟨(R u113 Z2531 113),(R (R Z7565 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3536⟩,⟨⟨Z478,(R Z5768 u100 100),Z478,Z478⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6842,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,(R u113 Z2739 113),Z3830⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z6118,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨Z1787,Z7045,Z1787,Z1787⟩,Z3003,(R Z4914 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5205 u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1006,Z6459,Z1006,Z1006⟩,⟨(R Z2214 u44 44),(R (R Z7308 u24 24) u88 88),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R Z295 u102 102),(R (R Z5380 u86 86) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1304,Z6747,Z1304,Z1304⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7657,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3619⟩,⟨⟨(R u15 Z519 15),Z5959,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1500,(R (R Z6903 u24 24) u88 88),Z1500,Z1500⟩,(R u127 Z2834 127),Z3875⟩,⟨⟨(R u79 Z754 79),(R (R Z6179 u24 24) u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1874 38),(R (R Z7094 u24 24) u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u127 Z3051 127),(R (R (R Z4942 u76 76) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5271 u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1048,Z6546,Z1048,Z1048⟩,⟨Z2318,(R (R Z7489 u24 24) u88 88),Z2318,Z2318⟩,Z3397⟩,⟨⟨(R u79 Z343 79),Z5447,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,Z6767,Z1381,Z1381⟩,⟨(R u113 Z2633 113),(R Z7744 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3682⟩,⟨⟨(R u15 Z622 15),(R Z6014 u110 110),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z6949 u24 24) u88 88),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R Z4735 u76 76) u86 86)⟩,⟨⟨Z864,Z6230,Z864,Z864⟩,⟨(R Z2002 u40 40),Z7171,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u108 Z3105 108),(R Z5039 u76 76)⟩⟩,⟨⟨⟨Z165,Z5302,Z165,Z165⟩,⟨Z1168,(R Z6614 u110 110),Z1168,Z1168⟩,⟨Z2367,(R (R Z7521 u24 24) u88 88),Z2367,Z2367⟩,Z3460⟩,⟨⟨(R u1 Z415 1),(R (R Z5550 u90 90) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,(R (R Z6803 u24 24) u88 88),Z1404,Z1404⟩,Z2680,Z3735⟩,⟨⟨Z682,Z6062,Z682,Z682⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6989,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2958 113),Z4781⟩,⟨⟨Z934,(R (R Z6354 u24 24) u88 88),Z934,Z934⟩,⟨Z2107,Z7215,Z2107,Z2107⟩,(R u127 Z3163 127),(R Z5076 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5083 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z949,(R (R Z6367 u24 24) u88 88),Z949,Z949⟩,⟨Z2131,Z7226,Z2131,Z2131⟩,Z3177⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z5311,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1181,Z6663,Z1181,Z1181⟩,⟨(R u49 Z2509 49),(R (R Z7528 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3493⟩,⟨⟨(R u65 Z441 65),(R Z5571 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1410,Z6819,Z1410,Z1410⟩,(R Z2696 u100 100),Z3765⟩,⟨⟨Z691,Z6078,Z691,Z691⟩,⟨(R u38 Z1723 38),Z7006,(R u38 Z1723 38),(R u38 Z1723 38)⟩,Z2981,(R Z4792 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5156 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z980,Z6418,Z980,Z980⟩,⟨(R u108 Z2164 108),Z7262,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z239 65),(R Z5345 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1293,Z6731,Z1293,Z1293⟩,⟨Z2541,Z7596,Z2541,Z2541⟩,Z3575⟩,⟨⟨Z492,(R Z5788 u100 100),Z492,Z492⟩,⟨(R Z1471 u31 31),Z6855,(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u118 Z2790 118),Z3848⟩,⟨⟨(R u15 Z728 15),Z6131,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1812 u100 100),(R (R Z7054 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z3014 u90 90),(R Z4924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5225 u90 90) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1017 u88 88),Z6482,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u108 Z2224 108),Z7350,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3324⟩,⟨⟨Z300,(R Z5401 u86 86),Z300,Z300⟩,⟨Z1341,Z6752,Z1341,Z1341⟩,⟨(R u113 Z2577 113),Z7689,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3639⟩,⟨⟨(R u79 Z556 79),(R (R Z5975 u24 24) u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1505,Z6911,Z1505,Z1505⟩,(R u127 Z2847 127),Z3881⟩,⟨⟨(R u15 Z763 15),Z6194,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),Z7106,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3063 127),(R (R Z4966 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5285,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),Z6566,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7502 u24 24) u88 88),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3418⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5514 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1390,Z6783,Z1390,Z1390⟩,⟨Z2647,(R Z7793 u110 110),Z2647,Z2647⟩,Z3699⟩,⟨⟨(R u79 Z647 79),Z6030,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6956 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u49 Z2920 49),(R Z4752 u86 86)⟩,⟨⟨Z889,(R (R Z6295 u24 24) u88 88),Z889,Z889⟩,⟨(R u104 Z2010 104),Z7185,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u108 Z3113 108),(R Z5063 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5102 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,(R (R Z6379 u24 24) u88 88),Z960,Z960⟩,⟨Z2136,Z7237,Z2136,Z2136⟩,(R Z3201 u54 54)⟩,⟨⟨(R u1 Z200 1),(R Z5320 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1260,(R Z6698 u110 110),Z1260,Z1260⟩,⟨(R u49 Z2524 49),(R (R Z7540 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3500⟩,⟨⟨(R u65 Z450 65),(R Z5586 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1414,Z6826,Z1414,Z1414⟩,Z2700,Z3793⟩,⟨⟨Z697,Z6102,Z697,Z697⟩,⟨(R (R Z1761 u100 100) u102 102),Z7035,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,Z2989,(R Z4824 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5190,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,Z6438,Z990,Z990⟩,⟨(R u108 Z2176 108),Z7271,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u127 Z3259 127)⟩,⟨⟨Z261,(R Z5356 u86 86),Z261,Z261⟩,⟨Z1297,Z6735,Z1297,Z1297⟩,⟨(R u49 Z2549 49),(R Z7639 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3591⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z5851,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1481,(R Z6880 u110 110),Z1481,Z1481⟩,(R u118 (R (R Z2803 u86 86) u102 102) 118),Z3861⟩,⟨⟨(R u15 Z735 15),Z6139,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,(R (R Z7084 u24 24) u88 88),Z1821,Z1821⟩,Z3018,(R Z4931 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5237 u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1021 u88 88),Z6498,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u112 (R u108 Z2269 108) 112),(R (R Z7402 u24 24) u88 88),(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,Z3351⟩,⟨⟨(R u15 Z314 15),(R Z5415 u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1366 u31 31),Z6756,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2607 49),(R Z7708 u110 110),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3651⟩,⟨⟨Z579,Z5990,Z579,Z579⟩,⟨(R u32 Z1513 32),(R (R Z6918 u24 24) u88 88),(R u32 Z1513 32),(R u32 Z1513 32)⟩,Z2855,Z4247⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6202,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1931 38),(R Z7124 u110 110),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3086,(R (R Z4977 u76 76) u90 90)⟩⟩,⟨⟨⟨Z152,Z5293,Z152,Z152⟩,⟨Z1084,Z6579,Z1084,Z1084⟩,⟨(R u38 Z2353 38),(R (R Z7509 u24 24) u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3434⟩,⟨⟨(R u104 Z383 104),(R Z5530 u90 90),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u32 Z1395 32),(R (R Z6794 u24 24) u88 88),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2666,Z7841,Z2666,Z2666⟩,Z3708⟩,⟨⟨(R u79 Z658 79),Z6042,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6976,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,(R u113 Z2943 113),(R Z4768 u86 86)⟩,⟨⟨(R Z914 u90 90),Z6318,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u112 (R u104 Z2065 104) 112),(R (R Z7202 u24 24) u88 88),(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,(R u63 Z3128 63),Z5068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5112 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,(R (R Z6391 u24 24) u88 88),Z967,Z967⟩,⟨Z2144,Z7247,Z2144,Z2144⟩,(R (R Z3226 u110 110) u128 128)⟩,⟨⟨(R u65 Z221 65),(R (R Z5332 u86 86) u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1283 u90 90),(R (R Z6717 u24 24) u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u113 Z2528 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3524⟩,⟨⟨Z471,Z5635,Z471,Z471⟩,⟨(R (R Z1442 u90 90) u96 96),Z6833,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,(R u118 (R u113 Z2732 113) 118),Z3823⟩,⟨⟨Z714,Z6111,Z714,Z714⟩,⟨Z1770,Z7042,Z1770,Z1770⟩,Z2994,(R Z4904 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5201 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1000,Z6454,Z1000,Z1000⟩,⟨(R Z2187 u110 110),(R Z7287 u110 110),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u63 Z3266 63)⟩,⟨⟨Z275,(R (R Z5376 u86 86) u100 100),Z275,Z275⟩,⟨Z1301,Z6739,Z1301,Z1301⟩,⟨(R u113 Z2569 113),(R Z7648 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3616⟩,⟨⟨Z512,Z5954,Z512,Z512⟩,⟨Z1496,Z6889,Z1496,Z1496⟩,(R u63 Z2814 63),Z3868⟩,⟨⟨(R u79 Z748 79),Z6159,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z7089 u24 24) u88 88),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,(R u127 Z3045 127),(R Z4936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5248 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,Z6534,Z1031,Z1031⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z7444,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3392⟩,⟨⟨(R u79 Z334 79),(R Z5424 u90 90),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1375,Z6763,Z1375,Z1375⟩,⟨(R u113 Z2623 113),Z7733,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3670⟩,⟨⟨(R Z591 u44 44),Z5998,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1520,(R Z6942 u110 110),Z1520,Z1520⟩,(R (R (R Z2882 u24 24) u40 40) u54 54),(R Z4416 u90 90)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6219 u110 110),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z7141 u110 110),Z1977,Z1977⟩,Z3099,(R (R Z5014 u76 76) u100 100)⟩⟩,⟨⟨⟨Z161,Z5298,Z161,Z161⟩,⟨Z1141,Z6591,Z1141,Z1141⟩,⟨Z2358,(R (R Z7514 u24 24) u88 88),Z2358,Z2358⟩,Z3454⟩,⟨⟨Z406,(R (R Z5546 u90 90) u100 100),Z406,Z406⟩,⟨(R u32 Z1400 32),(R (R Z6798 u24 24) u88 88),(R u32 Z1400 32),(R u32 Z1400 32)⟩,Z2671,Z3721⟩,⟨⟨Z671,Z6050,Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6982,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2953 113),Z4777⟩,⟨⟨Z925,Z6339,Z925,Z925⟩,⟨Z2084,(R (R Z7206 u24 24) u88 88),Z2084,Z2084⟩,(R u127 Z3153 127),(R Z5073 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5137,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z6406,Z973,Z973⟩,⟨Z2154,(R Z7253 u110 110),Z2154,Z2154⟩,(R u63 Z3238 63)⟩,⟨⟨(R u65 Z232 65),(R (R Z5337 u86 86) u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1289,Z6722,Z1289,Z1289⟩,⟨(R u113 Z2534 113),Z7567,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3538⟩,⟨⟨Z482,(R Z5769 u100 100),Z482,Z482⟩,⟨Z1447,(R Z6844 u110 110),Z1447,Z1447⟩,(R u113 Z2743 113),Z3831⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z6119,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1788,Z7047,Z1788,Z1788⟩,Z3005,(R Z4918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5206 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1010,Z6462,Z1010,Z1010⟩,⟨(R u108 Z2217 108),(R (R Z7309 u24 24) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5381 u86 86) u100 100),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1305,Z6748,Z1305,Z1305⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z7674 u110 110),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3620⟩,⟨⟨(R u15 Z531 15),Z5962,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1501 32),Z6905,(R u32 Z1501 32),(R u32 Z1501 32)⟩,(R u127 Z2837 127),Z3876⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z6182,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u38 Z1879 38),Z7096,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u127 Z3056 127),(R (R Z4945 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5272 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1063,Z6547,Z1063,Z1063⟩,⟨Z2319,(R (R Z7490 u24 24) u88 88),Z2319,Z2319⟩,Z3399⟩,⟨⟨(R u79 Z346 79),Z5481,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,Z6768,Z1382,Z1382⟩,⟨(R u113 Z2634 113),Z7756,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3684⟩,⟨⟨(R u15 Z633 15),(R Z6015 u110 110),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6950 u24 24) u88 88),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u118 Z2886 118),(R (R Z4737 u76 76) u90 90)⟩,⟨⟨Z875,(R (R Z6238 u24 24) u88 88),Z875,Z875⟩,⟨(R u104 Z2004 104),(R (R Z7174 u24 24) u88 88),(R u104 Z2004 104),(R u104 Z2004 104)⟩,Z3106,(R Z5041 u76 76)⟩⟩,⟨⟨⟨Z173,Z5304,Z173,Z173⟩,⟨(R Z1176 u88 88),Z6619,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2368 38),(R (R Z7522 u24 24) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3465⟩,⟨⟨(R u1 Z426 1),(R Z5559 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u32 Z1405 32),(R (R Z6805 u24 24) u88 88),(R u32 Z1405 32),(R u32 Z1405 32)⟩,Z2682,Z3739⟩,⟨⟨Z683,Z6066,Z683,Z683⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6991,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2961,Z4782⟩,⟨⟨Z935,(R (R Z6358 u24 24) u88 88),Z935,Z935⟩,⟨Z2108,Z7216,Z2108,Z2108⟩,(R u127 Z3164 127),(R (R Z5078 u86 86) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20772 ok20772)
