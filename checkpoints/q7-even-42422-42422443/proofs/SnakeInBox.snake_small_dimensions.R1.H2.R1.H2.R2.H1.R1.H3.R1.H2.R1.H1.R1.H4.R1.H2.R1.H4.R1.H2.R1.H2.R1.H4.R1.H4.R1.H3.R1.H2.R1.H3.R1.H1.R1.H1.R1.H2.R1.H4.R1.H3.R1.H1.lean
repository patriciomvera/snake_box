import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s35000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 972858889278717972) (lf 57349)) (node (lf 2214830097) (lf 1117010368419266646) (lf 2214830097) (lf 2214830097)) (node (lf 44535120453701) (lf 109956800512044) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175194347) (lf 860285394758287372) (lf 16175194347) (lf 16175194347))) (node (node (lf 4899151881) (lf 3506553) (lf 101166210285606) (lf 4899151881)) (node (lf 8633913991695749628042) (lf 810733698323546136) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130855776895118) (lf 963869282075836468) (lf 130855776895118) (lf 130855776895118)) (node (lf 16712130775) (lf 1062960569982378058) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035389081661512728588) (lf 963859940924637212) (lf 9002956965054864048184) (lf 10035389081661512728588)) (node (lf 12148056213) (lf 113254932774936) (lf 12148056213) (lf 12148056213)) (node (lf 66526426882133) (lf 113254932774976) (lf 66526426882133) (lf 66526426882133)) (node (lf 17249050861) (lf 7748515291257270468616) (lf 17249050861) (lf 17249050861))) (node (node (lf 84628054252200188107210760) (lf 113260637044800) (lf 129756465823826) (lf 84628054252200188107210760)) (node (lf 16845856923) (lf 1134992876326354972) (lf 16845856923) (lf 16845856923)) (node (lf 1876069) (lf 1080981565829988428) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 7969876222341210996748) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335435) (lf 3342673) (lf 7231889378995314442276) (lf 1335435)) (node (lf 1351717) (lf 819734300642705424) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 117653516222508) (lf 119310502109321) (lf 119310502109321)) (node (lf 1657395039200723024) (lf 882786897200971796) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 5033517067) (lf 89619861536784) (lf 7231952432688632627242) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 5100634136) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226540187664) (lf 1135007169977516086) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13872528070710259286072) (lf 6272523563778688778248) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5570453523) (lf 113262784528428) (lf 13153992772) (lf 5570453523)) (node (lf 135802102669463) (lf 138546787287064) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033349713947) (lf 138546787287104) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138689183988937637950) (lf 118756383326216) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 109956800512035) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 927827290783072284) (lf 516151) (lf 516151)) (node (lf 16040911015) (lf 9298122896727891165262) (lf 16040911015) (lf 16040911015)) (node (lf 3522847) (lf 1062926485121794060) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 7969822192339821985828) (lf 9463472261)) (node (lf 56628540137479) (lf 1080943082922672144) (lf 56628540137479) (lf 56628540137479)) (node (lf 1053962173398212802) (lf 837765193840148526) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315699) (lf 11006631972) (lf 16846315699) (lf 16846315699))) (node (node (lf 42334217707533) (lf 89620666875928) (lf 129753781469226) (lf 42334217707533)) (node (lf 133602945179827) (lf 1116991671687872536) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610195) (lf 1135007169977679926) (lf 64327403610195) (lf 64327403610195)) (node (lf 8389615731) (lf 81372987424776) (lf 8389615731) (lf 8389615731))) (node (node (lf 46732801155093) (lf 95668451049518) (lf 1098987168514834502) (lf 46732801155093)) (node (lf 35737953558553) (lf 927827290380140572) (lf 35737953558553) (lf 35737953558553)) (node (lf 1794205) (lf 1135017065582264392) (lf 1794205) (lf 1794205)) (node (lf 8658034801) (lf 738667310071709708) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813397) (lf 13086916684) (lf 10805813397) (lf 10805813397)) (node (lf 1728707) (lf 900815587817930796) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 9150566962934502342742) (lf 16846250187) (lf 16846250187)) (node (lf 3440943) (lf 7231871355800711905300) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4765048839) (lf 3408241) (lf 972867685371740196) (lf 4765048839)) (node (lf 162731479302152) (lf 7896134284241535614992) (lf 162731479302152) (lf 162731479302152)) (node (lf 12249124497688531337228) (lf 98961147297844) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136905641205941) (lf 12819300408) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1171471) (lf 131954482479128) (lf 9002893914660080746552) (lf 1171471)) (node (lf 31339638464533) (lf 5100797976) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 981886979388637242) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926889558125) (lf 7305676339897124077576) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159251) (lf 107214866481210) (lf 8707836091368343273546) (lf 12282159251)) (node (lf 12416630964) (lf 819740899725983772) (lf 12416630964) (lf 12416630964)) (node (lf 1892581) (lf 9298140907827865796680) (lf 1892581) (lf 1892581)) (node (lf 3457291) (lf 7231925394598193938444) (lf 3457291) (lf 3457291))) (node (node (lf 778263) (lf 981897979403911246) (lf 778263) (lf 778263)) (node (lf 98531217821735768226848834) (lf 1135007169977434156) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 110016824881924623630434348) (lf 107764958093380) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3522875) (lf 9002839851673342902292) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3162443) (lf 7969939277134040809492) (lf 155659)) (node (lf 4362346513) (lf 1080983770423492698) (lf 4362346513) (lf 4362346513)) (node (lf 44535120453641) (lf 1117002666804314156) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040943823) (lf 909832137485139980) (lf 16040943823) (lf 16040943823))) (node (node (lf 79174032212100) (lf 3375485) (lf 9002893904764476096550) (lf 79174032212100)) (node (lf 59926403915789) (lf 85767007469592) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843434573) (lf 8043744285419708792884) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577781975) (lf 972892974609006674) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956877) (lf 1116999920441557020) (lf 129754720993336) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 131948912148504) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426882073) (lf 131948912148544) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072821) (lf 108860778528776) (lf 2072821) (lf 2072821))) (node (node (lf 6107144219) (lf 117660831105088) (lf 134154915053656) (lf 6107144219)) (node (lf 12550840477) (lf 7896107269240841109532) (lf 12550840477) (lf 12550840477)) (node (lf 7852564549) (lf 1117012562409111628) (lf 7852564549) (lf 7852564549)) (node (lf 3522841) (lf 108861046964236) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7158066364012550996100) (lf 3293523) (lf 7969759141945038684196) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 79170474541072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118760746303624) (lf 138546787287084) (lf 118760746303624) (lf 118760746303624)) (node (lf 140753663541484) (lf 9932890132) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476770955) (lf 107212047908880) (lf 8707691958588081111082) (lf 11476770955)) (node (lf 16107552912) (lf 119852807585816) (lf 16107552912) (lf 16107552912)) (node (lf 102158438020456222141603906) (lf 7896107283534492270646) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775325369) (lf 7453115184498247565320) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161191059) (lf 119857706909740) (lf 115461874925636) (lf 14161191059)) (node (lf 135801968320663) (lf 1135024762163740696) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844702937114) (lf 1135024762163740736) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105535) (lf 6051198665889813790732) (lf 2105535) (lf 2105535))) (node (node (lf 10477894764999764770828) (lf 981894680869027912) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564847) (lf 9150512887853136592924) (lf 1564847) (lf 1564847)) (node (lf 1108016365720617126) (lf 9298239990318203011150) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3260709) (lf 9002956940865608237068) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 7453367401470543560740) (lf 10000375941)) (node (lf 127005338427527) (lf 819734302656217104) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535388921925) (lf 981880382318706734) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727597867109) (lf 860288695306485802) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 81000834017446539126980612) (lf 102265520603160) (lf 101167015591986) (lf 81000834017446539126980612)) (node (lf 133603213598867) (lf 927841584031383576) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158293) (lf 9150666024534118629430) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599027) (lf 7305649318299359805448) (lf 16980599027) (lf 16980599027))) (node (node (lf 99516339626131) (lf 1116999921649516590) (lf 118760544075846) (lf 99516339626131)) (node (lf 66524279136281) (lf 1080949679992438812) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 9150512912042392404040) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 6272640659568023879692) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537312397) (lf 119859854393420) (lf 10537312397) (lf 10537312397)) (node (lf 97926090784102505085681668) (lf 900818886352863276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941613) (lf 9298276023513268551766) (lf 1941613) (lf 1941613)) (node (lf 3309875) (lf 6789167512429386874900) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355786375) (lf 3506545) (lf 7969939285930133831716) (lf 13355786375)) (node (lf 58827831877675) (lf 963849490866536464) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535523139599) (lf 1116991671687970868) (lf 44535523139599) (lf 44535523139599)) (node (lf 1135043461982863540) (lf 945863680263340100) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 9731956875) (lf 89620667007004) (lf 108863999754296) (lf 9731956875)) (node (lf 12416622771) (lf 119852807749656) (lf 12416622771) (lf 12416622771)) (node (lf 119311441649815) (lf 9150548933142830039098) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711438235534573676) (lf 8707628889501600137224) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 14429905047) (lf 107214866579514) (lf 9003074068540780544074) (lf 14429905047)) (node (lf 16644513972) (lf 9297978754052024352796) (lf 16644513972) (lf 16644513972)) (node (lf 1876131) (lf 113255335444556) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 7231952416195958210572) (lf 3293453) (lf 3293453))) (node (node (lf 1319063) (lf 1135020366734786638) (lf 1319063) (lf 1319063)) (node (lf 118211393167559) (lf 1080966172666970156) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104396091621) (lf 630578720997998600) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440961) (lf 7969876226739257507860) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 118757188632596) (lf 1204357)) (node (lf 303139) (lf 1135026965952036954) (lf 303139) (lf 303139)) (node (lf 48933166948361) (lf 117653516156972) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040714415) (lf 972882532268441612) (lf 16040714415) (lf 16040714415))) (node (node (lf 109960827576454) (lf 3473789) (lf 9002920926362240368678) (lf 109960827576454)) (node (lf 1433647) (lf 981870486713761816) (lf 1433647) (lf 1433647)) (node (lf 62127843434513) (lf 9298276004821570879540) (lf 62127843434513) (lf 62127843434513)) (node (lf 2039929) (lf 14497079384) (lf 2039929) (lf 2039929))) (node (node (lf 10805715085) (lf 100066497314860) (lf 9002902928456405270596) (lf 10805715085)) (node (lf 65424633258023) (lf 963883575726948376) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426767385) (lf 981897974504865856) (lf 66526426767385) (lf 66526426767385)) (node (lf 1056879) (lf 8707773004689676255240) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 136350381572160) (lf 10537361547) (lf 10537361547)) (node (lf 12483723420) (lf 9298059818845317169180) (lf 12483723420) (lf 12483723420)) (node (lf 15906676933) (lf 963883575726997582) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 7748542315054057996300) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 7231925407792333471780) (lf 2483101701)) (node (lf 125355399856260) (lf 702640709660016656) (lf 125355399856260) (lf 125355399856260)) (node (lf 50032947060747) (lf 1135024762163740716) (lf 50032947060747) (lf 50032947060747)) (node (lf 7718199347) (lf 860288694903832612) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 107212048007184) (lf 108863060230186) (lf 11476885643)) (node (lf 1466419) (lf 1116988373152940056) (lf 1466419) (lf 1466419)) (node (lf 102158438020456222074355730) (lf 100061195894838) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 141303956054201) (lf 8707493781512778776584) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161240211) (lf 136352529055788) (lf 8707836088069808390212) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1135039055815114776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569883) (lf 1117024657037197376) (lf 14698569883) (lf 14698569883)) (node (lf 2023663) (lf 666609716033650700) (lf 2023663) (lf 2023663))) (node (node (lf 1279039888305586188) (lf 1080973874818842696) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1441222253865320480) (lf 1116978477548601372) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7315742763) (lf 1117010363385823316) (lf 7315742763) (lf 7315742763)) (node (lf 3309863) (lf 129751768203276) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 8707745998485074772004) (lf 13221666949)) (node (lf 1035927981061849222) (lf 900799095949033488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 1080959575597416494) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727329169461) (lf 11409285162) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86321394720907) (lf 10939367448) (lf 11946033202) (lf 86321394720907)) (node (lf 8929061900174174208146) (lf 1116992771199516696) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135043605) (lf 981886979388473402) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315739) (lf 90169080578056) (lf 16846315739) (lf 16846315739))) (node (node (lf 98966516703378) (lf 900827140072210486) (lf 972888576092667978) (lf 98966516703378)) (node (lf 3825639449) (lf 783712102170083356) (lf 3825639449) (lf 3825639449)) (node (lf 1777825) (lf 1080973869248577608) (lf 1777825) (lf 1777825)) (node (lf 2105585) (lf 747674509326467084) (lf 2105585) (lf 2105585))) (node (node (lf 270363) (lf 136350381572172) (lf 270363) (lf 270363)) (node (lf 125907571875973) (lf 100059853537324) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129722662957) (lf 9298276037806919712880) (lf 62129722662957) (lf 62129722662957)) (node (lf 3424567) (lf 801722102901522452) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3309941) (lf 9002983975657512042532) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 8043744265628499492880) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 8043681235024925491252) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 1062957271447494724) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 107212853215260) (lf 7969903268128231079992) (lf 11745222795)) (node (lf 12148170901) (lf 109956263641112) (lf 12148170901) (lf 12148170901)) (node (lf 135804116066455) (lf 9298276008120105762874) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599029) (lf 7305739390291907379208) (lf 16980599029) (lf 16980599029))) (node (node (lf 31337759285257) (lf 1080971125435793466) (lf 14496235600) (lf 31337759285257)) (node (lf 11585104751532957909034) (lf 9150422815860589019164) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892515) (lf 1117005965339246668) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 7748461250260765179916) (lf 3457297) (lf 3457297))) (node (node (lf 1269903) (lf 119859854393428) (lf 1269903) (lf 1269903)) (node (lf 127008023109831) (lf 5637668908) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168874) (lf 972852292678778888) (lf 138554573168874) (lf 138554573168874)) (node (lf 3547567) (lf 891794095449096212) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3490127) (lf 134150351650836) (lf 1204359)) (node (lf 1351843) (lf 1135043458626453624) (lf 1351843) (lf 1351843)) (node (lf 12101460473106039078920) (lf 113255335444524) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13577380161132323242064) (lf 1062954524816015372) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1812045835) (lf 3383707) (lf 118758396592166) (lf 1812045835)) (node (lf 11745452175) (lf 98959536521240) (lf 11745452175) (lf 11745452175)) (node (lf 62127843385361) (lf 100061195796534) (lf 62127843385361) (lf 62127843385361)) (node (lf 13872528070710259515480) (lf 16375513183) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 3422724115) (lf 109964249595948) (lf 111063828348996) (lf 3422724115)) (node (lf 101717107957911) (lf 117653516222488) (lf 101717107957911) (lf 101717107957911)) (node (lf 136903762043081) (lf 117653516222528) (lf 136903762043081) (lf 136903762043081)) (node (lf 1007711) (lf 1062924286098538504) (lf 1007711) (lf 1007711))) (node (node (lf 14698111123) (lf 109962102145096) (lf 14698111123) (lf 14698111123)) (node (lf 16912908444) (lf 981870486714155036) (lf 16912908444) (lf 16912908444)) (node (lf 15369543845) (lf 1135020364117213262) (lf 15369543845) (lf 15369543845)) (node (lf 3408159) (lf 9002920912068589207564) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3539287) (lf 7305739405685070168100) (lf 4630618117)) (node (lf 3691372583) (lf 702640712344371216) (lf 3691372583) (lf 3691372583)) (node (lf 99740291233316286277107722) (lf 1135043453861691436) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16443662515) (lf 90166329475108) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 963859940119330832) (lf 11409162282) (lf 1155085)) (node (lf 92487031301390908245950482) (lf 98961147199512) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089988771729391762) (lf 8043708257722201391158) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1121531563521802424) (lf 7231790284410349322248) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 15944596496403) (lf 900815593925050414) (lf 9003074065242245660740) (lf 15944596496403)) (node (lf 3825655861) (lf 819740897712635932) (lf 3825655861) (lf 3825655861)) (node (lf 138003407855771) (lf 963880277192048712) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 6789140486433576091660) (lf 2105473) (lf 2105473))) (node (node (lf 10537361549) (lf 1135017070347386952) (lf 10537361549) (lf 10537361549)) (node (lf 680003) (lf 9150548916650155622428) (lf 680003) (lf 680003)) (node (lf 15906726091) (lf 1117024657037197396) (lf 15906726091) (lf 15906726091)) (node (lf 3457325) (lf 6789140490831622602772) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1006706695) (lf 3309933) (lf 9002902910864219226148) (lf 1006706695)) (node (lf 3825524745) (lf 981863889644388368) (lf 3825524745) (lf 3825524745)) (node (lf 59928820162573) (lf 9298140893534214635566) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905641320629) (lf 909832140437930040) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 79174300680324) (lf 13086916632) (lf 882806687403638840) (lf 79174300680324)) (node (lf 31339638579221) (lf 102260219002904) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587207) (lf 8043681238323460374586) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 7453232278088559411208) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237015) (lf 963870386754863158) (lf 7969939306820854759498) (lf 1237015)) (node (lf 8120705081) (lf 9150395794262824747036) (lf 8120705081) (lf 8120705081)) (node (lf 942181) (lf 9150548940839411433544) (lf 942181) (lf 942181)) (node (lf 3285391) (lf 765688907835981836) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 113260637093966) (lf 221207) (lf 221207)) (node (lf 1026930679425286276) (lf 963870381587218476) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 68726792429613) (lf 105014367084580) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391803) (lf 828743700665794580) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1677795335) (lf 3408249) (lf 93469628776486) (lf 1677795335)) (node (lf 837765199679471754) (lf 8855419019271705673744) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717199) (lf 98961684267060) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147447) (lf 111063492853834) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892968591) (lf 107212853313564) (lf 12348686392) (lf 13892968591)) (node (lf 16443187381) (lf 981894675969933336) (lf 16443187381) (lf 16443187381)) (node (lf 1108004270018969750) (lf 981894675969933376) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2072827) (lf 101164197019656) (lf 2072827) (lf 2072827))) (node (node (lf 84626873552489231146975240) (lf 109962102112320) (lf 16375513168) (lf 84626873552489231146975240)) (node (lf 12550824091) (lf 85767544635420) (lf 12550824091) (lf 12550824091)) (node (lf 1990851) (lf 131948912214092) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 9002839847275296391180) (lf 3277077) (lf 3277077))) (node (node (lf 1564815) (lf 981902377450422358) (lf 1564815) (lf 1564815)) (node (lf 8486430125394151096454) (lf 136347495432236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211023) (lf 860268902083624972) (lf 7584211023) (lf 7584211023)) (node (lf 3260741) (lf 7748542319452104507412) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 9932767252) (lf 90117)) (node (lf 4362346525) (lf 1135024764781297750) (lf 4362346525) (lf 4362346525)) (node (lf 48933166964805) (lf 963880277192015916) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194343) (lf 860288693293219852) (lf 16175194343) (lf 16175194343))) (node (node (lf 79791760533807327459983364) (lf 3539321) (lf 8707691956389057855526) (lf 79791760533807327459983364)) (node (lf 24741897609229) (lf 819740897712504856) (lf 24741897609229) (lf 24741897609229)) (node (lf 130855776862350) (lf 1080962874132299828) (lf 130855776862350) (lf 130855776862350)) (node (lf 16712130743) (lf 1564752) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035389081661512728584) (lf 963877533110681628) (lf 118759604551736) (lf 10035389081661512728584)) (node (lf 16443154597) (lf 5637767192) (lf 16443154597) (lf 16443154597)) (node (lf 48934106603545) (lf 5637767232) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105597) (lf 107761266884616) (lf 2105597) (lf 2105597))) (node (node (lf 84628054252200188107194376) (lf 113262784528448) (lf 134154512400466) (lf 84628054252200188107194376)) (node (lf 138001260109995) (lf 900805692481929244) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852630117) (lf 1117010363385823308) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 107761535320076) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3162451) (lf 7305676355290286866468) (lf 1597579)) (node (lf 3557138469) (lf 79169132363792) (lf 3557138469) (lf 3557138469)) (node (lf 118760746303684) (lf 119852807913516) (lf 118760746303684) (lf 118760746303684)) (node (lf 1657395039200706640) (lf 909808494965243924) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 80396297311661228071944203) (lf 107212047581200) (lf 7453313361573549899818) (lf 80396297311661228071944203)) (node (lf 16174669969) (lf 113254932512792) (lf 16174669969) (lf 16174669969)) (node (lf 12396716465226405969936) (lf 900819986133090358) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13872528070710125068344) (lf 6789032397843495747592) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10134659219) (lf 10939433004) (lf 1062957271447371844) (lf 10134659219)) (node (lf 100617327796375) (lf 981902372551442456) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696389844703002698) (lf 981902372551442496) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2105595) (lf 8707836055084459556872) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 109956800512067) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 7896134290838605381660) (lf 516143) (lf 516143)) (node (lf 16577781959) (lf 9150566958536455831630) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 1098955282677628940) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 101166076067876) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 810727102059282448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982089117834) (lf 900815587818078254) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16309182643) (lf 1062954526426628132) (lf 16309182643) (lf 16309182643))) (node (node (lf 42334217805837) (lf 10939105304) (lf 134151828045866) (lf 42334217805837)) (node (lf 133603213615283) (lf 100059853537304) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972369429) (lf 9298122883533751631926) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389615707) (lf 9002677715489687502856) (lf 8389615707) (lf 8389615707))) (node (node (lf 46732801187861) (lf 107214061338670) (lf 7969939304621831503942) (lf 46732801187861)) (node (lf 66524816023607) (lf 85767544471580) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980336797) (lf 927851480038883400) (lf 16980336797) (lf 16980336797)) (node (lf 8658034753) (lf 7969732107153134878732) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805813389) (lf 117658683621452) (lf 10805813389) (lf 10805813389)) (node (lf 1613893) (lf 95662612267052) (lf 1613893) (lf 1613893)) (node (lf 16846250155) (lf 9298140915524447191126) (lf 16846250155) (lf 16846250155)) (node (lf 3457327) (lf 7748380189865518874644) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3441009) (lf 11006509092) (lf 9597689991)) (node (lf 1400875) (lf 8043708236831480463376) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 927840484519837748) (lf 1695823) (lf 1695823)) (node (lf 139104664461493) (lf 1062950674377728056) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3154255887) (lf 136352529055768) (lf 7453376419664914595896) (lf 3154255887)) (node (lf 64325255864357) (lf 113254932676632) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415315) (lf 1080966172667183162) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025499227619436) (lf 7453250292487068925960) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14429642899) (lf 900822190994817082) (lf 9002983996548232970314) (lf 14429642899)) (node (lf 136351858475188) (lf 7896026204447548293148) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925349) (lf 9150666034429723279432) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 7453286323483111211020) (lf 3178765) (lf 3178765))) (node (node (lf 778255) (lf 1080977173353726030) (lf 778255) (lf 778255)) (node (lf 98530627489893313900199942) (lf 102258876825644) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110016824868412175078228012) (lf 115461539487826) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3350935) (lf 7453367392674450538516) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195211) (lf 115458653700116) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 1117012562409111587) (lf 10805813393) (lf 10805813393)) (node (lf 48933166964745) (lf 1135017065582231596) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943791) (lf 909804096918732812) (lf 16040943791) (lf 16040943791))) (node (node (lf 900799099506311300) (lf 3391869) (lf 108862791794726) (lf 900799099506311300)) (node (lf 1351104630041640972) (lf 927827290380009496) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535523155985) (lf 9150548929844295155764) (lf 44535523155985) (lf 44535523155985)) (node (lf 16577781943) (lf 14093639762) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956873) (lf 1135014318951071772) (lf 134152767569976) (lf 9731956873)) (node (lf 1499191) (lf 136347495530520) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 136347495530560) (lf 66526426865737) (lf 66526426865737)) (node (lf 2072813) (lf 909801896888844296) (lf 2072813) (lf 2072813))) (node (node (lf 3959644171) (lf 119857706909760) (lf 9003074076237361938520) (lf 3959644171)) (node (lf 16980074677) (lf 8043681221830785957916) (lf 16980074677) (lf 16980074677)) (node (lf 7852564517) (lf 1135026961187029068) (lf 7852564517) (lf 7852564517)) (node (lf 3375389) (lf 8707754992490189996044) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3342675) (lf 93469494558756) (lf 1089541)) (node (lf 125906229436549) (lf 963849490866044944) (lf 125906229436549) (lf 125906229436549)) (node (lf 118760746287240) (lf 981902372551442476) (lf 118760746287240) (lf 118760746287240)) (node (lf 1990771) (lf 1062930883168428052) (lf 1990771) (lf 1990771))) (node (node (lf 13624254603) (lf 900809545336029200) (lf 9002839863767970807850) (lf 13624254603)) (node (lf 16107552912) (lf 131948911886360) (lf 16107552912) (lf 16107552912)) (node (lf 102157552558725185994768402) (lf 8043681236124437119030) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 141303956283609) (lf 630578719991365640) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013723795) (lf 119859854393388) (lf 8707809066472044118084) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1080983764853276696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825607806998102042) (lf 1080983764853276736) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2056439) (lf 6789068428839538032652) (lf 2056439) (lf 2056439))) (node (node (lf 1279039888305635348) (lf 981894683016511560) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1441187619047669792) (lf 9298086840443081441308) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1925227) (lf 9298276019115222040654) (lf 1925227) (lf 1925227)) (node (lf 3309861) (lf 118756651761676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 882795692287361060) (lf 11074117765)) (node (lf 819750800901554310) (lf 79170474868752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162635) (lf 1116988373153087534) (lf 59928820162635) (lf 59928820162635)) (node (lf 68727597867093) (lf 891817740988891178) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 81000834017453136398098442) (lf 10939269144) (lf 8707691962986127622194) (lf 81000834017453136398098442)) (node (lf 6863008549520194945170) (lf 100061195714584) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327403610181) (lf 900822184887844922) (lf 64327403610181) (lf 64327403610181)) (node (lf 16980599019) (lf 7453223270889304653832) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339626117) (lf 1135014320159031342) (lf 129755660517446) (lf 99516339626117)) (node (lf 4362543157) (lf 1116978477548273692) (lf 4362543157) (lf 4362543157)) (node (lf 778327) (lf 9298086864632337252424) (lf 778327) (lf 778327)) (node (lf 2105597) (lf 7231871351402665394188) (lf 2105597) (lf 2105597))) (node (node (lf 10537312397) (lf 131948912148515) (lf 10537312397) (lf 10537312397)) (node (lf 97926681079912863791333380) (lf 98961684070444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129722712109) (lf 9150666044325327929434) (lf 62129722712109) (lf 62129722712109)) (node (lf 3326259) (lf 93468420816916) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208351879) (lf 3539313) (lf 115459727441956) (lf 11208351879)) (node (lf 32438747488267) (lf 981863889644453904) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535523106831) (lf 900818886621462580) (lf 44535523106831) (lf 44535523106831)) (node (lf 1117027414004498612) (lf 972885278027612228) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9731956871) (lf 878301993364799516) (lf 8707755016679445807160) (lf 9731956871)) (node (lf 101716973740197) (lf 131948912050200) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 9298122885732774887482) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711436586065756268) (lf 97865662087176) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 963870385950048390) (lf 927848738104918074) (lf 14093533264) (lf 963870385950048390)) (node (lf 1531963) (lf 7379535384781250838556) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 963883575726948428) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 7305739392490930634764) (lf 3326221) (lf 3326221))) (node (node (lf 1319055) (lf 1135020368882270286) (lf 1319055) (lf 1319055)) (node (lf 127007486189767) (lf 109955995140140) (lf 127007486189767) (lf 127007486189767)) (node (lf 1135039063399416036) (lf 860277697908342792) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473729) (lf 107762072190996) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 8707836061681529323540) (lf 1335429)) (node (lf 319523) (lf 1117024662070427760) (lf 319523) (lf 319523)) (node (lf 48933703852041) (lf 131948912148524) (lf 48933703852041) (lf 48933703852041)) (node (lf 8855513644349823500462) (lf 972854491702034444) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 109960827576452) (lf 3506557) (lf 11140726822) (lf 109960827576452)) (node (lf 11142328850567594852366) (lf 1080949679992307736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843418185) (lf 837769591886659638) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528440393817) (lf 14496292952) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10805715081) (lf 10939269164) (lf 909834882237677636) (lf 10805715081)) (node (lf 93696104730989123407855638) (lf 981897974504865816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691760790363645214744) (lf 1080977167783411776) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1056863) (lf 9002920909869565952008) (lf 1056863) (lf 1056863))) (node (node (lf 12550643867) (lf 136352529055808) (lf 12550643867) (lf 12550643867)) (node (lf 16912957620) (lf 927827290380402716) (lf 16912957620) (lf 16912957620)) (node (lf 15906676901) (lf 981897974504915022) (lf 15906676901) (lf 15906676901)) (node (lf 3490077) (lf 7969903243938975268876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3408215) (lf 801730898994544676) (lf 4630585349)) (node (lf 1026919682161262724) (lf 7379400270195359711248) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291233317385855918146) (lf 1080983764853276716) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577896691) (lf 882810541331480612) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 927831143100301328) (lf 8707755008982864412714) (lf 13624369291)) (node (lf 32439150206995) (lf 819754091852234776) (lf 32439150206995) (lf 32439150206995)) (node (lf 133605361377491) (lf 1080963973643862070) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153058410315284696) (lf 6051198663690790535176) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161436819) (lf 138549404860460) (lf 9002983993249698086980) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1135043453861691416) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16846119115) (lf 1135043453861691456) (lf 16846119115) (lf 16846119115)) (node (lf 2023615) (lf 7748299120674179547148) (lf 2023615) (lf 2023615))) (node (node (lf 86322065875085) (lf 1117002669690388552) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 1134992876326518812) (lf 565315) (lf 565315)) (node (lf 7181262891) (lf 1135024762163740756) (lf 7181262891) (lf 7181262891)) (node (lf 3424553) (lf 134149814779916) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 9002893903664964468772) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 8043681215233716191248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710733) (lf 1135002771931168814) (lf 59928551710733) (lf 59928551710733)) (node (lf 112434528969722038816768052) (lf 11946156082) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 86321394720901) (lf 13086851096) (lf 134152364916786) (lf 86321394720901)) (node (lf 8929061901273685835922) (lf 1135007169977434136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12544182333624451366932) (lf 1116994970222854202) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16846315707) (lf 8707601867903835865096) (lf 16846315707) (lf 16846315707))) (node (node (lf 98966046916740) (lf 107214598144054) (lf 13556645962) (lf 98966046916740)) (node (lf 8120639541) (lf 810733699129049116) (lf 8120639541) (lf 8120639541)) (node (lf 2105505) (lf 1117002666804412488) (lf 2105505) (lf 2105505)) (node (lf 3162371) (lf 91268860657676) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 136352529055820) (lf 270359) (lf 270359)) (node (lf 125357748953282) (lf 900819985864507436) (lf 125357748953282) (lf 125357748953282)) (node (lf 68727060930637) (lf 105012488036360) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473719) (lf 97866467393556) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13356032135) (lf 3342709) (lf 129753378816036) (lf 13356032135)) (node (lf 102816082649227) (lf 8855401004873196158992) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644900102929432590) (lf 8855337974269622157364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8121147507) (lf 945864779774967878) (lf 8121147507) (lf 8121147507))) (node (node (lf 13892706443) (lf 85767007526940) (lf 111063023042616) (lf 13892706443)) (node (lf 16443154611) (lf 927851479636181016) (lf 16443154611) (lf 16443154611)) (node (lf 1108004270019068102) (lf 109956263641152) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980599029) (lf 7453313342881852227592) (lf 16980599029) (lf 16980599029))) (node (node (lf 48929945329673) (lf 1116994973108994106) (lf 1062968266563715152) (lf 48929945329673)) (node (lf 11585104751532957909018) (lf 900805692213428252) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990891) (lf 1135020364117164108) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 7969822179145682452492) (lf 3490065) (lf 3490065))) (node (node (lf 1564827) (lf 131954482479188) (lf 1564827) (lf 1564827)) (node (lf 118211393151111) (lf 117653516058668) (lf 118211393151111) (lf 118211393151111)) (node (lf 138554371817700) (lf 12818907144) (lf 138554371817700) (lf 138554371817700)) (node (lf 3178821) (lf 7748524305053594992660) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3211601) (lf 9003074038853966594068) (lf 1335431)) (node (lf 1368227) (lf 702640708586242064) (lf 1368227) (lf 1368227)) (node (lf 119310502125765) (lf 963883575726948396) (lf 119310502125765) (lf 119310502125765)) (node (lf 1657395039200723052) (lf 1062926485121916940) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 2885787659) (lf 3408255) (lf 129753513033766) (lf 2885787659)) (node (lf 16040452267) (lf 100059182366744) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540220488) (lf 981884780365217846) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13872528070710259515448) (lf 5460866824533992112136) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570207763) (lf 10939367468) (lf 8707773037675025088580) (lf 5570207763)) (node (lf 135802102669491) (lf 119852807913496) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711885001) (lf 119852807913536) (lf 16711885001) (lf 16711885001)) (node (lf 974959) (lf 1098953083654373384) (lf 974959) (lf 974959))) (node (node (lf 12550627467) (lf 109964249628744) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 1080949679992700956) (lf 1564735) (lf 1564735)) (node (lf 1099008066820014244) (lf 8043744299713359953998) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440927) (lf 945832893065330700) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3178841) (lf 7453313358275015016484) (lf 2483200005)) (node (lf 3691307015) (lf 7895909104260166680592) (lf 3691307015) (lf 3691307015)) (node (lf 99740291233317385788735498) (lf 810743596075876398) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880275) (lf 945860936114782244) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740152582155) (lf 1080971122617221136) (lf 1062942977796210730) (lf 24740152582155)) (node (lf 92487031319405306755432466) (lf 927840484519739416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089990970752647314) (lf 9150512902146787754038) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153058410315055288) (lf 7453151213295266594824) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 29139004497941) (lf 900827139535339566) (lf 111063962566726) (lf 29139004497941)) (node (lf 31339772813337) (lf 85766202294300) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407790235) (lf 981894675969966152) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658067577) (lf 7231862344203410636812) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537361549) (lf 113260637044812) (lf 10537361549) (lf 10537361549)) (node (lf 1614019) (lf 9298122869240100470812) (lf 1614019) (lf 1614019)) (node (lf 15906726059) (lf 1135039055815114836) (lf 15906726059) (lf 15906726059)) (node (lf 3506477) (lf 7231862348601457147924) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2617319431) (lf 3342701) (lf 909817290051633188) (lf 2617319431)) (node (lf 3825508361) (lf 1116971880478769168) (lf 3825508361) (lf 3825508361)) (node (lf 59928551661581) (lf 819754092523339828) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664576181) (lf 101160438980664) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85771571798154) (lf 117658683621400) (lf 7748515317645549535288) (lf 85771571798154)) (node (lf 29140480991253) (lf 1116994970222805016) (lf 29140480991253) (lf 29140480991253)) (node (lf 103366625961301253300994070) (lf 8855337977568157040698) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298289549712696230074) (lf 747672310303211528) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3691192343) (lf 1080971125167358006) (lf 115462277578826) (lf 3691192343)) (node (lf 66524816023577) (lf 819740898383806492) (lf 66524816023577) (lf 66524816023577)) (node (lf 876647) (lf 9298122893429356281928) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 7969759128750899150860) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 113262784577614) (lf 221199) (lf 221199)) (node (lf 125357547602052) (lf 981884780365135916) (lf 125357547602052) (lf 125357547602052)) (node (lf 68726792233005) (lf 105014769737770) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440955) (lf 7748461254658811691028) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1677860873) (lf 3424633) (lf 9002776811174164250662) (lf 1677860873)) (node (lf 1053944579064422562) (lf 9150566924451595370512) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405532684431) (lf 1116991671688069172) (lf 131405532684431) (lf 131405532684431)) (node (lf 7986667575) (lf 945866978798223434) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187857) (lf 927831143905607708) (lf 1062950674377605176) (lf 1187857)) (node (lf 101716973625493) (lf 1080973869248479256) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108003719927611542) (lf 1080973869248479296) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249050869) (lf 8707691939896383438856) (lf 17249050869) (lf 17249050869))) (node (node (lf 84628054144109948558278664) (lf 109964249595968) (lf 1099008059235991632) (lf 84628054144109948558278664)) (node (lf 16845856947) (lf 963856087936139292) (lf 16845856947) (lf 16845856947)) (node (lf 1990819) (lf 136347495596108) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 7453367388276404027404) (lf 3293461) (lf 3293461))) (node (node (lf 855771900466610318) (lf 981902379597906006) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 8486466154191170060422) (lf 138546787123244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584210991) (lf 666609717040283660) (lf 7584210991) (lf 7584210991)) (node (lf 3293509) (lf 111060607123476) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 1062930883168305172) (lf 90119)) (node (lf 2214797329) (lf 1135024766928781398) (lf 2214797329) (lf 2214797329)) (node (lf 40136939708425) (lf 981894675969933356) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194319) (lf 882782499154460684) (lf 16175194319) (lf 16175194319))) (node (node (lf 110510650499207) (lf 3187075) (lf 7748515307749944885286) (lf 110510650499207)) (node (lf 59926403964965) (lf 85766202163224) (lf 59926403964965) (lf 59926403964965)) (node (lf 1071970524325265550) (lf 1116991671688134708) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577880279) (lf 778320) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389081661512712200) (lf 981891931620196380) (lf 8707836081472738623544) (lf 10035389081661512712200)) (node (lf 16443154581) (lf 117653516156952) (lf 16443154581) (lf 16443154581)) (node (lf 66526426882121) (lf 117653516156992) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980549869) (lf 8707745983091911983112) (lf 16980549869) (lf 16980549869))) (node (node (lf 1269787) (lf 13086916672) (lf 9003074072938827055186) (lf 1269787)) (node (lf 138001260044443) (lf 7600959364060951412764) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 1135024762163740748) (lf 7315693637) (lf 7315693637)) (node (lf 3473689) (lf 8707745985290935238668) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335443) (lf 3227987) (lf 7453250307880231714852) (lf 1335443)) (node (lf 3020201989) (lf 79169937670160) (lf 3020201989) (lf 3020201989)) (node (lf 972888033719779464) (lf 131948912214060) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175194349) (lf 945837291984273428) (lf 16175194349) (lf 16175194349))) (node (node (lf 9597722763) (lf 89619861700624) (lf 828755795293700138) (lf 9597722763)) (node (lf 1425552) (lf 5637505048) (lf 1425552) (lf 1425552)) (node (lf 1728595) (lf 7600959378354602573878) (lf 1728595) (lf 1728595)) (node (lf 136905775554777) (lf 7231754255613330292744) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10403094675) (lf 13086916652) (lf 1098986069003206724) (lf 10403094675)) (node (lf 135801968418983) (lf 1080981565829988376) (lf 135801968418983) (lf 135801968418983)) (node (lf 12765570287405265141786) (lf 1080981565829988416) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105591) (lf 129751499767816) (lf 2105591) (lf 2105591))) (node (node (lf 15944730714125) (lf 109964249694280) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564859) (lf 8043708243428550230044) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 9298140911126400680014) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 7969939272735994298380) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 8707691955289546227748) (lf 11074084997)) (node (lf 100617059360903) (lf 9150395787665754980368) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053955576127045770) (lf 95663149285422) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224480056519836713138) (lf 1098983323445657636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 80999653353768227677749252) (lf 13086588952) (lf 7305739413381651562546) (lf 80999653353768227677749252)) (node (lf 102816619585683) (lf 900819985864507416) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158341) (lf 8855419040162426601526) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615675) (lf 6272631650169745866760) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840614172431630340) (lf 963865988708352046) (lf 115462009143366) (lf 83418980840614172431630340)) (node (lf 3825655833) (lf 963856087935975452) (lf 3825655833) (lf 3825655833)) (node (lf 2072733) (lf 7896134315027861192776) (lf 2072733) (lf 2072733)) (node (lf 8657969217) (lf 90169349013516) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813389) (lf 117660831105100) (lf 10805813389) (lf 10805813389)) (node (lf 46734412161093) (lf 95663149137964) (lf 46734412161093) (lf 46734412161093)) (node (lf 15772246187) (lf 9150666042126304673878) (lf 15772246187) (lf 15772246187)) (node (lf 3162419) (lf 91269397528596) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10134560903) (lf 3457393) (lf 1062939679261327396) (lf 10134560903)) (node (lf 32438747504683) (lf 9150512881256066826256) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523139655) (lf 98961684168756) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135043461982863588) (lf 891820484734795844) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 138549404860440) (lf 891813886658396216) (lf 5301739535)) (node (lf 64324987297813) (lf 5637668888) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 1116994970223018042) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020102025499227619436) (lf 7969759126551875895304) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12282159239) (lf 900827140340645946) (lf 129755928952906) (lf 12282159239)) (node (lf 136351858475188) (lf 8855256896282189807644) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990885) (lf 9298239987019668127816) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 801717704855011340) (lf 3195149) (lf 3195149))) (node (node (lf 86441664369572614215221262) (lf 1117005968225271886) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98531217785703672605851654) (lf 900822184887795756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110016824881924623227781164) (lf 1564767) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3375425) (lf 882786896194338836) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3244363) (lf 8707809040083765051412) (lf 1106053)) (node (lf 1319069) (lf 1117012562409111619) (lf 1319069) (lf 1319069)) (node (lf 48933703852101) (lf 113254932774956) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911055) (lf 76972189941772) (lf 16040911055) (lf 16040911055))) (node (node (lf 900799099506311300) (lf 3416479) (lf 7748542329347709157414) (lf 900799099506311300)) (node (lf 1351139264859291660) (lf 85767544340504) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 62127843434569) (lf 9150566944242804670516) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577650871) (lf 1062964968028889170) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520417976457) (lf 95668450738220) (lf 9003074058645175894072) (lf 88520417976457)) (node (lf 31339772796967) (lf 138546787221528) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972287513) (lf 138546787221568) (lf 48933972287513) (lf 48933972287513)) (node (lf 1056891) (lf 7748542312855034740744) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 119859854393408) (lf 134156257230956) (lf 6107389979)) (node (lf 16980074653) (lf 8855337961075482624028) (lf 16980074653) (lf 16980074653)) (node (lf 6778560549) (lf 1117024657037197388) (lf 6778560549) (lf 6778560549)) (node (lf 3391773) (lf 9002902897670079692812) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3391829) (lf 9002776810074652622884) (lf 872488965)) (node (lf 98967120789636) (lf 981863889643962384) (lf 98967120789636) (lf 98967120789636)) (node (lf 1663051) (lf 1080981565829988396) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 860280998322323492) (lf 7852679251) (lf 7852679251))) (node (node (lf 11476787339) (lf 900827137522073616) (lf 107763548586026) (lf 11476787339)) (node (lf 16107552912) (lf 136347495268376) (lf 16107552912) (lf 16107552912)) (node (lf 102158438002440724053245970) (lf 8855337975369133785142) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303956283577) (lf 7969624018563054534664) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14161207443) (lf 131952334995500) (lf 9002956971651933814852) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 1117012562409111576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569931) (lf 1117012562409111616) (lf 14698569931) (lf 14698569931)) (node (lf 2056431) (lf 7231790286609372577804) (lf 2056431) (lf 2056431))) (node (node (lf 1279039888305635340) (lf 1080973869248479267) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1441222253865320504) (lf 963856087936303132) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7449976939) (lf 981902372551442516) (lf 7449976939) (lf 7449976939)) (node (lf 3326245) (lf 8707836057283482812428) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 7969876235535350530084) (lf 13221601413)) (node (lf 1035927981531652258) (lf 1116971880478670864) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 44535388921869) (lf 1135002771931004974) (lf 44535388921869) (lf 44535388921869)) (node (lf 68727597867061) (lf 105014769614890) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 81000834017453136196747268) (lf 13086752792) (lf 107764085456946) (lf 81000834017453136196747268)) (node (lf 8929061901273753084066) (lf 981884780365135896) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48933972254741) (lf 102259682181178) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599003) (lf 738665111048454152) (lf 16980599003) (lf 16980599003))) (node (node (lf 810733704834072708) (lf 900827139937992756) (lf 134153707094086) (lf 810733704834072708)) (node (lf 35737953542169) (lf 1134992876326191132) (lf 35737953542169) (lf 35737953542169)) (node (lf 778319) (lf 963880277192114248) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 7305658327697637818380) (lf 17249018097) (lf 17249018097))) (node (node (lf 1286293) (lf 131952334995532) (lf 1286293) (lf 1286293)) (node (lf 97926681115941660810297348) (lf 1080962874132037676) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 68726792478797) (lf 9298239996915272777818) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424565) (lf 6789203541226405904404) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3178869) (lf 118758262374436) (lf 13355835527)) (node (lf 90068884532267570048622626) (lf 1080943082922999824) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 61028197556295) (lf 7600959377255090946100) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135041812513980596) (lf 13154902084) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11745239183) (lf 837759151358033948) (lf 9002902921859335503928) (lf 11745239183)) (node (lf 101716973740181) (lf 136347495432216) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 9150566947541339553850) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711438235534524524) (lf 9002812823478508863496) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 31337759301653) (lf 107214866645050) (lf 1062964968028782672) (lf 31337759301653)) (node (lf 32439015923739) (lf 837755297698627612) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 981897974504865868) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 7453313345080875483148) (lf 3375377) (lf 3375377))) (node (node (lf 1564833) (lf 117658683621460) (lf 1564833) (lf 1564833)) (node (lf 127008023060679) (lf 5100797996) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135039063399416036) (lf 882780300131205128) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506497) (lf 8707745989688981749780) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 9002983966861419020308) (lf 1597573)) (node (lf 352291) (lf 1135039058432458864) (lf 352291) (lf 352291)) (node (lf 12101460469257547055112) (lf 136347495530540) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1974385) (lf 12818939916) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 3539325) (lf 115459861659686) (lf 1138699)) (node (lf 11142328850567594819598) (lf 1116978477548142616) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388905489) (lf 900819985864589366) (lf 44535388905489) (lf 44535388905489)) (node (lf 70926621122649) (lf 1062968266563772504) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 720655664502898824) (lf 13086752812) (lf 7748542345840383574084) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 1117005965339246616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384969) (lf 1117005965339246656) (lf 14564384969) (lf 14564384969)) (node (lf 1007735) (lf 945830694042075144) (lf 1007735) (lf 1007735))) (node (node (lf 14698127515) (lf 138549404860480) (lf 14698127515) (lf 14698127515)) (node (lf 16912957596) (lf 85767544733724) (lf 16912957596) (lf 16912957596)) (node (lf 16443547845) (lf 1080977167783460942) (lf 16443547845) (lf 16443547845)) (node (lf 3522845) (lf 111060070252556) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 97867541135396) (lf 1409392645)) (node (lf 1026919682161262724) (lf 702640711807500304) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99739700883462732043010058) (lf 1117024657037197356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846332147) (lf 891817740586237988) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 89619862028304) (lf 7748542331546732412970) (lf 13624500363)) (node (lf 92484965266054652776169490) (lf 98960341893144) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089990970954113218) (lf 1116992771199696950) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153058410315284664) (lf 6567707497755597504520) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7748434236364146507923) (lf 95668450885678) (lf 129755526299716) (lf 7748434236364146507923)) (node (lf 1515577) (lf 783712100156801052) (lf 1515577) (lf 1515577)) (node (lf 14698504347) (lf 927851479636213832) (lf 14698504347) (lf 14698504347)) (node (lf 1958079) (lf 81373255860236) (lf 1958079) (lf 1958079))) (node (node (lf 10537361557) (lf 1117002671837872200) (lf 10537361557) (lf 10537361557)) (node (lf 581699) (lf 8043744272225569259548) (lf 581699) (lf 581699)) (node (lf 16040960235) (lf 1080983764853276756) (lf 16040960235) (lf 16040960235)) (node (lf 3162411) (lf 9003074034455920082956) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7231862348606289805445) (lf 3195245) (lf 108862657576996) (lf 7231862348606289805445)) (node (lf 3825524773) (lf 8855337954478412857360) (lf 3825524773) (lf 3825524773)) (node (lf 59928820162629) (lf 9298122879135705120814) (lf 59928820162629) (lf 59928820162629)) (node (lf 112434676543674628493180980) (lf 1062947375842844722) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 702640716170477700) (lf 113260637044760) (lf 7305793459875714990136) (lf 702640716170477700)) (node (lf 1482805) (lf 102258876825624) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486623764) (lf 1135009369000771642) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16846250203) (lf 9002749773083725561864) (lf 16846250203) (lf 16846250203))) (node (node (lf 810733704834072708) (lf 927848737836482614) (lf 1062960569982255178) (lf 810733704834072708)) (node (lf 66524279119897) (lf 7379508363183486566428) (lf 66524279119897) (lf 66524279119897)) (node (lf 17181638816) (lf 1135017065582329928) (lf 17181638816) (lf 17181638816)) (node (lf 3187075) (lf 7231889365801174908940) (lf 3187075) (lf 3187075))) (node (node (lf 270351) (lf 138549404860492) (lf 270351) (lf 270351)) (node (lf 109964384813188) (lf 100060658843692) (lf 109964384813188) (lf 109964384813188)) (node (lf 68727060930605) (lf 105012756471820) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506487) (lf 7231952420594004721684) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 134151425392676) (lf 7305658333200028598407)) (node (lf 129205167055019) (lf 9150548910053085855760) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532717255) (lf 9150485879449511854132) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147495) (lf 13289119814) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745222791) (lf 89620667269148) (lf 8707773031077955321912) (lf 11745222791)) (node (lf 12416622757) (lf 109956800512024) (lf 12416622757) (lf 12416622757)) (node (lf 972895731106496662) (lf 927851479636181056) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980599021) (lf 828737103596027912) (lf 16980599021) (lf 16980599021))) (node (node (lf 48932092846101) (lf 1116999922454822970) (lf 1098997064119550032) (lf 48932092846101)) (node (lf 11585104751532957843482) (lf 85767007764508) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925315) (lf 117653516222540) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 101164465455116) (lf 3522833) (lf 3522833))) (node (node (lf 1237135) (lf 136352529055828) (lf 1237135) (lf 1237135)) (node (lf 8486466157489772093634) (lf 119852807749676) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 138554573168868) (lf 9127583752) (lf 138554573168868) (lf 138554573168868)) (node (lf 3195205) (lf 108861583835156) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3244369) (lf 91270471270436) (lf 1597575)) (node (lf 1400995) (lf 79167790186512) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 1080977167783411756) (lf 110514274869385) (lf 110514274869385)) (node (lf 1657386792662171728) (lf 1098983321835044876) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5033271307) (lf 3506559) (lf 134151559610406) (lf 5033271307)) (node (lf 11745419407) (lf 4295327768) (lf 11745419407) (lf 11745419407)) (node (lf 12396576851988690042896) (lf 1080963973643763766) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 113643749955258445950812216) (lf 6051162634893771505672) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3422740499) (lf 13086851116) (lf 9002920942854914785348) (lf 3422740499)) (node (lf 101717107859607) (lf 131948912214040) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006221000) (lf 131948912214080) (lf 136354006221000) (lf 136354006221000)) (node (lf 974943) (lf 115457848393736) (lf 974943) (lf 974943))) (node (node (lf 14698111115) (lf 927851485340483656) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 1116978477548535836) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 8855401038958056620110) (lf 6912794663) (lf 6912794663)) (node (lf 3473695) (lf 972854491232206860) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630683653) (lf 3359067) (lf 828752496758816804) (lf 4630683653)) (node (lf 6912663591) (lf 900799095143497744) (lf 6912663591) (lf 6912663591)) (node (lf 129207314800843) (lf 819750795330633774) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 972882533879054372) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 1116982327450206224) (lf 115460130095146) (lf 24740957921293)) (node (lf 102816619602099) (lf 98961684070424) (lf 102816619602099) (lf 102816619602099)) (node (lf 8929206034056095482002) (lf 963870381587464246) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410180837560) (lf 666607517010395144) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 46731190542357) (lf 95668450983982) (lf 9002920943954426413126) (lf 46731190542357)) (node (lf 66524279136309) (lf 900805692213264412) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020317460381850) (lf 1080973869248512072) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658067569) (lf 7305649320498383061004) (lf 8658067569) (lf 8658067569))) (node (node (lf 1286299) (lf 113262784528460) (lf 1286299) (lf 1286299)) (node (lf 1630403) (lf 9150566931048665137180) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 1135043453861691476) (lf 16040943819) (lf 16040943819)) (node (lf 3522861) (lf 738671708118220820) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 111061680865316) (lf 4764803079)) (node (lf 162730271342600) (lf 1134986279256686608) (lf 162730271342600) (lf 162730271342600)) (node (lf 12249124497688531386380) (lf 819754093865517108) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 139104933028069) (lf 105015709139000) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 85771370446980) (lf 117660831105048) (lf 107764488110136) (lf 85771370446980)) (node (lf 64324987412517) (lf 1135009369000722456) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151126) (lf 1116994970222952506) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 91268592222216) (lf 2072701) (lf 2072701))) (node (node (lf 5838675991) (lf 1135014320695902262) (lf 9002956974950468698186) (lf 5838675991)) (node (lf 8120639513) (lf 7379517370382741323804) (lf 8120639513) (lf 8120639513)) (node (lf 942183) (lf 8855419050058031251528) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 93467883945996) (lf 3326211) (lf 3326211))) (node (node (lf 778267) (lf 963883580894396494) (lf 778267) (lf 778267)) (node (lf 1630279) (lf 1080963973643681836) (lf 1630279) (lf 1630279)) (node (lf 110016824881924623630630988) (lf 105015306608690) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3473723) (lf 101165002326036) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 7305739406784581795878) (lf 40133852274697)) (node (lf 1053937981793255562) (lf 9298140877041540218896) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130855776895174) (lf 1135006070465986612) (lf 130855776895174) (lf 130855776895174)) (node (lf 16712130803) (lf 13557555274) (lf 16712130803) (lf 16712130803))) (node (node (lf 44531361882121) (lf 927848736091652124) (lf 1098979471933440056) (lf 44531361882121)) (node (lf 134702591025317) (lf 1117002666804314136) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 1117002666804314176) (lf 1777753) (lf 1777753)) (node (lf 17249050869) (lf 9002839845076273135624) (lf 17249050869) (lf 17249050869))) (node (node (lf 84628054252200188107210772) (lf 10939367488) (lf 8707836095766389784658) (lf 84628054252200188107210772)) (node (lf 12550758555) (lf 1080949679992602652) (lf 12550758555) (lf 12550758555)) (node (lf 1597603) (lf 138546787287116) (lf 1597603) (lf 1597603)) (node (lf 3326229) (lf 882782498147827724) (lf 3326229) (lf 3326229))) (node (node (lf 1318945) (lf 1080981571400237142) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 109956263641132) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449927727) (lf 860277698176778252) (lf 7449927727) (lf 7449927727)) (node (lf 3342661) (lf 9002920916466635718676) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155655) (lf 3424585) (lf 1098959680724140052) (lf 155655)) (node (lf 4362346521) (lf 1080983768276009050) (lf 4362346521) (lf 4362346521)) (node (lf 48933703852103) (lf 1080973869248479276) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194287) (lf 891789698409218060) (lf 16175194287) (lf 16175194287))) (node (node (lf 110510650499205) (lf 3219847) (lf 107763280150566) (lf 110510650499205)) (node (lf 59926403964941) (lf 900805692213133336) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523156041) (lf 1135006070466052148) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880247) (lf 134148203872319) (lf 16577880247) (lf 16577880247))) (node (node (lf 79724190736521) (lf 1080971123422527516) (lf 9002983986652628320312) (lf 79724190736521)) (node (lf 134702322458773) (lf 119852807847960) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106505241) (lf 119852807848000) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980549869) (lf 9002893888271801679880) (lf 16980549869) (lf 16980549869))) (node (node (lf 3959660571) (lf 117658683621440) (lf 129756868477016) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 900805693018800156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693605) (lf 1080983764853276748) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 9002893890470824935436) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3277139) (lf 765702101975515172) (lf 1597587)) (node (lf 6778363941) (lf 927820693310210064) (lf 6778363941) (lf 6778363941)) (node (lf 110514207752328) (lf 136347495596076) (lf 110514207752328) (lf 110514207752328)) (node (lf 17248952557) (lf 972858889748545556) (lf 17248952557) (lf 17248952557))) (node (node (lf 10403029131) (lf 89619861864464) (lf 101166478721066) (lf 10403029131)) (node (lf 1966254) (lf 117653515894808) (lf 1966254) (lf 1966254)) (node (lf 50033618231379) (lf 900819986669961270) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554745) (lf 7305541231908302716936) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013707411) (lf 117658683621420) (lf 7969939303522319876164) (lf 12013707411)) (node (lf 135801968418967) (lf 1117010363385823256) (lf 135801968418967) (lf 135801968418967)) (node (lf 12765696389844703002650) (lf 1117010363385823296) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105583) (lf 134149546344456) (lf 2105583) (lf 2105583))) (node (node (lf 10477894764999764770828) (lf 963880284506996808) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564855) (lf 8855364982673246896156) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 9150666037728258162766) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 115458116829196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 9002839860469435924516) (lf 13221568645)) (node (lf 127005875364007) (lf 819734301314039824) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 963865983540789294) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007157) (lf 12819152934) (lf 2007157) (lf 2007157))) (node (node (lf 81000833945388945089052676) (lf 95668450738200) (lf 828760193340211250) (lf 81000833945388945089052676)) (node (lf 133603213631667) (lf 100060658843672) (lf 133603213631667) (lf 133603213631667)) (node (lf 46734814781461) (lf 9150566945342316298294) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255135803) (lf 6567779555349635563528) (lf 8255135803) (lf 8255135803))) (node (node (lf 83418980840616371454885892) (lf 1116988376039227438) (lf 9002956972751445442630) (lf 83418980840616371454885892)) (node (lf 8120639543) (lf 981870486713892892) (lf 8120639543) (lf 8120639543)) (node (lf 16913219740) (lf 8043708267617806041160) (lf 16913219740) (lf 16913219740)) (node (lf 17249050873) (lf 8707601870102859120652) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319069) (lf 119857706909772) (lf 1319069) (lf 1319069)) (node (lf 97926681115943860034904130) (lf 98960341893164) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9224444023324234301610) (lf 9298239994716249522262) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277107) (lf 9002758786880050085908) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208302727) (lf 3482023) (lf 1098968476817162276) (lf 11208302727)) (node (lf 32438613270539) (lf 9298086833846011674640) (lf 32438613270539) (lf 32438613270539)) (node (lf 61028331806795) (lf 1080962874132135988) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298276040563618513076) (lf 909834883244310596) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5301985295) (lf 138551552344088) (lf 7969885253729721565240) (lf 5301985295)) (node (lf 11363716797751741415444) (lf 117653516058648) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 135804250415303) (lf 1135009369000935482) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711438235534573684) (lf 93467615510536) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 14429642887) (lf 102265520750650) (lf 134153975529546) (lf 14429642887)) (node (lf 16644513974) (lf 9150404801462079504412) (lf 16644513974) (lf 16644513974)) (node (lf 1876163) (lf 9298276015816687157320) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 97865930522636) (lf 3244301) (lf 3244301))) (node (node (lf 1319067) (lf 1117005970372755534) (lf 1319067) (lf 1319067)) (node (lf 98531217821732469624815622) (lf 963872580610506796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104396091627) (lf 129755190755423) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408193) (lf 7748515297854340235284) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 9002956945263654748180) (lf 1138821)) (node (lf 1319057) (lf 1117012567442522202) (lf 1319057) (lf 1319057)) (node (lf 44535120437257) (lf 5637767212) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 945832893937762316) (lf 16040911023) (lf 16040911023))) (node (node (lf 109960357789828) (lf 3441021) (lf 111061815083046) (lf 109960357789828)) (node (lf 1351139264859242508) (lf 963856087935844376) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 44535523123217) (lf 9150666023434607001652) (lf 44535523123217) (lf 44535523123217)) (node (lf 9150697582724241866934) (lf 1098993765584617535) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731940489) (lf 98966985670700) (lf 108864805060676) (lf 9731940489)) (node (lf 65424767508531) (lf 113255335444504) (lf 65424767508531) (lf 65424767508531)) (node (lf 66526426865689) (lf 113255335444544) (lf 66526426865689) (lf 66526426865689)) (node (lf 1056887) (lf 111059801817096) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 131954482479168) (lf 10537361555) (lf 10537361555)) (node (lf 16980025501) (lf 9150485866255372320796) (lf 16980025501) (lf 16980025501)) (node (lf 16443613413) (lf 1135043453861691468) (lf 16443613413) (lf 16443613413)) (node (lf 3440925) (lf 909804095912099852) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3424597) (lf 6789203550022498926628) (lf 1409359877)) (node (lf 125356406513826) (lf 1116971880478343184) (lf 125356406513826) (lf 125356406513826)) (node (lf 50033081294923) (lf 1117010363385823276) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679219) (lf 860285396368900132) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 89619861962768) (lf 8707746001783609655338) (lf 13624270987)) (node (lf 1966224) (lf 138546786959384) (lf 1966224) (lf 1966224)) (node (lf 102158438020455122562727954) (lf 9150485880549023481910) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905641107641) (lf 76974940848136) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013756563) (lf 136350381572140) (lf 118760409858116) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1117024657037197336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16846119123) (lf 1135026961187029056) (lf 16846119123) (lf 16846119123)) (node (lf 2056383) (lf 7453151215494289850380) (lf 2056383) (lf 2056383))) (node (node (lf 1279038238836817932) (lf 1080973869248479299) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11806492703664705568800) (lf 1080949679992766492) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742795) (lf 1080981565829988436) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 9002983962463372509196) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3228003) (lf 107763145932836) (lf 11074183301)) (node (lf 1035923583015338118) (lf 900799095412162576) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551710789) (lf 900815588086579246) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528305913909) (lf 12819185706) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 81000834017453136398098436) (lf 109964249595928) (lf 9002893911361545863218) (lf 81000834017453136398098436)) (node (lf 8929043885775664726162) (lf 1080963973643681816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327403610133) (lf 102260219052090) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980598971) (lf 7969732104954111623176) (lf 16980598971) (lf 16980598971))) (node (node (lf 85771907383428) (lf 107214598045750) (lf 945866977925791818) (lf 85771907383428)) (node (lf 66524816023605) (lf 7379481341585722294300) (lf 66524816023605) (lf 66524816023605)) (node (lf 2105561) (lf 981894675970031688) (lf 2105561) (lf 2105561)) (node (lf 2105593) (lf 7453232280287582666764) (lf 2105593) (lf 2105593))) (node (node (lf 1286285) (lf 131954482479180) (lf 1286285) (lf 1286285)) (node (lf 97926681115943859833552900) (lf 1116991671687872556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68726792478765) (lf 9298276025712291807322) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359031) (lf 7231925398996240449556) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 8707836070477622345764) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 1116971880478834704) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43435743043599) (lf 900818887158333492) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982748852) (lf 13154115652) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 13892722831) (lf 89620667170844) (lf 909828285167910968) (lf 13892722831)) (node (lf 12148170917) (lf 138546787123224) (lf 12148170917) (lf 12148170917)) (node (lf 118211661586583) (lf 9298140900131284402234) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245805) (lf 7231952413996934955016) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 31338296188949) (lf 963872585778118714) (lf 1098993765584617552) (lf 31338296188949)) (node (lf 67623924949035) (lf 7896044218846057807900) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 1080977167783411788) (lf 1892547) (lf 1892547)) (node (lf 3440913) (lf 828739302619283468) (lf 3440913) (lf 3440913))) (node (node (lf 1269911) (lf 117660831105108) (lf 1269911) (lf 1269911)) (node (lf 118210990497927) (lf 113254932676652) (lf 118210990497927) (lf 118210990497927)) (node (lf 131957302051044) (lf 891787499385962504) (lf 131957302051044) (lf 131957302051044)) (node (lf 3522881) (lf 9002893894868871446548) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 129752305074196) (lf 1138823)) (node (lf 417827) (lf 1135039060579942512) (lf 417827) (lf 417827)) (node (lf 12101460473106039095304) (lf 138546787221548) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 62129856946257) (lf 9396019212) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1006739467) (lf 3359103) (lf 9002956955159259398182) (lf 1006739467)) (node (lf 11745452199) (lf 1134992876326060056) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418129) (lf 100060658925622) (lf 62127843418129) (lf 62127843418129)) (node (lf 66528305946681) (lf 15838576735) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1204243) (lf 109962102112300) (lf 7969903274725300846660) (lf 1204243)) (node (lf 101717107957927) (lf 1135020364117164056) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885015) (lf 1135020364117164096) (lf 16711885015) (lf 16711885015)) (node (lf 1007727) (lf 9127460872) (lf 1007727) (lf 1007727))) (node (node (lf 12550627475) (lf 138551552344128) (lf 12550627475) (lf 12550627475)) (node (lf 138550948823196) (lf 963856087936237596) (lf 138550948823196) (lf 138550948823196)) (node (lf 16443547813) (lf 1117005965339295822) (lf 16443547813) (lf 16443547813)) (node (lf 3359007) (lf 8707773006888699510796) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3490135) (lf 7231952429390097743908) (lf 2483134469)) (node (lf 1368103) (lf 7600761199080276983824) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 1135039055815114796) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16443662547) (lf 105014366961700) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 107212048072720) (lf 111062083518506) (lf 7453250302387237781643)) (node (lf 92487031319406406334308386) (lf 900818886352863256) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 981902380672499858) (lf 1135007169977614390) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9445854497302812229816) (lf 6789068426640514777096) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1220629) (lf 107214061174830) (lf 134153572876356) (lf 1220629)) (node (lf 35737953558581) (lf 810733698323677212) (lf 35737953558581) (lf 35737953558581)) (node (lf 120410684874907) (lf 109956800544840) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058960071049406) (lf 9002677717688710758412) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 10537361557) (lf 1135017068199903304) (lf 10537361557) (lf 10537361557)) (node (lf 614467) (lf 8855401011470265925660) (lf 614467) (lf 614467)) (node (lf 16846266603) (lf 1117012562409111636) (lf 16846266603) (lf 16846266603)) (node (lf 3391789) (lf 6272631656766815633428) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1105927) (lf 3244397) (lf 8707755005684329529380) (lf 1105927)) (node (lf 2617548809) (lf 79170474967056) (lf 2617548809) (lf 2617548809)) (node (lf 44535388872717) (lf 9150566940944269787182) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104933028083) (lf 891817741928415288) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702640716170477700) (lf 113262784528408) (lf 7453367412465659838520) (lf 702640716170477700)) (node (lf 31339638579237) (lf 102259682131992) (lf 31339638579237) (lf 31339638579237)) (node (lf 1761367) (lf 900822185156345914) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 6789149491433807593480) (lf 16846250171) (lf 16846250171))) (node (node (lf 98966516703364) (lf 107214598209590) (lf 1098989367538090058) (lf 98966516703364)) (node (lf 4362543129) (lf 7896017197248293535772) (lf 4362543129) (lf 4362543129)) (node (lf 876645) (lf 8043744296414825070664) (lf 876645) (lf 876645)) (node (lf 3260675) (lf 7305676342096147333132) (lf 3260675) (lf 3260675))) (node (node (lf 778273) (lf 138551552344140) (lf 778273) (lf 778273)) (node (lf 1026930679425286276) (lf 100061195714604) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129722466349) (lf 105013293342740) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359035) (lf 7305739396888977145876) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3375481) (lf 9003074047650059616292) (lf 1122313)) (node (lf 129204361715851) (lf 9298122862643030704144) (lf 129204361715851) (lf 129204361715851)) (node (lf 113813078204559) (lf 9298059832039456702516) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147479) (lf 13288333382) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706439) (lf 85767007789084) (lf 972878680488017976) (lf 13892706439)) (node (lf 12416622741) (lf 963880277192015896) (lf 12416622741) (lf 12416622741)) (node (lf 1108004270019068054) (lf 109956800512064) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980599021) (lf 7969822176946659196936) (lf 16980599021) (lf 16980599021))) (node (node (lf 48932092846089) (lf 1135014320964337722) (lf 15838576720) (lf 48932092846089)) (node (lf 12550824107) (lf 927827290380304412) (lf 12550824107) (lf 12550824107)) (node (lf 1925283) (lf 119852807913548) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 8707691942095406694412) (lf 3178773) (lf 3178773))) (node (node (lf 1564823) (lf 138551552344148) (lf 1564823) (lf 1564823)) (node (lf 7896134315035445444742) (lf 131948912050220) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 1062924286098661384) (lf 1957999) (lf 1957999)) (node (lf 3227973) (lf 909808493958610964) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3293521) (lf 6789167521225479897124) (lf 1204363)) (node (lf 1466531) (lf 810727101253746704) (lf 1466531) (lf 1466531)) (node (lf 119310502125705) (lf 1135020364117164076) (lf 119310502125705) (lf 119310502125705)) (node (lf 13577380161132323242064) (lf 860277698713649172) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 2885804043) (lf 3539327) (lf 801734197529428010) (lf 2885804043)) (node (lf 16040452263) (lf 109955994976280) (lf 16040452263) (lf 16040452263)) (node (lf 101553901283135817486237712) (lf 1116992771199598646) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13872496543863466033208) (lf 6124949611188743929864) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3422773267) (lf 113260637044780) (lf 972885277557784644) (lf 3422773267)) (node (lf 135802102669479) (lf 136347495596056) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 136347495596096) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 9002956938666584981512) (lf 909407) (lf 909407))) (node (node (lf 14698373275) (lf 927851487487967304) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 1134992876326453276) (lf 516155) (lf 516155)) (node (lf 16040911047) (lf 9150548944137946316878) (lf 16040911047) (lf 16040911047)) (node (lf 3490079) (lf 9395896332) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630814725) (lf 3391835) (lf 7748461263454904713252) (lf 4630814725)) (node (lf 30239724199943) (lf 79170474704912) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416439435) (lf 837765192497971246) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846315731) (lf 12819136548) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143965709) (lf 1116999919636250640) (lf 8707836073776157229098) (lf 42333143965709)) (node (lf 100617462112403) (lf 1080962874132037656) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972369477) (lf 1080963973643927606) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056315) (lf 7748299118475156291592) (lf 2056315) (lf 2056315))) (node (node (lf 46730922074117) (lf 107214061273134) (lf 13288210502) (lf 46730922074117)) (node (lf 4362543159) (lf 85767007600668) (lf 4362543159) (lf 4362543159)) (node (lf 2072795) (lf 1117002666804346952) (lf 2072795) (lf 2072795)) (node (lf 8658067521) (lf 7453223273088327909388) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805813397) (lf 10939433036) (lf 10805813397) (lf 10805813397)) (node (lf 1663171) (lf 95661806960684) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 8855419057754612645974) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 90169885884436) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 945846087204864036) (lf 2617368583)) (node (lf 162731479318536) (lf 927820693713305616) (lf 162731479318536) (lf 162731479318536)) (node (lf 12249124496039062568972) (lf 900818886352961588) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 139104933028021) (lf 101161445752888) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85771571798148) (lf 119857706909720) (lf 8707746009480191049784) (lf 85771571798148)) (node (lf 64324987412501) (lf 109955995140120) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215052822) (lf 1135009369000869946) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732084845) (lf 6789167505832317108232) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5838921751) (lf 102265520652346) (lf 118760812511306) (lf 5838921751)) (node (lf 136901614297269) (lf 819740899189112860) (lf 136901614297269) (lf 136901614297269)) (node (lf 106994141370981130044981282) (lf 9150566955237920948296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211529) (lf 6789203536828359393292) (lf 3211529) (lf 3211529))) (node (node (lf 188431) (lf 963883583041880142) (lf 188431) (lf 188431)) (node (lf 47834058006599) (lf 1116992771199516716) (lf 47834058006599) (lf 47834058006599)) (node (lf 110016382146554406048989228) (lf 105015709261880) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3506491) (lf 8707691946493453205524) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4899086345) (lf 3473785) (lf 7969822193439333613606) (lf 4899086345)) (node (lf 1053944578863022218) (lf 85764859985944) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 113813011087502) (lf 9150512901047276126260) (lf 113813011087502) (lf 113813011087502)) (node (lf 16712130791) (lf 13556768842) (lf 16712130791) (lf 16712130791))) (node (node (lf 10035172900632860393480) (lf 107212853379100) (lf 115461069619256) (lf 10035172900632860393480)) (node (lf 134702591025301) (lf 1135017065582231576) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603593) (lf 1135017065582231616) (lf 48934106603593) (lf 48934106603593)) (node (lf 17249050861) (lf 882780299124572168) (lf 17249050861) (lf 17249050861))) (node (node (lf 84628054252196339615170568) (lf 13086851136) (lf 9002984000946279481426) (lf 84628054252196339615170568)) (node (lf 16845856939) (lf 1116978477548437532) (lf 16845856939) (lf 16845856939)) (node (lf 8929278100447367282850) (lf 981902372551442508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 7748515293456293724172) (lf 3375385) (lf 3375385))) (node (node (lf 2214830105) (lf 1117010366271782998) (lf 2214830105) (lf 2214830105)) (node (lf 1646665) (lf 927851479636181036) (lf 1646665) (lf 1646665)) (node (lf 7449731119) (lf 860280996711710732) (lf 7449731119) (lf 7449731119)) (node (lf 3162439) (lf 945837291111841812) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p35000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xff21fcc3bd07f10fd61de83f487ef0ef41fb4445877e1112223c3bf088d12ee1e084baa32b0efc8ca5127877a449a93dc59323f5496e10e925a8afb15f493d4233843208ca8f7c21f23dd472e1d391caa54f01448d052a5911a222c37352a38572489c0a3478390fa1e0a127c5a7049d1e663cc81e4a54300f41e647b390fa1eca41bc84b106d1f4643e87d0a53f194c1e6929d8ff621c294dc119193d3f1e2688c849f833f047e35299853202b413e52978ef621c294ac5a50d694a4e2c883daa523179c2f4857ea24f01cc2d383fca10b03d40788028879b0ecc1e65009802a159c1184fe98ade00749034fe7a50618a27e1cfc30982133c2658fe69f873f0c26484c51fd13f0e80484d1224d2b167e1835715893f0e56f8345192912e61e084b89f833f047e184d121093f0626484c51f814a3e10c804524d61584118528d8406061c0d5512989a21324894528b833a4a2607481faa50f061c2a59285094e20f441f8899111a1e2c41981ab03a613723cac7f10f294a160c686c7094e149a1ecc04707b14a0e30186010afd21ee43e887aa5030d741a38359158549fe1ae8359119948f60218088a267166491e50979fde44cc261912c993f0ecc01e814524860f3225cc64309712b4664f8ad0a1131a241f684f89f8f3f1c84b84c7211112e609984b8a3e71d248f992690afd49f64c9835711c514960c484a70a4949ee2b7801d04a149e602683daa4ef01140338088993f0d5c1a28c9e95a32b4419f8aeca4eb04a425d5273802a00740445271a4d249aa937c043029e49b600c8088a4d7019c12852698b4a168439b42b9842e0ae2933c3c1025212e28f9c74923e549961e084b8958b2b1419f8adea4c7164c11852618086023a92fc33102ca023a7c6cf8d1f3211947d15111a22244742329124a4bb038c14a525b8b8a02d413f5257a49e495a92cc60f0c1615fa1e4c3b30791495e10a809b04e149563a88554a4a7293c5c180bd17f949468978405229148ce6478c8d24663242927c7b50ec5493639587230d75492e39e86e6a49300e49244235843208d2924c585079d1fee42487fa846716640298232a48f046c01d82e5099246fc8ddd1bb02891dee424877a845b012c1164235809608d2922c7090675490e3fe877d8fc61df2920c72d0e4648fe2c98628a47b014c118523b8ad615b436d52398ac6159436d466f8b4e19ba91bc14303550926397872d04920a8291ac0ef090148ce39e86c30ba61ba430f923191162234430522f8e7e0eba916c5870b62085404d91d504de48ae3da87a2a45318bc2678119028a0ae4913c7c50eed489606f87470e6d488e0b984cf0289488615080af01f2111290fc0a104dd1f1644287c4a43b03bc08a521ba436162c2c39138a43741442c1905286270e84189475f80660f2c041875f0fe9486601983caa42f0ef403680f907f9093e10d8073053e093a90ac3170cdd484e88f845b1f3948460558442a41f06540c88442a41b17d4014818f03f5482e3f287bf91321efa904c1ed03f204523c6c88d0f1946ae8d5881481bf1b2c364857e81b7036c00780dea40f086c127520581561112337c21b0cdd3c2e785912323fe444a785cf0b08a2113c7d04f0ba2aa116c7c74eff9dfe3c642278f0aa407076c0805201831214a28ffc453089e3df28d6c0f9235947f60558446a3f7012c11851f98092049401451f78d8e06341b951f5874a1b5c8f9c6010e6d47c61d286d90e6d47be3218133059d47b616f84d10232051a8f5c357068a325a1f3c59d00c20f9a8f4c0b10ae215bc2b58281032e00a23d2c7a50ebf221c3af51e7821e02228f2c1a323c7147c8f0c6dd0a8d477e23290f68d7b1b3c39b46b98d7a1c9435c51dd839e03728edc83111321dfa8ecc02d08b203f406451d78eaa1fca8eac211006e0a2411451d386fa07ea42bc87510ad070e0e191d1821a03528e7c1c3037207ea8e6c5690ac609f23acc75910de19528e5c68d02d20cba404c809110a1fca8e4c017001e02328e3c1cb029d47162c4803d09a20f3a8e1c5790aca0f6a8e0c4c90236051a8dfc58b05ca08a28dec68d02d213da8ddc7a90ef321743bc51b9901222143b143d7809a0f5a8dbc15d0cee46d60c091b38d42055e3c3884b110105461d0815b0cf20c5435087cf113221da049c15700220542048c093001a02422f2c3bf236517862f285570bc146ce2e280b5088946c6054829704f90496092812303f546be278868ea35b184424043d587760f52402c849100946ae44c885ea353221440447ff87760f6a3aac7550ffd20464338810a3430eec8d050258b6216bc81247b5910a1ed28d3c219234d209e3ac8826a34f0c0411647c78eb21f1a8d2c21905f608b28d1c3bb07b146862ca83daa33f0864116519d824e0552118c219046146668cc8f448f5f22143d7519b843208d28ccc5991f051dc643387708beb058c0b380288be317d42b185f0a32f05940b0802888bb176c060845c8cdf01cc12846698fae226444443b1873a0ec219ec0bd01fd0cee33785650cd10cde19b833b06aa0cf4561433b866e327c19d8aec866f0d3c19b834d15a146560c88195088d464e8c990f508b6435a8c9c45308a2437a8c8c9c9094e27128c7c06b00de07ea794c04902a93a6e8c78e9b005a00c47944e9ba31e3acc01b8e9aa31f00bc01a803b1d39) (ReplayFast.packedGroup 6 0xfea919c1f10229323e3618528820b31ec0828739191e1d2c6488c690ba648cc5228209092e0ec43f387eb10ba21949645233991e041463d874b18d232442e992330c3a21ac3f792cd040e2b02919cc8f020a1ce43938c7b0e9648cc64885d30912124c63f8c7501de1204241842d07d2322c968c541191a321436184a70dd2148c967c7e3112548ce6348c910ba62d6496587e70fd6217443286e90f131c5c30d4711827a06aa311c3e909061cc427c446182f61e244234105820a11849678c8f18ea31ec2498c6925961fac432861d0bae2f3a30ec6230e221872230cc7b020a31d464784931922174c39e862310d2204c430885d08c22d6437487170a8248ca230cc8f1922174c2498bcf018611841e28c84a597080c966410598f6323c9658105259f15145ac41059f8e291410080bf092e04143b887eb18d24b363a283b0820b041403d8ac09f8f3f1c56052cb87322b0493f8c68a5931ba438b861ea58f181c31452818ee61fb275bceb70a8a4a02962c3b1051e1ee43f552c390ca1882960c18703594afe05580dca57b1fbc43552b98ea61fca940cac116b24a0463a8eb701024ae41ab8c68a577030c2eb828ea57307fc29f8c85191a04f4286818903064ade0d587818f1a1e02940cb59158207fc75b8fc7148a31a493887ed0f2607fc6428c7b027a02fc0d8527186ae0eaa7e3c1ff041e155427e85150a7e32146458c8d027a05740c484a703561e3c3c58835107a137438a85269dfb1e1c3f64eb7a5022b040408399192231a41b4873f06ae081c44387ed0fce1f8c42e9271046608bc8cf8597008a013c77e8eef1f8e3ada95ac4a70a4d4ace2fc8620a56320543b652af8bfe0a52956c7710f214aae41387f8a5531b0c293529f88a2412a942c85d10a14a06560839918d231d493fcc910e7e081c1ab83af0fda1f8c3f48783041a49f427e8515190a322c0ae818100ee01ec52281cf0a8248746468c7b18fe1b0c253842f0a4549f61068554a4e332440e78541039a3ce46468fb90676321463d86c3208e1ba426484530a451e763fd879ca4bf01ec05e8104a4bb02b405a8480a493018c03281faa48f1d6c3ce47bd8dd21ef444a47758202187c3ba886aa45f1814241522d83b606b2914c0170111488e2c4929ea4431814314521f87d213e290cc6c310cd48060728102a3ff01148cf51f38266190c16851ed843647ca8dfc3a724bd46de10d9270a363085c914475f87661d7a84bc3bf24412b4628491b6913f3f0c84b45258a92149244ec02f244505461a48150867b080419e489b8a924a1244cc45b2491225e93f927c87b70efc1ed488d87464972445d28115a1221e1ce922e910b0844923487d851248b243ac3b3243121be2d9921e90cf1524900484b807646fa424c44b23fd070e02081c2908b00f48f647f1843a46c215ac21705690a4e1d1829284db08541364271842a09c2137c21504dd10ee1db843a87c30ed41f0431587420c52121c21304850a561d18294886f0edc21b4371873e0dc2114c21104510aee10b82ba856f085c15b43af873a0eba1d6c39d07590eae1ce83aa87970ecc1e543c787660f1a1e7c3b3079d12b61dc84ac87c70ed41f143e5876a0f92254c3b9095112c61dc84b089570ee425545298a9214a2238c54d08e1148e2a485228f2f1fc43cb47ef8fe21fba3f0c7f10fc11ef63f887bc8f131fc43c447758fe21dd20f2c84b03c91e4e42587929027212c4094819909620623f1c84b10891dce42587728f0f212c3c3400b8fc6002a3d6c7e30f591dae3f1876a8f971f8c3e5475b90921d6a40fc849103d1da642487689053212441440a390ce028a432c86710c91f0e43387c28f73219c3dc482f90fa20ba3e6c87d0f9920d643e8834900f21f4403485d911a222a41fc88d107d20b6446882c8fb322343ec47b7911a1eda426c89910991d7644c875c907b226441e4831913220c240ac89910291f5e44c87d68f9f22643e7485390ba21ba40ec8751039203643a880c8ecf21d43b3481b910e206a3d0c8850f411d4e4428752904722144114721913e1c82428c89b0e41213e44e8720909b225c390455f909e157a3d0c84d0abd1e7e429855e8f3b21442af41e58f3e07923cdc79d03c91e5e3d081e48ec31e6c0f2475d8f2e0792051c7610145002e3ae800a8eb71d6c00547578eae002a3a9c75300154a6602887fe86e70e7c1b94375873e0dd2295c5490a55149e2a4852689bb152c26e44db8a96136a26fc54b09bd11ce2a68472886b0edc21a4439876e10e2219c3b7086512be1dc84aea527087494c527987764a4a1ecc3bb07b149ae10d926aa4eb0eec93c5215878249d2124c5a7242908b610c822c81eb03d4124520f877e483a908c3bf242147f61df91fca38b0ecc8e251d58b0e47528fbc39f23ed48161df920487cf0ed41f351c3809a470a1ebc3bb07ad469602791a485430ea4150422f843208ba13cc21d04f109f610e827c84f7087413d43d387760f4a221c3bf088511061df8440865b0e9c1964331874e0cc2199c3a7066512d61e084b4870f0e941c3425184360942126c21b0499094e10d825284ff087413f42cb843e0b2a167c21f059d12f61e084bc896f0f0425b424b8436092a1fdc3bd07f50cae1d3832a865f0e9c19742d3843e0b4a166c21f05990b4610f82d08503087414043fd877a)) (q (ReplayFast.packedGroup 6 0x28e7178e47061a37f408c803d05b2503c0518145193e1de43fc83cf1c6e0e9c24a8a4881470b6401e81191c8e0c346fe8dd902de05d40b681711c7a37ac020818b273a38dc20f8e3500c2028a0c5cdd900ae01a471a8e370147391c2ce83b304260e6c20083cd0fe61d543d787c50ea60f9412182b503161194235826b01461e6aa07ce47021e09646f5539d82e2022c6f54e159c2a4e7471f540d8caa1b749e3c3a5278d4f4e1d281cf07214e76177939c9c2b38549e9540b8022502600f80d6a80f1c2c2f94e159c2a37ce7238257021e37caa02c2551c8d500e2b285730be520e63cb883926e938266ff93e71c11500600691a2a7ff18dc93253fd8c6e15fa9fdc34906b62f429ecc56b0be54f5e00682309ceb39b42c68e3e9c8f4f64723939327ae39d47368df3080a07e41d383a90496093400b856b054e48bc2228e83084e39f423284491a694fe60e68394a7ef15ac2f553f58b1e19942b985eaa7e715842b585eea7e3055c0be53ef8b1e1c1433253ed90a6194a94dc4d125354fae04d80c8a7d314b422353e7874a0ea49f2c5c5016a0a029ecce47074e0ea49ec856104994f8e1d3888aa7c316cc21b53df801a1ffa9ecd3d91c8d200e4138802a7bb153407381e4a7b720a43d553d9874e0ea43ff800d04954f5e1d383a90b4e01cc12953d58b7247f29e9c3a905494f46034808e8bbf1e8c3d587a723521da442b8437019212442ef53cfa60206aa9e6c52d23f94f2e03483faa7931c2c9e3c1cf07294f160e783a50e120e529e1c59524e94f06099864305a54efe2dc85eaa77b1d9c06453bb8a5a151a9dccd31069232729dbc59704614ed61d283a927494ece39487330d694ec65fc834117bd4ebe1d283a925d94eb60a292970ca54eae0e48390846b166411a53a9813603323b3c7670f4d0d961d386af06c94e9e1d28392a74b02a413c53a38c62048425653a18b2a4e7e21083d8a73b0e941d382cd05961594008919aa73718bc32953998e0e0e4a9cbc3a706c14e56022859723354e4e1d383a900ce092a9c8c5fb0c3d4dd62849374a71f0e7c362884c8f9f1f3c3f24eb78e8a082475b52f38fde1c82320c64125e54e3636286e8a71702fc10081aca71316541eb5387841e49529c2c1ef0a794e0e3a786b6a70303a40758028a6ff0cf49bed281075d4dee0c386c506e54de61078554a6ef19ec0af8314a6eb057433b84dca6e716341e65371a32e00a415f832ea3f302a410e91f8a6df0d240ad867906291a5e884869723194db62ea86eca6d705a427d53698cee1a729b3c18117b3056c0ae8bd8a6cb04c409681faa6c7175c2e98c38a6c32abc2e98aaaa6bf175c598535d840e1cfc1a683aea5cf1cfc36192e6a6b70e940c981faa6b301f497e531784fa182498b53578c2203e4241535584ca31a29a9c1bf02494d460b581faa69f1f643f3534d81524d2e2dd827ca6931b1c5605347831248da97cc84d25f1106610087730f2610629a2c04101a91d863b0878302f14d0e2c78666a68301f40c0533f8b8609fa99ec6c30dd1323664681b0a6634cc40d5533b82c20caa99cc16909f14cde0cc81faa5634ac408153358d8a1b0c676533398f606b2998c7930fbd4cbe3618867259e1ba2996cc7b0dcd4cae02480d4a6530dd429487e30fbd4c9e06493258ed61ff263fc15d18fd4c8e30283e909054c860928152a63f010c9248028a63b4924044531b808e0f5298cc7830fd20eba98bc5c509014c562d183faa62707e424053118086054a987c597045d4c36802917b09a21324891916d009a470c1ea851509694c2e09e81a8a6131f8c2945307840a01ec081530587624c0e0d693018f261fb297fd2dd0799038e2e980e28323034c906418f831e064401452fd82b6060297dc1fb06460a828d5d1ab08e14be642f861e90b7178c3b5885aa5c31cfc97052f78d0a1cda97ac42f0bfe11c2979c63d0e6d0a4e2ff82928eeb1d4c3d1822881c7038c2fd8774a5e31cc415052ef830e1b141ba52ed8b7609ea975c3c522254ba639f92e787624b9637492e390ba1f9a970c20901823ada96fc04d07a94b763d687fca5b31b1c2178528a55b0ebc916cefd0301480e8cb83309f8f039c2394f5b8db214f27acc67b02be137a75bc3b125020402164c6d3032e0b241c34c918ba61cf40c486c3085e1ba49678528991b1e3c3c1817c990b20f43c54c7f8f1a1e6263dc795112931d61448f5898d306343638374979f3d6c14490be96b34ab40804ac1831a14a2522c067240d106690181ac820b04143a88eb718fe2b046348419148a2d6463a807f25b12d660828751158231a42a2922d18f5106663487510a8a2d64101820f1f8e155463a853f09fa321463d8c8d078a2f3c0c480c3035a1e3c3c688070fce0eac12d8418958331a41cc8c9118f6150464686c30e7e2f3c2ed86e9112a1fbc56092db86ae0eb296ccac106d202441ab8ef4a5af16441e952d182ba0602645c73f076131fe645854518f631a464581050ea248b463a848718fe181493fc70b0c5148b65ac82031f8e291405f8ac124e201ec3f687730f2648b2645cc7b192204143a88c690e7e0e641068555037a49fc63a8495090e291463f8605246a03bc2168483179e0e4c2ed83a525a207ec2748c8aa4ff49fc560522da45a03fa3c0c78102f54b562c9822ea5a701fc08152c98b4e) (q (ReplayFast.packedGroup 6 0x177e04e85af0bbd38ce41487c887a3011c02883d11d8137ce3a688858d6610e63988628886f1c2c70f43d1910a0f447198053008e37cc015807907a638bc765809d099218b408d800d0e16387c76285b30872151c0e38ecd089a38dc407882b086e12b4231846509ae3b2420d83fd24aa4fda71bc4c91afa1df48e0864d1af617c471ac51b24a910e602980471d960274264862d0236147c21c4e3380a6011c6f980791c5e3b2c04e84c90c5a046c0d1870b1c3e151c762851f0b6610e62578825101a10e42268ecc9c5f16e4a034e1f8b7617ca6f9c21100f2011c0158df310960a0c3858e1e9c5b16ec2f74e1f8be616ec7734e1d841e48ca6f9c58b05ca1324316811b1be53866344857e9bfb16e42224885808e00ac1e888851bf938563a886289bfb014c0238ed0910b1324316811b05ca162c6fe8f24900b171422343d1808e3c9a03cc04d008e014c0288011001a0f0c2ca859107a201e440284c91109380622c80fd019d22162b28561231a41d47d98f27110a3802708c09d08a60322700c00d1c013826007827c9c03095c84e920705220a5c43e90c2900b15942b0901720323efc7608f35100a095c7e2920705220a5c43e8fca9bff065429e4dd9813a16bc6ec4dfda3aa37ce3d187ab0f52208c3bd8853095e47048f286549bd70c5c1284dd988a610da64fc317059d102e2e98d5080f315942b1856100560044007800d193e102c03c918d20ea3ecc793888523aa4f6c6ec488580220b6c170888521a6442c18b82572139376608d802b001e00348ea87ab0ef605140b8910b1bb2135c25684ab0c62147c869844705d2459c2298c789bb30fec8a68dd922f101e608d8581005618b403c918720da3eac790821105120b946ff884b095e1eac3d4851f0ef6214c8e086550863068c8f040798236158c2c085610056003c006807920e63c947d8821105ca10c4415877d0f5a05148e0884b018637f2218c62d023600ac007800d095a12bc26b851f07f6111c8a5916500ba02746f540798c5a046c2b185810ac237cc8cc8eaf05ca01e46f58dff095a12bc26b851f07f6111c7c48f95086234dc2048f9e9bff0b94108882b10461df43d6886d028a212c32a85db1bfb020469b4079823601747c483fb09ae12b4415877d00f205126f5c2e5042218b408d83b90ea6002c436882b1bd537ce6f98ed10aa2418c22c80fd1bb2295c82a921d07f137e63be81449be718b408d821105120b9442587a30f52208c4298deb895a194c26b86910a39327e80b90191f7e3b0479a8805193e135c1fd8ff52006376622c84091a6d201616e82e3100a3f4c7ee831704ae3f1264fc2890c5a47543d187ab10461da4256800923b2400a402c2d505ba0b3c7e9440b89fa129420583fb09ae46f46ec8c9f1e4a20148c64dd99f663abc402c1731009327e08d8dd902e63c9c64f8ed09bb3046c4029075110a32c68dd91d4910b0b5416d82cf21a5201608d862d095a20ac3be814505aa0b7c17282cf2069102e2058f8920aa452c8a68f09051205cc442440b82361364402840b1e4a3c9c7688eaf193f18b41088289095a4f6c425480589b213f425289a11a6e353457a81731e4a3c9c7688eaf08a60a2440287ab1095201626c84f309ea1cc40fa8805088a2bd47fd81731e1d2016414880508c612141f183e1088e001c2ae851f0961324e22d83ca98bb1a349b54c4187ea0ff4034842a987700fc1144bd7803e03723cdc3a5279108f61d282f92731017e736805f1c8e1e6c6fc823d04aa380a11ec23d099a13447088c3d1c390c4617c833a847b385470082db1c8e0e9c1d4823d1c3a0be461d423d9c2a38041888dff1c1204642c6803f0766391c1d283a7075218bc13c827b275e02542d58e19047a113c658423d842608ec11e924686230b6c6208c5d17ae380c17c83111c392f5e723830d17ad317672383a7075230ee62e82391875310626684d11c223874a028e03187b0be4357924486db080c98243118232163401f83b31c8e084c1d283a90c5e0c444258bd7047608f411c8c4104ce09a492343118c5e04643d187ab0f521f143bd87fb10a60ae415d8845028a0f3432a8653061a0c441b681ff0a221cec0d686a110f61e3a5ebc3a5074e0ea46498c3d04ca2f5a64cc1210c6212ba524d3dd109d21ce38287af8b1e19b23cfc5b90be51e6e1d48df305491de63f7888287371f2c3cf43658d3a220c15ac7ef075d028e3a183ae80bf385471980a31c6238bc9cb8dfd056a0e9416a82f705f2387c7228119007a18bc1b288710ef6051c0d1805f07290d962c4940c80bf39143178589007a046416a83b31bfa3764723839b0dba19549da886d10e221cc71687c50ef60ae415d8147028a056c1b681ff00be1d743c581ac80bf084c04f805f00150ad69e982f705f2387c2688e4482eb0bdc1b240a39bfa028c9e382b51c764f4c1c78779060a05d23bcc33506121566024846b8252053a15ac4c50e1239120c5c5630ae619920bace1f09a24f14722416da8061992051ce2f1c8e0c346fe80a30ab216142c48e431c8a05b416c81751c3d05b61d2870707260e5418281a31c3e046401e92a2814738bc723830d1bfa0e9c0518e1f02ea05b462e8c9906b60c1471781751c8e0c340248e450c5e194c0e4886d029e1f1408b82b882eb0e9416a93aa82db391c18683a71595) (ReplayFast.packedGroup 6 0x1a7e351870f0d3d54960ca84baaa471b14a90c64b0dcd547e11c8fc0a9df13e4a7784f2aa3b02b413e551ba4ca14f263ecd671aaa193c63b4c059b1e193c63e4be597fa2f945ff92d91809546629e81ef09f5545e3738c7b98f606aaa8ac15d2559544e3288104a037194480d55058e76541435155119af6121c6cb5285a50a4cf2a87c7d90f31537606194dcaa1b2a8c2438aa0aa17542c1ad834f1531542e54e8355178d45368a69136aa132fbc5f6848717d52b460ff8ad0a9ff030c09e94feaa0f04f40c15505a9ce1bb2a81d3f10d3954061bb827aa9ff176c0c18c7b0dd953f605f8b3ca9ef145492a54e3857a472aa3dc1690665514e52294a3084d057e0af84dca50f04f494350358e4e1cc4a7b4bcb979651ec59b4bcb827604f45e54ed5a8a6538c81a907483a7074c76a503585be0b9481a54fb8802413aa7cd4f91ac614346dc54f98a22143c6a84cc986b60d0466454f78a361acaa7ad1db030153ce28a9338a9e3030c7cf54ef82c612eaa75c51102ba53aa189c15b062553b677e9446a9d70f7ca74c67709bd539e42e8878a9cb056c0be54e3a8a63efaa70c1df08e549469288f20a9bf221c971933ca9bb04ec0c154db8cf20d2435054d98e7e4ab2a6bc12f03f5534607794d0a9ab100489a54d38cf2056c8da415782ae0602a68c0a701565124a4f847ea327464c7bb8f69089e3db2a67c18102ae1a72a66c1690661532e28b86baa993103c79254c78032022aa62c1e909f1530e0f4855482a314440a8549d825e5272a60c203110d3bb69b284ba9c6f0624999933c83a7088471b8ec305b63bb20d7c3770611060e0d781d1036105fe0c181d302fd52fe0ec81aaa97b0b9426892c8a9772bc4679835b1a7d52e61bb8394a96f073c1cc54b58e864ab2a59caeb06aa34c2a58c35d15d552be1c480dca95b01bc12854918a0a142c58c52ad840e4ab2a3bc0a7292147ce8f983329e8f51dc82884571e8d52ae17a91fea95335e42ea8d7ca5e71b0c97954a78baa175c6a054a5833e0e1aa51c073240d523e037948ea36719e48d993589dab38dc76a47cf8e86081c3e754a1840e3b1aa4fc07109d20feaa4ec37905a1526e13e9499801e525e00b808ea92b1abc2cd549380ce0194199549183720352a04c0492811523e18e8250a91b114c238548b8a124b42a44c0a7290f06e406e47cfa6de1f3c1d7548586862a6aa41c37d04fd520633d947f87be137aa3ec1cf01b550260e49409029932360ff8c8ca8f705045a140cf8cf21a82065c0cf0006032a3cec79d238951e643d8862a8ef115422c8f3aa8eb04ac167547380d20fe2a38c62f02320aeaa37c119286921de42688770d39514600b827ca44f126491348938e7e224a658c0371961177e22585dea6ff08249bf525f8402497a7e5c5051f9538060168e00a6db1cf49b65359840a4d628dbd393236d46c616f91b0a12f0ea484b544da8a25132964c58d259150b62c7942c8d7b0e9435e4e3d842238f29eec3a327b94bd607392f4a5b3063496c5271840a49c2a34c58d28d1518e1439462a8db080c645489987662262437c21510dd212e108884aa8d703bc9175469807e0f2aa33c3930732064c1c35465809a4afaa31c09b0b6209baa30c069083e498299cc68d26710c4e33c8312a8bf1cc43968645250545168a284091e39517603883f6a8b7167c1fc545980da07eaa2bc20b01d607eaa27d44f289a3c0aa27d451289d5156831840920a9513ea279120a8a3103ca28514da29a10048bc5453a8a6434c1728fd2a8a70b7416d9018a8a3101489f544f8812443aa26cf1708023c22a25ce4704aa3982a24c0ef03f5511e103817c91bb086c1de85a701bd236e46d88dd0afd286e1018209040e286aa22d445288e319409d8ae4a88f050c09e8ab4a88b2a145a9814116f1489e2fc9226a88718242bf54418baa1cf430f543f81ca12442fc8472a87b18e4332543b816614d422352c9807e4b22a1cc0a904fd4c263a386b291271b0c99e92e711260744984543784064b02a1ac62f0571327e31c8c9ea867165c181822ea86320c443b542f85f20da2915c211109648ac437539586064e52a16c7070bd94cae0e4932aa857011411846538992194aa14c317059e00646f5542785ea08caa12c03b0289508e054827ca843072404951e780ce01048f3541f8b220f5aa0ec04b2825506e2608db0a8330c041165417859e0e1aa0ad31902f9504e17a919ea823012c9db540f803e003c0a7540d8ffa1dac9f5540782420aeaa02c46507c94f6e0e693d985ee024a8d3c631061a0ae2027c04f234d4f4e2dd827ea793010c9e3c067011d4f162dd85ec9877163461d43e580c216741f253ab809a49e23abc8270ead4e762b1827e8eb31d643fc53998ac24f629cbc59125314dae00884b6a5930f3c96e8c3a9bf337e43fe52c38c720b42951c12702a54a5e0a292970ca90a4e0738292a48f1d142fc82090922491691383aea4671d141d65227a5861faa8f2d2e30dcd4786211808ea3b3164c8ddc2f5045d46660229262a18716e42204ff580d20fda7e5c6771dd31d0c764c35b1d8f0ebc3f4887b0d413ad603992c89d671d3435d46bd8e921af2722c1190c5e0b7c0a292270575390e9b2926490531dec41481450a1212b271ec289109538ee1418ee89c6f38dc16e82df1d6538de75a82e51d8d)))) (q (q (ReplayFast.packedGroup 6 0x18441c795372bae1c2414f853f25be1cc4b0385172bb6582435a561199e60d5c578560985d20bd4ab0859b24b1581e27e87310a3a5834a66888b2c12581cb07848921f1583e69b8d3f170633cc5788743105958361b382e928f5582e30491fd2b51582667a8b851a8632946a4941515e5581e67d8b8d1aa22bec6b19415195958168568f169ddb1c9c088853f25be4de41c78109289e167c77695feac07197c9845601853e0a9aaffc735293e516ca4381faabfb328c69b951f189d57ee7f5840f1d8157e6815825720f142b6831825721253a8677390ad21713a7675082851d393d261428f489d630a0c8604e3b9d6238ec769557d8b7e55f25e7c285179d57de2c2912ea317462c8989139098244aa8c5d18b097e132c8c2518ba31613148be55b7843e56da42dc03910b5290e90a8a432be557d601e84d12445190e3218a42abe71c24184485b8b620a1c04d885b019157c68498465211d486e2c2921aabdf40741429078abdb2dc45b555eb9a6e2bc42878d3eabd3198c2cd55e7ab2e0c22ad0c39f26f55246a4895a0abcb2ffc2448bfcabc7578c249848d1725578e5cd8487174d52163a1818706d94b363a285d7259a187a9d8d3b1290a2ab2af0d0fb2a1f3ddc22690f496a30e745c98b6d17322a245cb8b510a9a0634103815d2a1d2d465a88b3e99674424144904296cf32cc5844b5196da2e649aa8b5095072a0c5b347dd8fba1f0c14955df840e0d6cad655bd8e8656f41d755dd9a1634546988d1f1a5a566c6938489094e45b2aedc7352bb34d9425b4a8386b62a0aaebc01300420372ad1c26505255686ad095a31aa6140c6ac5415827a5052acdcd0b1a62175c5fc4eed8716566a66cc7351dd92dc61038203150d2dae1d587ed0fca1e4c5b887d70e862dac1b6943703123362acdc7350c1218348fe94d108fe0374a4f80112b35558639687312ac157561a1835b158d574e3a2861e991b056c64655d1824e053a856c40f2159573e0ff930aa8f351e430d55cd90ca186aae5c7450c35572639387312b8f197c35a55c58e8a186c966d2bd2599570e0f481f502292dae5c58b6b169e4d5459e55c1877a0eec2124c7b8d8a061c374cc7b0dd12d9e5b383411529565ead782d2977b081c1018a9496e31f8c3c9959717522dc45ce92d91779565eacb81acab3f114487742818e6a16fc140959f015a07eaadfc73f25b24b3c9c655bd8ef21a7a9acc51126b14da62178f8e82af05740ab9368ab77174c9c655b98f861f4a0d8c13b036156dead78028948704cc25d4a1f943e290c52683551445290e1a6834f145d287e0828a4306b6287aa62d4c50aa956d6020808aab67004c01080d6a80f18bca0355b18a3a4e1aa8cc72d0e625462541ca8506862a0a659cd091966056ca5a55af8e6a535e09594d6ab5b1d141d7559f8162567aad5c59f07f956a6077847e89ab193c26a55a78e863b1a9dccacf06862baa664ccc9277152863a194a0ab4b45c479084092291568e28785091a99568657a8af70a022bf2a48d4910a0e14442868db0a923524458f84ff164d567e2df8280a967007c1684c67a966319aacec59f07e9566e0d09448995305740ad8ca8ab33279c4da848713a555664bd8983090e25fa0d8d559260206c2acbc189030e33b2acac5bd0889564e05380a503f5564639a956b2a3a474aac7c12f06f20b2aac6c06d07f1538633b83df29c2137aac5c5bf04f9562605881faab0f0bbc1c341b383660372ac2c57b0975560e006801701b956060b49527066555fe300957d871609eaabdc0dd003e053aabccb7516ee121c5b955779a1e340c2438cf6aaeb07c41c3555186925542ab9c21d043e262ca52895e85871cb439884b3058555c63a1835b105955be1ad956e8cd319a49c6556f8a1e554aab6c01707f1135625384d4aad716fc13d5569906e1fb2416c13d1059323609e8c8ca7e34fc43505155891210bc8aa556799ee04f45b9556580ca05aaaa8c73b2aa154b6287952caaa307fc287813d0c965542ab1c48d092635ca161c2c30c89558632d8644aabf121caa2555d9882108aaadc01b07f1556610183ae910f080c44387792a554e3e39d864b271d555e24392eaaaab04ec416537b8a9a4b64363937a905b07fc41683ae98473064607842f18455056103874302b65052aa9c13d040e221c416c7e90fda1e0c3c9882caaa3056c33c9502aa9f098c1c3554d869a0412aa5c1e909ed47b639a872d0e624a0c8f6821d043e54faaa4c32f065a059490342c78e5a1cc4163953faa7e0ccaaa3c15b0cf22922aa2c13d078a3f92aa1c5172671550628d9378aa7f07bc1c3553d8b6a17b2a9dc21b043e0cb2a5fc5bf284520b6a5f817c89ab143c9ba84d5105a20ca9c7d38f0d8a2224373537b907e2142998d37b030e4cc2a9cc5b50bdd510e3069442aa571cec325869ca01b05a4a958c5c9fdb403425f8fecaa6f005401180dc97c30d045f055358e6a54ce092814eaa5f54bc6048aad0a1a309aa97d52f0a22143c6005531885e45a2a97ca9f0a162a92a96c1410c9e540aa95c64306654c0e98183aeaa5313dc279816707f14fee1e083bd09e54ec69fd93b0aa4f087c1e086430afd231646188c50afd24c649789310afd521e0068017290d033e1a180ce8a4f1b1c0c685268d471a8c28284ff184d1a8e610850b185d101682a8405209d) (ReplayFast.packedGroup 6 0x16c5ae9499022603b4385838b071e1cd429f9021011e00640d09248a0430e2c1c787350022004c00a81a12c1207ec27295da96bb2d7488d93e09eab3d54144828720413d567aa82851e7555e612f87b30fd127ce4fe8a09094e27caa29c5bd0881446e153805b010a083c38588710a7e145428d82f5084257a427e82f7066a01dc07695db06ce290ca298159021e3f8417c860b0882183c88d957918ea3c2cac055798c1e182cabc922b2b032fb455094b5126148ae9158287051240aa915cf45050a3d7288dc60b08820a448c6916520e6405c860922b1d6341cc7588fb09f2f3e5c226845722353e5e7c284491f2d55e622c956188aa3e0aa9cd5812379100e8908403227d547e009801b011d5436034945aaa13100c206913ea8ab3e748a88451223d514e1609560a01f227c7e184cd097e403a9f0c72726f14d9e78984571e3e3eca97fc04724f14b7602195349dfb060477e83aaa253019c61150e1816614dc0d05091abc6424285fc4c91efd2b463a08ad09e7f3d042248f3e9fab460c26390189e3f1314268900a9e273fac8949136979f1d149564b51979e3f5202dc05b270e3c7a521d0bf06cd016e02d8f1f0c4a181c30286030c021cc48708b512b92083c2a2853f022a570c22080eb2b1a308c19884fd0a3a222c27d8a43289e464cb074a43a2660f4c2b28a4296a3438402d8f1f0c4a181c3028603041e1514ae1811507160384075958d18462d425f2d14522d52d4629f82f52afa0cd427e90bf06ce145c5a896051f823b14a84820307561fa43f687830fc62f94a868f1326cd2d46b028fc12af23b145a88b3d090e2d02870cf1f00b643843038605041e53dc08a80eb184656ac2139101a2663b72870c72721c255041b350e180b63c7c30395c3217e308c07590db841e045285dcc75217542fe3988b4ea1470bac1995091970a2e342448b82a0ff083c90e507b827a41d6217906f894e3fe22d0c5a104993ede7db95aca05b32741a28aea9db33b64ad64cd999b213ea15ac745040e0ad44354f438b5e16c48514c759e860a1463a4f439e820a1c8134ec59d3a3d0c76295f8a0532fb419f8bd4a04b096484d4fe185360a9a7a4d0451eee0a0c8544f4385123d0a762c2871e893a767628e9c9e87095c7a44bcf979e40a41438f429d8b0a1c1448ec484870a1c144824320413f6e424845908aa3dea7ead0bf1f5a0a0c8374fcb88b2112c7c94fc1a13641cc12b8f249f6f4af4ae54f1f80b6083c1538f1b81da045278ac08103013c4e204908b04ae5152780c7312c1a147276dc2071f953b6695e95d29da702849f04ecb9e8a095c7a94ebb86ce3b72621c5912a7130ee7e0825718852d3e174833290430ef41dd84268eb730ec2c6803f25fd17862c49074848740b42688fb680b72d3c02d8f01021204447ea93c322663f6c39a804d291207ec76e838f17ae560c5a7873104861d6c984424385ee0e3c02680dd012a2f5cac194651fb644cc30394bf169e181430a83ff0dba0b5407d87312c1a56ac3ff91c30b02499441085e104863b34769844b1d95090e7928ebb08963c6c76d8f1504863af275dcf131db23aec1218f0c8bc35814251881b10aa17848128ed28bc33c942f085dd050a16bc77148219042581478f90730896417278fc2571e3e112c8474821ac0a57e4251882110361eb442a907b00623f8283dd073204b40942ee4fe19e3e0a141144fdb809a181c6118017071e03727eac7310e6a109c21586030c0e514c302838f2b0656ac274851903f6583476e8fc5809652227dfcfd51fc213147ed4f018c4a016a3d2cc3b25ba51a2041c03101061e94114405b9e02016c93a4edd9f7e3b4477c82551db93efe7df825904b640727dfd04304ae420277fceff089211547884f078b0a41ca760c5870b1a44d2611c5a1240d21c62d0829f240d1ec6268865480b71c9c38581090222580415382910c223c049bc804d169e44cc20d838f01ba025439a948903f62f5cac18b4f2a6a016cae4875b8a320d7c0b5405b8cc60e3c5eb8563240a0e2ca1c85650b021b7416a8ebf20fe0c2c932853f00b63b747688f1d1e4e3b04121c3b9042200ec08d84c9191a21b43a980611e11016e611901d20d63efc1dc805b042600bc783811b0eb61ec443882429e0f41ac26490749847095c78f8fc5212a0ee4783811b21b632348488c2320f5436e018821110da1d4c02e908a9e3f095c84d4f07a12a132484e4f01854e18441c78b4f0856109cac185152b553b0e76184d1098e4402761d0e10992436a2cec0492a65090e2ce82429d7f0d9caf3459d8aba167432a905898470a146114eb99e023ae475f84c51d853c0678084d1098e3c7a780cf0709923c0283fc7312c1a0c24a6695969ddb18bc32a4bd780222f5a646c62d0ca9310e83a91291f7d2dae77b904104ae41fa5aec611054d2d3e77696070c0a180c151870b022204249c385452bfe575ca9b853f25be1c245a785172b92576c17482f5292a517a5a7c38b0c06560c90392df0c0a1cc405c8c8d23f60bd418082ef0aca552466c8b4f16ba310c67b951f19292d761018b6b06b20cfc6574b4f970e2d3ca8f8b5c991b02e43019583240e4b7ca9b95d70c0a1cc42cd928309fa1474806888b2bda2b7c5b98cf7191a3252b03c70b0222042439393791dda581c1535613a1f2096484956078e4e)) (q (ReplayFast.packedGroup 6 0x12a62a4854b0c5a12a241dc54d093a58841e345138072043c70b410d8ad2159c2b185810ac215242a583ff1cde103c20684011bea37947498e7728e6527c03493cb09c23a2c262862d0952209c3fc95b501de04341e791c5005600e47148e171076144a086cde508ae112470b8e7f021a14d48fe55b5ab6a022c70b802b08ae0f3a086c10d2891474602091fd08ee02ac29a91d103f558f65ae814e9077564c08695b48a2700a408681248957152c0b984c30a2612ac411883a814b02940558480886715342a485af086558ee04e8434ac73011404744ab8a92152c08d84aaac6f1d4491056358a9a51a4b19d621093958962a696248c6318c415c525d8c0a49749a55631874e1a0c39b51b38a2246ca402c0b5100958be039962aac5b1a0435a4fcf8026008406c4fbb9f760b9416e8fcea9fb0304a7e4405880a3b42b15c5a707f14cfe34484f8a0630dfc99f4fbb9f760b7c8184c7d98fa544c637864d1aa5544e32595128c7718fc31d8736ac531a1439b863f09f5589e6be8c790c9a35eab12d4692c42126a527caf100f6293ab11c4a32c4320743fb561f8c6a18cc39b4e338c5e0484a1a8e33095958763678386a5a71b0c37152af8412123c96951db81ce4aba26ec13d0a0605f48ed84dcac3706acb0cc78d0fce0eaab0bc67f0cfa15fab0ac3af03be1fa43c19340ac1316eca1c56078e9a4a4433e86570d6958061ee84de8207082408155ff8c22496c91a55ed8cee142435055e987d2487c8dcc1f50905384670891b91bb1579e104807b02074df408155e382ba19dc3a183af0fd21e0c41a887b288e4dd4264869ca9d3057428494e8a68308149a055bd8e1e0ebaad7c3e926ad566e38d8620ab2f008422355818cae4c22abfc3a706ce222c718557d84460a3a718d44b1c61556e3a48628aa8313bc03883faaa6b1a0427c55278ac21594a9494ef097600641fc54e187ea5674a66c5a30e6d528e10d82a0a5e34bc4199406d80da0fdaa0ac209076150362fc87410c42218c4348835103253829fbc5712ab5245e48b891900514f862b093f6a6cf09fc150535d86b256f297dc05107a94b7639f91e526b9486e2e08440a3e717e42468620a3271cb43918628a23705a499c91bd196a47ca30cc74f0aa914a621785f90e7a174c361861910d21f8c40c852903b611c244bc3bd112d408687c90dd080243a2783c58d1e0d15660e5855886270d24189500d8d1a40327e3c5ff1f8d3f6e3a7954099b31a34a664cb58b4e528a414c11b105132be1d492fa81c7125c0714bcfa04243e202dc05b27c121663088605054d090e5788cf3179e34f202dc05b0a7e3f6c385838f0226042c087824301f621621a3ccaf068e342a657c33f06b232d242cd5c926361cc4a4c951f16ba4b7428e8859008a08c4804808f0aca17d40348cd890b3572436e95f30716147439a81a103f605a4445959716ce15cc13f885922110d1e1a38c96992b32bc1a383591929408620690dc995f32bc19f8cfc9fc341b412a90989fb71c9c42a93789f2f0d5c1ac8b1e9e9311642258f6c912f167c2bf48558e16016c12195c9010a1cc4210887110aa222c44b953b065a0b0417795e920424a0c1534f0b90b62b4678589319fb63e5a42dc85b1262342a42dc35906ba2b8242cd0dd0b0a3dd4853885b21b92156385805b010e2154118838b071e158c2c08243010a043c438873105de0cb42108b672b9221645684b6796ce3afe75f845508b23da275fcf6f08b6436242cc6072ad6181430a84fd07fe1b7407d93670a7e11048848f430bba216440f84a31ede2f6614390a495a3090c15386110e16016c043885504620e3c2b18085021e21c439882ef065a088421095c900ee2b4475f919296cf43ec86f84571eed2b4627e8b670a2a44245ec959b16ea34145688ae097b31d141d687e90f66098242ac70917b21804121870b00b6021c0858113071e54d4af984212bd2181cabf86050c2a0214087887109fa572403b8fe11d7e0ffc07d919309fa1b749b38f4918ea3d0c90d84a30bba206c42a4fe18c06180410f873122360b048c983bf25052f66121870b00b6021c0858113071e54d42108085021e21c420f84fd2b9201dc1538fe10c16183caf495f32a4e1844ad7821f07162f6475fc53f08812f66398919322363afc2bc8029016e07bc27d9351182a2a845f68bd929694d9e60a8b3f15422fb45ea9415181d4d469158f48a23754ec1968331058205642bf88d313a652d44bf4b6796ce363285dc44b21ad41dea0683caa0431cc444588972a760cb416092589f43424c12a906292630d5c58542438e6224c4b01805b04862d74a4c835f07160e3c39a820f0a7e145c08581a11e0349249a84b5d802200640474a43a0aa0a14858493196ba181c121805b22523c049c3424396ba4e1c17c87272a821cb47d082e900b62d7408782f5084257a427e86072afa0bdc1ff91290c0a180c300833500ee03ec3988367148658340ac81610a7e12dc2208645204224c41218c74a0431cb439886450c0618048108c751e162314a5a8beca0431cb439886450c06180412188c5296a2fc49b38bec8487185481084a310361fd412189c1137e517a121cf131e3e3ecca34824320ed40867cb84551ea93e863128b5d85f23e845ae931b00b53e86153872720424de263acc7521763e841419064a043) (q (ReplayFast.packedGroup 6 0x26ca525c5170a2a13f45258ec89a3729ac24c8db494df1b4436a857e9497145c05784fd0e3a15340eb8a6f1a36292c9f84d1b8e3a075c5818ee91a05292e2a680af0a2e346c53780570a2a0f4c29f84fd0e3a075c24a964f246a292c7748a28ac9f015c302953d2c8e3a5a537cd971af6124c24a8db92c4a29ba9f8cd0f1dd22c3a955c60509013b266a9871d03ae1c4c57a8ec919ed39de1ae8e229ce70d6c711c71d03ae078438993f09a3713f438e854903ae1c4c6db8b1b1d92346a705ce77080239ba6e9c0811ba5209e077848287c739bc7148051234502be02b8e99104e02bc29683e29ba70d7473948558a9a152c28d853f095336446cf864b1b410f8e32783ff0a9a152c73b8e8b10aa10847378589098a4aac254800107c52156745864f1cee0ffc2a6854b084e37d4b2b805d09520f8e40183e28c9f0ffc20d841f1bea39bc74580330b124aaa057c827015e3a642a685490a9635fc6cd963f0aa2146c6e08b230c96193c6e18c890a8a2ed409e8dd31b7e125c53880ef10aa120c20f907f1bca16747144dd3815e152c2a488270a9a366c6bf842d00ae18543028dd30836388c73793d508ae382a6e9c54b0a9215346cd935728d60a92413c0af0a9a15242a588271ba635fc6cd8d57092612546df946b14e1374e05788270a5a015c1e98dd2ac9329dc3258a749c33353424a8a689ba73a642a58e8b1cee39bc26284011a99209e05785490a96209c6e98d7e904f209c6e9c5350a6614b405780571d3215442a783d31c3211dc23a9649293e4f2c0fd8de12cb600cc6e956498b46379439b4e199bca5382413c0af0a9a15242a58d9b1aae11d4249849514e2209c2dc8e22904f152c2a4854d1b36015c8fe844720fe007c1ec93cb28c215b425e88271cdd02be02b96491c3202bc223800f0a2a468c73740af9c3259242a880af236b02cc2234e738e3a075c0f087132369381e398847509f502be70c96490882381c27080af03f21cd424140af9c0e1394b2481fb015e4fa2707cd4f1ac2192c6af4e079c32592474c854923fa110470784c51aee145422b8d4f1baa1004b148e069c1f15246f18e0f2c52115c73984010a2a34eab14c4e923a311dc0fd48279d323a2c71484c50952209c3fc91c508ae47f470b4e19ac923a6429685352caa1624b27843f0aa2153c2a08de51d16131425488270ff247447458de5077e015cb2c965f0bea07ec23b847909f658a470c565f9d3216240158043255659762078df4acb716246f18dd3081e4aaa8e8ce29007a471495584570802103c70b8e771bea13a48e8564f9d325924b2a92052c9e115c70b5659802600940a75657a5323a2c2648e28aca70bbc8cd564980ae3a642dc9649087a3a5cb2784552ca5595602b96538a2a59461e98e6eac9f153429f85171ad259366b9864b1ae159262dc8e970b7a170402b96490a2a0f4ab25cda30c963692b24ce990a92153c6f28e6f0e6e11542718d77098a3a2ab23c4551cdd388e2a4854b1c4636fab22c4e10a5a4fa42b984b4ac870a5c65a5641808e10a2b1fc5490a9636b2b1dc0470ffd39ee2dc857e900320744004e0b9c5e382a2d9c6250e6d11ae705846b1cf510ee2a68549014216cc21d56358be258ce3a59378ac4b181491a40cd808a4f4202bc057019a589474984131bea0ffc98d562587fe1594b128e8b00f20f52b12c3ff07aa4c6c0088df524ca10249e6c4e11ced4eee0e682f102a9202e40d880aa33b4e1ca3e4e018c0a207e3a686288f4f1d342f1c6810d651576087947c8ab7150406b45598032053a1f0c0fb0c2a0aba066c0571d32156470b85910b3239040668e9707c2475471e82d505ba38a4729805123390f862cc8e41006e164474b828908b216042a687a30f561e9c2ef87551046207c42b8e7f093a03f46fa804707aa164474b85810a9a15242a5841d1cee0f841f1855b0aba001c2f184b10dba4eec74540cd806e3a5c14484590a9a152c0d193cd0f461eac3aa8769019a38040028df507c6011c73b95b5883a0f529e6ce3d039a38a22acc1cf00ae01342c88e970a9a152406e8095015639fc2d7844b0876202c40d85590939015e02b8e6e9c47153c314483b801e02222acc0fb01b5126e24d85151a6d144e1c785f08937152c6ba446b8ab2388a15bc70b0be102ee2a685492c75015e74c80570175043631782dd056d02ee6fa8581021a00cc9558e8b0aca10d490a8e2909a202ea21ac54d0a9214b473f844910ea1fcc3fa91a9103610cc21a849d09363a5c04e80fb0c2a385c06d85430be1015e74c810d0aca160428980570b9237942cd8045107613442628e291d164854235853103824c7241dc455078e1fcc8d48823086612a473f8e8b0a5a02ee2a685490a96353c6c98dad07d2145421140578b0220ec01f92ab279a58d4b12883b28d21fcc3aa87fd0f5a1df48d480770a9a152c05d8e292b6a015c03483e31ced56d62c0803f25563a2ca3487f3235256d205dc71f0a9a15240eb81e30e26212c30d88690ee603fc19e82830176211472884351ca60ddc92d8e7eab6b15a42b385650a9a15240218129242a00a42968095086a39fa955c4c5255520ee74b85931c81144e41d84c501f616042a68513279a58cc1e553cd88ae11249e6483b81f6160441d84570892144c9e692ab879a4aac25453cd8ac6385c73f93cd1d15) (ReplayFast.packedGroup 6 0x1202744ce991d92192c3278129015e015c2a6854b0ea21d2c6d08d851d1248d4712ce251c1d3b262a6854b1b22193c05780570a9635d476487510e9636bc6d984970ba629a491a93bf1d2d3b262a58d1903ba075c389937924fa29a45d680bf16320d6c981464f8d2204a40578e990a961c9c9bc853f194a12a4302864f1d131a443259649092e371a713ce93099e38a2712c7ff00a214b471284cf09923a22712ce270982389273bd6410ffd388e0cc80289c1f383c26584c10a5a39a2707ce6b098a14b47444d599ab23a4a6f8c4b30d0a54a26e6d44308fa120c21e81f5267e15fa65cccb91cd6103c6f84cb9882610346f64a798e5a11d44f0d38509ed26ce0f884770a79134e27a84f303ea1cc424143e3841648720bbc349236504a605785490a9605dc09484d31b8504a60bb8129015e015c74c89e11cee28b44d983e907c528b630c86812a9527860bb80af02523a644f084f709e607a430c85550ea228b2531d2e5075d28b62a48ee91b6a35dc1f484931c1d2786057872524fa05dc2a3482fa7164c041d7478fab2e15fa368cb07092a28b20bbc0af0252015c74c85450e964de42aa81e902ee46f473b84f70d021b441f483d31ae229e2368c54d0a9234446c98ba5162632e46d1813d0682143c71141778a9207740eb87130a96348c6d68bb514e235fc59180bf26161e343f39414825302bc2a4854b02ee1b446e185450e9636b425b8bb526f2004400f812914e22c8c06b8d7f027a02fc6fd46d1815e152c2a4817709a73a640f1874f1b82192c6d641e38a961524691927d176a078c3c687e728d9078e2a4854b164607740eb87111b5905de05786d11d3215342a481dd03ae39dc1f484ed1a22364c0bb8ee90c324e0c1068b13066a2e9409e961a82ef15242a686d11d32015c0578dcd1cee0fa46c989e11a2213b425283c103ba075c0f187130a8a1d2c06f8ba526f2155453181ed1ada1cdc58980bf28a604f4985846b0f1e1e443c6882f0ee21f9c26980ff02ee0eba73bc54d0a9239dc0f481eb041a13e4a9a87310906364c6888da316262e94739c13d0a1e39ca73bc6190aaa1c94393874b09f246e47744dcd8ada37342aa8725096a0fb4a774dcd8a9a15242a581e903d642246cd83eb0c1a120a6b8c0af1a3529f605f836c8da33d6c0578e990a92373453e927d0a8e152474c80af1eb6373452c8a7d24fa152c3688d570f4e29e2368c5491d3202bc7ad8dcd14b229f42aa81ed00ae35c43688a6b092a35da6b8c54d0a9235b424a8a628da30f042a486050c76120c25a8d7109da0fc44e386d094f315246a78d5f17162be4287813d1ced296652c8d5d1d9234ea52cd31314f2124c52c5313892a12646c34dcda6f2083c39387290e9e1d2c9b28ee90a8e12dc25d9235090615cc277919503f5346e749840d1cdd29f63a787510e96383c53e8d1b0932373268dcd1b1a9d3d6e0578e990a9207ac30c85550ea21d2c7078ee901de29f424c8db51b9b372c3258dcc9dd315342a489b31b2529f65358a7b0c9629f2764c49714a535c61e2921507a639ac2678e209ab3132c73743e39d16131426483e2949711f423f873110ab07d427d4435827a10d22efc5df23a91e060cf8f5a886b07740eb81e1035602043c042c387a61922057c0af0a9a152c16184350a3621546ac8a4b1b2235346ba84931c3258946d74d598a7e15342a58d5b1b42361424984951b8e589453b4a4b886a146c16180af0a9a152c5258b0515ee2c442498495164a58945154a4b815e0b0c21a851b10aa15045258cdd8a9a152c5cb8b891746124c24a8bb72c4a28ea525c057086a146c1e982c3015e13f474c813d0e3207740eb81e10e26152c38886e90f1e1e0c0bd80811a7211ac2258e6690ab10d428d82c3015e292a21ac2c309fa3a642a4854b086a3704b1f8b230c96370c2a28bb5027a388c1ad8d22886b0b0c74c854b0a7e10d465244a98a9a152c25446499cfe1124737443599ba0b0c05780571d3214fc21a846b1cde49d470b844d1cfd10d674c8855015e152c6d98db10c92356420d84349ab311f4ad486050c9f29a424b8dae886b0ffc74c841f0c9e39bc21a8df499bb0b0c05780571d3215342a58a4b0a7e0f4c6528cdd1b223864b27923499bb356474c864b19b935662a6854b1b3e3564b278495246a29d266ece990a9a152c6ad8da1092a593c91a9648994b360c6c2864b1ae9292e2a4854b1aae35fc2a585490a9a366c24984951b7e589453849b38a9a1524b2546d181be1cda161c5151496015c1e982c30da23a642a48e6f0a7e131469d8e8b08024f32368c0af1d3211ac7374645889639c2235c4c508ae1124268846a85871b445258517015e13f402b8e990a9a15240eb89b318fa15046528d71161627444e98b9d1b1e04f4a898ec90e621cb4a2182c30966191466e82b126613b2623e848109c20fc40f88a6f0a7932963258dd3161931f66c4864b1b1526ce36880570a2a0f4c52583c51cdd1b4674c85150a2e292c36a854d1a9215247078c7d00ae0f4c057854f0a82593c98986d08dab34fc3258d408da3153474c8d49015e32944d980570da2593c764847d0daa0fc42bf4d499a92192c6a54ec9815e593c23e84e70e6d32961e083bd133e546423e46d18a9a12cc34286d10c8a1cdc160964f194a35245798d4b2aa22e124d9c9b70c96))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec29f80af0176150411f80570a2a299c28b84330906139c270833682eb163c332961f1bc637842638174866f015c19d8337087714cc39b443380ae299c38c81dd03ae1c4c32d8d3f171e2bf46b3813d2c8e1ba219bc0571bc6378426383051bad08fe02b851514ce145c27e84810a7e18149fa84a902f72c2c69f8435173902ee13580af00ae152405d823f090211fc3048605077a13841f4851707e205ec19b8d5e87e316548d180130afd05ee28b84fd0a920fc40bd86490926281c2bf43f180ae15241f8417b89fa015c323871d0a92075c0f087131cde1a64745840f1102131c3c3817b160d08fe0578515015e13f402b854914ce08fc2708e0b0a2e10ca11fc05714ce02bc27e85490a2e08fc219cd5f07e32be41f882c385860d541798c7087e315246af80570c8e1c7438c81d703c21c4ca81869d027a21e45c5885d0a8a358469d96470dc509ae30683f1090508fe32d8e6f015e120c2078de51d1637d42638e2900861544b148125027f06dc0a740bb815e02ec28a85170e2607840eb85490e321c7402b84330c6e18e4315854b0876282c5068b2d0da2587c1d483a7074a391c9f38de31bba376c0ba8c57198e33b411f8121096204fc13587568da3152430283379b96124c6c441758c6e18e431585490a960e9c7238de31bba375c09084b102ea20ac6ef87cb066e469a21dc71303c2075c2a487190e3a015c21986390aca15cc27e843b23fa111c368800f002e023c83f465b88ea382a21dc54908760cd41ad83492396326a21dc0570c8e1c740eb81e10e261a7444087870302103cb2844338c7213f4323851715f2357c161869d2a5a21e4638885d0cb61b9c6b040bba35a11fc1f480ba85870cd41a491cb195502ee02b86370c72159431582c30a92152c73f8e531d1604842588825101a10cc21d80bb1d2e39449a68e16815f015c057882f0e621c7c31b94c309ed1c7e39893fb0c12015ca7783e907e611d438f85952346004c44b471f80ae26a4a2185970b1e192452f871e905f02bc02b85490902120c41783e907e2299c53285c90c524de452c49a98a92004c4d48cb926f2022a533c59507a529961df80570e3e163c2dc878e8e3f39c474a84cd097e38ac90a8e8c82530efc2c78e7a815f015c094848109060fa438f83d3015e102c417852d145a4fba417d61f0c6e299a057c1290902120c1f4871f07a602bc22a8a64815f120c1f983f107d2120421e83bf00ae14b4057857f105e299e31981f709ed02be00980af13324e1c0458cb894cb120c1f496508e3f015c2ca8e6f1d2614b425f8e8a881739c474a84bf0a5a3a32094c40b025214b438f412980ae102c31b873127f6182430681290afd1c7e02b85950b2e192438f8a5f9cde299452f84331cfd29962068e9294bf46a43f994691c811c7e02b858f1d2d192602b858f0b2a12a6530846b9d021124738440b8e6229e426941298c0a1cc400981290ffe4de493e85550a7e56cc0f4953d09f211d45684129a9861814398921f015f27344cc9379093222ba02bce9900ae02bc0948e271ab104a632480af081615540f681eb03d204a49bc846b00ae12cc38f89c1137e12a2259c8b7116a12a6254882f0e62510c25984f6905f29bc39b84810d0a10f42bf471f8c9202bc205855503d649f42358497092a1c7c3278cf72646347238fcb8726462eba327c1dd0e2629f2324c0af081649f49bc854d03ba1c4c3248d0f1742297c53e8d688c9302bc205855503d204a429f927d26f211ac74c854d0c9e4ce4a9a86492c9a1c7c68b8dab175639cc58b471f8a9a07740eb87130c9634545d48b1519760d04417464f8c9e3a6402b80af0252102c712855503da07a40f3853f26f211ac2a683bd14ca299c32484951a92422460f8a6f0a7a12cc276871e983f279432589e894cf02bc3d3846a94cb15540f6853f0a9a59344dd8681145a14bc259871fa5061cda327c0af081604a429f937908d63a642a685e30c92593424b8a648817102c3a587510e3e15340eb864f1a1e36646ca8d690ba65712327c40b0e961d443a78e990a9a5934532864f0ba6175c60f464f8a9a3a643a7874b08161d44532864f1a2e36ac38f81d706b23eda327c54d1d321d3c3a5840b2c9a1d443278a659b52192c6d34a6188961154733464f8e3e15340eb864b0ba6571468a464994ce192c532440b88d602bc02b864507a602bc235840b0c8b1c9c39295e8895315b42b883f11b99102e02b875102521d2c32293bf1d3202bc2358727095235c474b8d55081634da322ce9900ae02bc094846b0e4e12a423e83e907a635c43248d368953389423e83e907a63562235c129015e015c74c854d0a96193c23587270e9e1d443a58d9f1b9237146c184970ba629d491a852d277e3a34a0d8e9488d702bc0948e990e3215340ee81d70e26152c9bc927d0a7e11ac6c884a91b4229845d18d6b1622125c24a813d1b3a351437485c9206a18a2235c0af24fa4de40ee87130a9611ac5348bad1aea29f468c446b815e15540f581290a7e49f402b8e991d12389c70784810c1218142f58ec908d619147334ec983ba075c2a58d05172e2c14a3693010e21389e94c8e269d1302bc2aa81eb025214fc9bc80571d32152c53b8d85092e371c3028ee88c9f04a405780571d3215342a5864f1d92192c74485550a7e07ac6d08ee99c4a) (ReplayFast.packedGroup 6 0xffc219ca671a350c3605780570a920c342aa937903d207ac0f68a6b0966295c2ca86491a3614b452883e909a50c36057854909fa145428b830d1636353c6e98db6861b145c28a84fd015e015c323871d0e321c4c29f830d15ea354c6aa835d0d3a4a9443c430d8a2e13f4057830d1606374c6bd430d80ae1454533853f0a2e02bc249830d086611ae23d866502da20bcb0f443380ae1454533853f0a2e154453693f501de48d441784830a6a58a2186c49300ae299c302865b14da03bc219416d82da015a0fcd4cf00ee05ea0f1c0570c8e1c740eb81e10e2612545818d031af601f41ad94ce815f02bc384805682eb15242a58d2306b62c8a057c1750d2202bc02b854b067611ac33286350c66078c0fc8737074e34a46618343120107e62a581e3015e15246e185411776361423581750d22015c19d86052a7a2ca409e83051049078e02b81750d2211ac33286330c6e18d4315943d06760b5405786470e3a1c642a487130a96078c2a081f9112e0c34302953d176e174c24b86e31d1a395451d888f02424de443d84b109fa2a3c34e882b06921f2c318430d8a821c74389854b0e6e47c41d381ed16de2dec5b185552a460d0c27e888f10f654aa0fcc05702ea1a4423586650c6618dc31a862b287a0cec16a85490a9607e439b8e471bc6377409084b110561f2c15c830d12030be46ef44798686221a0fcc1f90c0a11aca9e8057015e191c38c81dd03ae1c4c368854b140d07e605780570c8e1c640ee81d70e26152c3688b0483c7015c0ba869108d619942b980af0a92152c6bf81f914ce1ffc0f1800f009a011c20d844720fe11f45388605092e36fa0fcc549015e152c6bf805702ea1a4423586650c6618d42b984790c0a1cdc0fc882f1bc210cc9ea84571ba911e62a4854b1afe015c6df93f50ba639c422b84491c3647f4740446b815e015c2a4854b0ac616542c7922108d615046e18dbf1afe174c3248e7123fa0fc2235c0570b1e4884057854b08d62eec5db89a9112d11ae48080570b1e48842ca80af0a96282c6c28b290c9220bcb23813d087e14b4205847908d620942a880ef2a65282e02b858f141506c638c81dd03ae1c4c2a58b250ba606c4a8b4a0b80ae191c38c81dd03ae1c4c2a586d1160a281e59289a98ba63a5a480c057015e191c38c854903ba075c389854b1b861b4459148978a962e5a44ac7ff15a1209602b8e2b08b211546fd93c31c411d5e44a84358fde0ec20d8ce8d098e39c20bac0af00ae191c38c854903ba075c389854b02ea10d42aa927d26f207ac0f686e90eae078c5918d23176a29c46e1865f1afe322405f834d03611d5e05780570c8e1c640ee87130a9614fc44b8757160a2a3c515932d27151d5e05780570c8e1c640ee81d70e26152c3ab8901172e2dec51d849725ba2edc5ab8605245e1964412489780ae152c6c28a0314ee125c6e38605245e587c412c48107d604a431447578c8e1b42374cdc1164e2ee429f86d11b9110d62a4854b0a3637042a08d830a7e152c5dc8b270c8e1c4c6e494ff185d05d605781750a821d5c21a80af00ae152c5828495092628ac59282c381de0b0a21ac0af00ae299c37485410a9614743528e0b02f64f2c2b0860d0a7e10d466e8b9708ee10ec16193be886b13f421a475780ae191c38c81dd03ae1c4c2a58b8915ee1b4429f8d5a8dd3150402b86470e3207740eb87130a9614fc68d8b8915ee1b446ad4175815e15242a58d570a9202bc2a5805702ea0b0c6df84931afd0b0e30286290902163c382879e82eb02bc2a4854b01de29c424a8d7e815f015c2a480af03d607e407781750586155428a85171abe29ec24c8dcb0c0a587c9f786288d3339dc211447b8b1e18a2161c0af03d6015c2aa851514ce11ec05781eb0aaa13f428a817501de0b0c34c86e9080202446f746e9812237b234cc40f08123992161c0570c8e1c742a481d703c21c4c57c8a53058601eca67447b815e07ac2aa85150d2205d407781f900ae152423d961f27de18a452c417bacba39ba0bac0af01de07e40f580570c8e1c7438c81dd03ae078438981752c3e15542a085150a2e14fc27e93ef0676199431488250c9205ec37486990eae28d424c8b9a904b015c53380f301de11dc2968e0b18ba0cdcb23847988d639c406b83f188ae386a19bcd4119462bc45c195511a7d08fe1d787790d3505d605781f50e6211ec27c85170e6202bc0fa847b09f6015c31b83c109f211e4304860d0c8e1c640ee81d70e26150428a853f07e2199470586490dd102ee2b4857b0cc902be05d80af00ae145428b8a67066e08fc2198825090613842738175087710ec417cde108aa379a412c43f077e015c533860527ea209433285692c8e14b4703846b0be920961df80570af618dc70385f52c8e11ae7468e71098e115c71580491c3510ce2408a610c921814a9e846a847f02bc02b8337047e145405d854109fa191c38e871903ba075c3898433090218143748dd30d332c34584924b29ce1a62219c0af0a2e015c19b833b047e02ec28a854109fa1c74219848309ce20945868a8915c2221caea83a70875209602b871d0e3207740eb81e10e261d5c5ba880d86b652823abc647027a540c19a83490da232dc38fc2f323951ba66a08b8315e21b4699687108867015c533865b1a822e0c578956f19e50cde29f80ba847f)) (q (ReplayFast.packedGroup 6 0xb0c39287230ae618dc22289e082db07e402b859506ca1ffc0238013001e299c9e192a70a8214fc1dd80af0c8e1c642a681dd03ae1c4c0f381e903da083c2a9908902da126c0f183f0893729bc6fe853d0c6e4fbc2bf86810b6a1cda0b6ca8b144e2c5c58080bf02d90d9602b81f90b2a02bc2a68549278635b43ff92a7008e0d9438281e316250d960fc80570b2a1c4c0eb81dd0a92153438c80af0a96366c3ff8047254e299c6b693c30c8e369424d861929ee2c4c9fa81e283f302bc02b86470e3215342a481dd03ae1c4c2a58d1b06ca366c6a384b11b4a126c30c94f7015e015c2a685491ada4fd425480af088248442dc81f8896302bc02b854d0a921c146b684a9242207e224dcb13041a2e943688d9286cb14fc1b2849b081702bc02b86470e3215340ee81d70e26102c02b858f0ac602bc324920503f1126e02b80af0a9a150468d8b85085601dc5bb854b1746191c38e81d703c21c4c545849b237a28b45418ba9299e143c5d0449b8a8202bc2a683650a5a19245c943658a82346c05780570a9a152c1b2856d058607a424d8ba321122e1224dc53f015e015c32387190a9a07740eb871308d642246a18d4b0da22bca235c53f015e015c32387190a9a07740eb87130a9611aa1b2c5410a7e02bc02b87190a9a07740eb87130a960d9424d843b974636846c886470875126e02b86330c6e18d42b9853f015e191c38c854d03ba075c3898a2d09ee37c40f781e929ee14f42a0920527ea07e41f8c40b17250d9629f80af00ae191c38c854d03ba075c38982c3041a0d944f488fb11aa1b444ec43658a961c4c0eb81dd0a9a1c6402b80af06ca0f0429f8a6f0afe152c38981d703ba153438c8057015e0d9416181ed0c8e19943a7852d07e2102c25485b50e6e1a04235cd911b4210ee3688b10881735cc58086d11ad10fc63a7820d041e07b4057854d0a962e8c51b8b930d02125c39b8601174d0d96161820d0c8e14fc3328a2d066f36446d08b110da22e8a161c5550c321bec33241f983f20fc4738419d833a388a11fc13d0a1e540a0fcc45908aa38120f1c82503c611646f481731c25078e74a81731bed06c638385f282eb1d5c372416da6661b9a057c0af0a9e152c0b681e302ea34142a58b0506b608fa0bac16d02ea02bc3a587510e9e06c402b854b0cca4fd42ca86490a8207e46d99647081507e602b93f50a5a191c38c81dd03ae1c4c2a581f90816174c22a8bb71cd239ac261951683f3015c9fa833683c705b40ba80af0e961d443a781b10e4e015c2a58dc51b92360c24b85d314ea48d429693ef087636c20b6c175015e1d2c3a8874f0362015c322866514ce4fd40b681e31aa6358c69f8d670ba6102c32441e380ae06c4057874b0e9e05d433287510c8a078c0b6805727ea191c38c81dd03ae1c4c2a081f90c9214b48de82c31aaa10cc67b41f99706350457886d11a6d078e02b81b1015e1d2c3a781750cca19143a8816d00ae4fd4a5d86490a5a15048de82c3194e0d0c67b4175815e1d2c0fc833506ca1a4402b8549067605d438f81e283f30d942a5854903f208fc69141f9815e1d2c1b286910362015c323871d0a92075c0f0871308d613f428a869d0cca220c2ca87ef09362ba40fc8cf88937075c38983ae88d702bc1b285490c8a11ac67c823f80ae191c38e81d70e2608fa235c0af0e960d9434881b108d6015a1b2c0af06ca15242a5874f1b810d960d880af00ae15243a7874b06ca19146af846b82da19921b2c54f015d06c6057854f0361078e0f1835b06862b320f1cae90692326a0d8c0af0e9e06c40f1836488671b9c97180a286cb152c2a48dc11a462c8c0ba854b0a920d942878dac86cb015c323871d03ae1c4c1b241e3815e1d3c0d880570c6e1c9c39281e307d210cc2a48d4f1abe2be42878e92861b106c53341b1815e153c18680af00ae1bec31b85650ae61c9c0ee87130a961d442a085eb036211f424180ef08d6126c6928d81176e29f4539449b80ae191c38c81d70e26152c24d8d0507624b8c925449b80ae152c24b85d3087629a2235ca771b8e125c6c241b1815e015c37d87510e9e0c3431b87270e4626cc24085730aca17ac2a080570c6e191c38c854903ba075c389854b066e1ba421d85730aca17ac02b86370c8e152c23581b10a1e39ac22a8ec91b0906c62a58b29151e06c4582446b8c6e4a9c7148e9309863a2a21dc40b1d2a3a3495384c31c550cde19d854b1b6636c46d78d191aea2c642e9835b05f2398a186c0af00ae1bec31b85650e4e1c8c392871903ae078c1f489b30902299c2a791bd0e9e1d442a093bf1a360b0c69b8d5519ee591c97442c380ae299c68d840b2c8e0cda0f1c855090505b602b85951a3502be0f180af00ae191c38e87190a921c4c2a58dad0a7e35d46d9816d1b5e174c24984970dc63534534888f1fb64de443d8b191b6213f41ae869c82db078c05780570a9605b41618a6882db015c302847b0a9602bc0f185491b5a15045d68d750a7e27b407d80bf1c320c3431a86370c66587c0f981ed1baa14f471a93c302da10ea186c60508f6199428d8e3503d6488434c848107d604a20f1c30d08d612c428b84fd015e078a235c4b10a2e145402b830d015e15246a7853f0936299c24b8d510c0a11aa258c55503d207ac31184b124fa0c340578b8719ee193c69b44b180ae) (q (ReplayFast.packedGroup 6 0x3efa0a8c23902a1224e30693ca8e331c647da8f8708aa3e8a443c35106ba041242ad6272a26301241fc64318b920ee210931a906706dc924482f92fe25f4014482591a6234401447cb8f96553458547cb869e0d6c55c4789894e4dd23b3c20726311ce61dd84a915a118c609086308e3b1c7494f905a8e3b113422b90488e331c6422b845b22f51c6689c845922491c4e389845708b645da389d13508b24482384c73122520cc237dc5b9088d1b4610395e28d47115c2288e788c4715dc2b485f28bbf177c7b48f6f08923db22efc5df21b2113486b45df88ae567a269c45700720f2c99280c6896705ac1b8c1b503f5090e2a0820d0aaa1c9412183710bbe1ca439c93870c3215142598169021e05642f880770c460d9c26946238da21a8c3118d03160635dc6be86e9840e4b9a351c6a31a16325c6868d0915c20d242ea864b0a1e5412351c6a31b1a36245858d8f040e1b562ea92e68d4757541d687e710ba1a8c5848b0d0c964db2368cbed182a303c55093b10d47143c95644b3a7f613dc27c8069096604c4ac2818e8d2f08847dd90cf05b63fba334c58d21b9196e2c285892319177e98d87ff083a1594a7744bf88ae116c8324371a70e15142f88370893712fc2658fa8887700dc114876701890dc62ef91870876083430c824306e2177c32d885b083a02140879103041a1554392861906d20d9c24d81f501da32d45a7449b841a18641b3836907120b5410685410aaa1ca4aec95f7077a1c9c9c386190a8a0a9c205818f03f60c7415088052bfe31042b0856d0462199424d465b883a196c8b9913108ae043c7d6465b821e17ae909845908aa3e022efc20d270e18642a285530bd6177a327c359296118d659783571a61177e10683710876107430c8553021e45dc89a84571f61134e4458b6686e310ec121820d0aaa1ca439387250e724e1c2a086190a8a209c04284230d320eec89985950b02158c2b28569031e110425a810f06e214a442d910306d20b548c3849ba2e2188c26986350bbe3e9424d8fae8bbf00dc14485de8c6b41c424d90688c4752a460745298a523f2c8a884531f3914a68b98fad089a45821b8c10b0aa617ac0fd8371066a0da41c486230a5218d4280850f165118d66d98509164114a631a85290a12193c57245299b5e36b46c884890a51193e56c8b1b2b7e2c3a324c42f112518d6280850f0c962c8ca988b108c47154c2f595dd0c4618d4324938d25c60eb2324cdc90a062cca1b8c2a70aa617acaf08697111657748cb80b704c60a5c139832d0562188c31a837106ae2cca1b8d33506e118d6674850315b50dc633483708c47365c6de8db72b7e33922f5c6230bd618ac6108509154918ae2eb85db1b75188e9b18c350bb637422f5c5010a1e2ca42ed8aa68aa7154c2f58d830a062c2a2f5c5010a1e2c122a9cb031aea14246bd44d3a2b2126c8b144b3821607ea21dc10f087512c62bb85690bd512a62ba85670bd5126e65284a718f910ee121820d0aaa1c9c2a0843b100a126ca4b844289374e1c07784831d6a0a84153443ba70e15142f8931b041a155439487270a82186491a8ad11fea4c6c21d84b702164d9221dc1cd087617c4258849b181a304c35184a8896335d46bd8d791ad21414254c48d22e1126e0fc849b1b0e36346b78d81094e142c1ef9142893717546c28d8f1ae6558c27f940c887717c469b8bfd1a7a35042ea81f888170874a514243841a155439393870a8218642a2800d001e00440698087008e010c022846b01da17c41219491096e102c9ab844315a2216c24d83691f5641b42f884a905f210ea254cd3717fa0a240fc449ba20a40847b9904108f30a245fe4243841a155439285410c32151403b847909f213cca7793390c6e090a23cc20d0aaa1c9c39285410c32151403b8479235a58aca939473054215ac2b6827f097619949ad91bd04870d9c1214479888e20142b982a1097646f4337446ba70e0a9a21dd14d1f8632946bd8d031db62c0a205c3f707f648d42b5844687e34ce465a8cd8848705a4121888b0a2e4e0a121c5f103d22d9c121861907e2441c7bc9047221a0a24a97424382b213f4274902104850fc60f481590c320fc481084ef1f8635ec6818b030a2252d21f8c6d51a6d0d961d487510c0e1cda19bc683065d0afe15f832a85873d54857905105063e1211fc053042b16648d141f983f2404c89884c722f907e67f684cd098644aa0f1c21501361d4a0f0c0171075077608d84c90c5a12ba0ccc1990269075e106925482f71e24372416d907e20ca057c3a90c1e1cda02bc54d00ae02bc2a4816d0a96366c28a8d4709fa145c6d18dd31625015e0b680af00ae191c38c854d03ba075c389854b0a8214fc0f18a6703c2145c6a28e0b1fea05ea0f0c0570a961c4c0eb81dd0a9a1c6432380af02da150429f81e309fa07845c28a8b1ba62ea20f0c16d0a8214fc0fc80570a961c4c0eb81dd0a9a1c6438e8647015e078c53384fd081650f40f08b0f162e2c54571888708f20cd48e58ac883c3015c29f854b0e2607840eb81dd0a9a1c6438e8647015e05b42a081e3047e1b446a195772a220d6c219423f9b3236ac68b835b047d07e602b854b0e26075c0ee854d0e3202bc21d41e38a2a0cda0b6c3650a8202bc2a6854b02da11ac5d1416d80ae07e42ca83650ffe003c057816d0aaa) (ReplayFast.packedGroup 6 0x24642be8f212132096412b82fb20d9246679095c1077a0f0462e89a705ce402448c893706be038c46789b5040e578c4d24937ab8224641de83bf21e2439c5b58fe9090a477c4cf491984b641b217dc2fb13491f361dd912e85cf57041dd894d126e0b9c48c904c82ab009c00a815485cf570449b894f12c2253417395c106a2233a173c3c1126e41a417384c513490b9e49b83c120d22534071897b05ce1f344bf87e9115a48cc9c389b092ff01ec467497b898e26924b0cecf129f57044a689198446246249bc567002a466a48ac5fb0bf224fc24289bc91e30eec1df83c1222e13148ac48cda02a131c8bf484392ba317450242ad877a0efcad440e3855a038c4cb8027002a0ef41df83c10e9614fc4bf898d108625ec9bc8515130a56a42a288cd029e26244c1907b11e1210e07189970a7e2634156897f077a0efc1ff95a9130626142178914855b117442182ac915313f4807484381c6265c2a18843130520462f98ad081c7253c40888f10a82263436e897f12c2263c25485d31326263c39e845d126e0eec1de83bf15a256a405c80e31151264e254898f12fe0efc8aa898292c32044478898512fe15044c6820d0dba15e42b383bf0782150c4c1842f122a53dc71a898913261994253864b22b9253e40888f10a82263410681d112fe26144a78543130610bc6478915108253dc71a8835119a26243c48992929f2044478898512fe15044c686dd077a0efc1e0898f0952174c8aa8983149656a44c488a9094e125c8b648118dba25fc64884a90a862044454894f13263f6caac8ce8929f1b7464884a90a86260c218898507820efc3c0896108ba24dc2ff854d129e4e3a674c9850346009c1dd80151fb625ec466814f2a8920461e083bf0dba32442548543130610c43c0896108ba24dc073897f040202fc2458810992325fc0d183bb077e20bea9b8ad08a870ef41df8cba88bb33a42a1839519d2150c4cb845d131e12144c188f1004e00740118015077e0f043c0898d192220ba22ec2a308b933a62a188f1090a260c22e8027002a0efc1e0874b12fe14fc4c6842f130a24549bc8515119a053c4c4813d20dd24564bf83bb077e25ecaac92ea8a87117415189150a86265c4c784851306159c2ba85ed077e0f046748781131a25fc2ea83bf22a933a648a8997131e1cf42fc896112fe1224a20886110ba33a22a1c45d077e150c4c68915090a260c151898f1a9e25fc2eb91549a9f159c2ba85ee9a930c7c1284d458bde2b424b2c3bf078225943c089aa9a6331744a94d2587760efc5684d23a462510239cc3bf0e7133a62ea938c96b349ccae048eb91d63174481445d890a260c45483bf078225fc245845d12c21e044c6842f19d234945ac4ce98046005406c4b59877e3e3a22ec8a9090a260c4bf8843132e33a422e4843915225fc2458d2288bb12144c1848b01ca117447880bf10232d64698445d890a260c2458541131a10bc96c88431022117448a4d31817e4b024a7c3bd078219e433b894f18ba2622692c0c11229348e4bf88a9004600541df85450a7e23c406b898d017e4da268dc6810a2e4fea674c2051199121630883bd077e03e42424cdd83d60a82663c3bd077e18142424cc386b6578a65dc60508f932e615e833692af255c62e89ee996f18fc25a4cab8a321e9a652c35d06b22bba37fc6ff0dea1cda64dd621093d325e7ee90dd098e43fa644c2bd06d131f62d1868d2795315e37b93989883447c8ba84d1200130be8928c1fa00e131c8b74c138b461a049e54c0d8a5e1b6a602c6052a191a5e7dd86969777083c30c4bb98b1e1aca594c3bd07da4ff45944bb78b6a16dc39b4bb58d1a54e25d5c6370cd904ce553813323792ea622790ee974f1d3c93e4ba58e621c9c35d4ba39d823c1c82746578cae19742bf4b89a36243425bdd62116ad2dde24d8fa5098a3eba0aac1cd02a92dbe2d1868107f92d5e22b803907951c4e3898fb10e262d5c7cf4b4f88aa2d3a5b1c039264d2d5e3899560969f112c88c4b298d0213da183cfeb099e44da17dc2fb16520c1c17e9103099a3f72594c4cb09a24042183d019099a462217dc2fb060e2ca2074c0ef01d21112594d1030996442a592c58922152c8e31782ba962f43e422b8f7496272c4c22484511f392c4e8a884571f2520a626188288aaf00e404d80c90ec61dac3da87fd04de155c1e54b118a120574a7a94e895f319bc1504af79fb60222566c6052b5501e61ea807907a52b263a7851726f128f624b9390943b28f403f8081143928f651e807b153d2a9e346947a8d2f1a5c8294a8f87d2209a4d9d10d13663de2545c6d7070d2a0ea7e8a3c94fb1704299844694f702d42e2827c94f318ec25d4a778a66486a53ac2e5196129ce22c90d094e318dc536c52d097529ae28086a08a0b19dc28286a094d30d0497e42418f8a084c31781190f421d4c120943494cb19041694a6181860db252fc62d02364eb252cc29d240d294e27883fc94770de41694a37841e02ac91a87270e6a1834a6893789457175cae94a2799922cba506c7410fd21fac43d88652b361a823cbc3a102b61e5a505c73f03120db2503c20901ca4ac4a1f49ed8d0e0cc419982c106d127a639e95ba93c30934125856b28a126ce14390aa935309e4056c0ad2b11240634186ba91f714bc25a48d39e56131c7b448979d86)))) (q (q (ReplayFast.packedGroup 6 0x2fc40889f31efe3e442248f9a90230ef41df83c114951ce639c85670aea0eec1df8d448fc3114489247dd87760f044c947398046005406e85450bf6156c2bc856707760efc33284a90e72192c2e99169227211248bd47398af2159c33285fb08ba008c00a83bd077e0f044bb87810a8e284439c81cb0fba27acad480d88fbb0efc1e0842f0912455c7fb84c9229d17ee492855b01c61d0c2fd89f707820efc22e896d0f0227c4371838d11fd1b8e0c48a608bf7038c22e896d1206156c39d86e30fba17ec2a189db0fc222dc24580e525c224923f0c39d0a86276c1e083bf0f0227c436185490546250c2ff92848bf723fc36e85fa8fbb1b7448446e38bb6249222ec7dd08ba20bc2b3857507760efc0e788108bf7073c39c445d8ab6117439d86c50af2159c3ee8665073e13fc1de83c1123a15044e089c90c9615242fd8c5d138a19dc253889b22fe20f43f1854f1112255442786e3139e17dc2e486288bf7270422e855b09fe254c33c873b131e0d24a95887910ba548a22ec7dd077a0f0422e8c5d140a156c4fb85fb1422226c2538841106a4dd447345fb8fba25242a0890a88bb1f744a4890b0a821f744ae8949121627dc2ad8a1112ea11744a585fb031a15244bf8843073e13fc390884f0fc220dc1ba815f04ca28142be851511ce05444dc445d890a11744f58343132e1f941d7820711cd265e41e92d913ad25fe1df83c10d7e1b1c6ff8a108bf717fc2fd89eb0a86285a4bac74301c5255e2a689969293068c48ec7dd06d60e5248ac515140924260d1882e91d7172456847dd8a7e1f72424c2072b591f764ba818d0d8e156c42488eb139e150c4de8909127e247413287dd06e924262a288f908ba0a8c3a188b112fe247221ac743113610d442348eb8a8a0eec1df8956909315144ba855b077a0efc3a088eb120621242fb85f908fa276a481c55b077a0f04484484993821b1c2a4839f00460eec00a83bd077e213c426937b0fc6217c4ed8ac1090a56a44a188b701ae212451e48eb8ab61d042a289750d8e15241cf83bd077e0f0448a88f911d62524427937b0fc623f444d8a4b120525261de83bf0bee17e423e88fc922b18542a289750ab6159c2ba83bb077e252422e95371a8a24524c9cf7d19223e6a48ac741031a1b1c2a4839f004e00740118015077a0efc1e08915127e25543f1889b138a3174525882512a626f40ff954692ab1d041de83c1122a213c33b86791a6227124a4c55b0e8215144ba818d00460eec00a83bf12aa035c4a48203004e00740118015116226d44c94955804e0074011801512aa4b2c3f68793251a26d609e882492ab0ef41df95a9040625d42ad89b5017250dc3c5878d107a1f9c96c889b01460d0c4aa49b587760efc4a4497587760efc2a289c912af54dc4a4c70b15a1057e253815e921319dc33c8956917f401c2628fe48ab7156c4e94711877a0efc1e08ff91ffe11947f9455b9426150c4f389f50af2159c1df83c10ab64e1c45f83c5136a145450087110a8215145078665085e129c8a7915d08ae238e2688f9103963fe2388ca130ab64e1c4fa88bf078a26d428a8a0111c6150c4f38027002a0efc1e08909029e04f4388853f20ea283a388c9f5117e0f144da88e3121207fc2ad83bf0782151c3c08975030e1c4245fc8bf141e14fc2a0882e8e23284c2a189e70546252407383a3270e15344fa851511c6280463f8710917f284c2ad93870a86279c4fa83bb077e0f042179113222a56642538b6a8ab7284c2a189e7117e122c0118015077e0f046478b13229e10bc2288a0f0ab63e6a647ca130a86279c45f848b00460eec00a83bf222610bc50785411212035c05f8f7c9627284c4fa8579004e159c00a83c5098a131c4da84250a2a28042538a0f0a7e15043328a19829e401a509c9f50af2008c1dd8015077e0f0450989d3162628642a28909191e22fc06b8497017e2b447cd8f7d27de32462628fa2991f2c4c50c853f141e1d2c4e98a1313ea0eec1de83bf078256a49bc89e7091210bc889914f078a129c4da8b6b8a2a2802589c9d3142627d42bc856707760ef41df83c10dba174c33284a9162656a44f3848922f6448c262916c962715e42b386dd0cca0f044fa84a90776274c50985d323161ce40118015117e035c24b854103964c32524c5d525d127ee2e492e890870ef41e08677108527be047944e93bf152c2a489fa905f159c2ba83bb077e17cc417400b813a002a4aac3bd0782255462e89de908719e442148eb877a0f0433b867911d5265e2ff8a48931b1cfc08148d987be3f1a310c7450c4113fe4c6899713de233c27f88d893df140c28389a4932f2c4c4cb84fd16d510961dd83bd270e10924c6c98d13de13f42bc85670aea15bc46d850f0a1a28044d38b6b9fb62d62589c5090a0223624cbc9f50a06238a4c9d3cf282910969398424931f009c00e8023002a20924c6c4fd27f61c941de83c1298613d24c4d04721560a0c7bc49858e7e0eb24c1c6c30e7e1b9a4bfc0bd06d925ee151808c92c32ddc7c04155860a05524a7c2e7003a0eec00a83bd23c124de341832c901310042328b571012376248cd171080245223bac211006e02743ba457d8afa0ffc173801d002a023a3e6cb1328aa445c2268f808afb008c013801d002a245c17dc3bb077a108a173c3bb077a49443e682e72b82) (ReplayFast.packedGroup 6 0x35c35780e309fe005400e80fb011a055406b802707760f041048d1b119e269c4d28ca9030219ec75c877f029e20c42a0815f1355148600a801d01f602342a1448580ee2084242801d004615bc12883bd0a4226c44a882a3127608e4845802312a226c4151893b04720ef4a35899f077e57c2290c0770a8512164088839119d10163a686b285f7129c388402381ae121400a835f01c60ef41e08c5d02aa13fc00e82fb011e0b9c3578739040e008c4fe89b102ba020477e4023802a007404783bb077a008ca27894c8047159c00a919b01c60eec1de840528d60a8c2ad944f004615d413e8fe9040e0554013801d002a0efc1e089a7122e24ec4cf95f902ba088c13283ab12ca1fb49ee906b0a4241722adc20702aa13fc2a189a702ba3bf2202c0e3040e159c00a919b02aa13fc1dd83bd0ab61fa43c18811030205fc0ae89a7080a0b94793455b81c6081c2ad4739802a007417d808f07760ef4a2788ce8dcf1fac1d542fb81ae146c17d455b82aa0eaa242c0d70bf6121428d88e102aa00741dd8015077a26c404780810e71121607187e101ae1f740708fe9090a49cc1de83c118ba156c373882f010220e603f88a2905f05541dd83bd0e731ce477746e7919e269c0ae86e68fbb49cc1de83c118ba05542bc85670aea15bc0ac81f5198e156c37388db1146235c467807f0fb91b9e10386e71023020403d88ac8dcf055427f83bb077a0efc7778ef11de606043c287710dce267c232920111591f862fd80d70a36005400e808f20120a8c7f48edc8fbb0f7c77847399de21b9e2008ef48bf713fc4a7457d8cf6057a0aac15507fe153600e83bb002a0ef44f741558a9a0554467855b87760ef493984268a9b055406b8fdb119d150e1dd83bd289d11b68048edc88cf3f6c06b445d88ca41721c6c7472b8d080674e8e3a82ab0d5c07140e18d060cc206bc0d7004e00740118015104a0ef41e080e118ba055406b845d0ab613fc4b489c10e72254c1c6815b069223e40ff813d03124adc0be40e182aa035c2a2846701c226f406b88f91382009c00e8023002a20940a7813d0e2103860aa873901ae151447c818908ce271429f89df0ab6009c00e8023002a0ef41df84852b5211fc49f88b101c20e8c100882502ba20e2233c0d70afa27020aac15501ae275a0aac1550d861ce20aac5790ace199423385430ab6192c74387dd0bf61f84236873b0a9a035c1de83c10dce222442686791a6205523f0c3bd22811ce606b845d077e0f044b48781139117ee06b83bd077e0f040aa8a4b137905562a180d70ab605542a184670af2159c33280d7078245bc2bec5fb2321119e233854381ae2702233c5fb0afa015c2bc85670cca035c2ad84ff077a0efc1e089d713921cec32586c30a86129c4e28c5d1496254c4de898f074219e41a4846710ed150e02b80d70ab60ef41df83c1228e3a3c23289bd0a86292c4e789c5131e255441b93748bf7035c22e83bf078217ea2bec5790ace199406b855b07760efc2be8155223915f606b845d077e0f042be85fb8f0225a22bec5790ace19941e083bf0afa45741de913d080213fc8b180d71392266c2538515138915f606b855b02ab192c4eb40d788ba156c2bc80270ace0eec00a83bd077e0f042fd80d702aa150c3f086650e721e042a0897712d6192c88884490afa131c0a78ffc8e7317ec06b81550af2159c3f086650ea2150c2ad83bf0782151c93e8811105e115c420915d0e723e62420c3bf07821314471482f87760efc1e09115223a192c4f58a11090e129c48a89b890231f842fd80d702aa15e42b386650a86156c2ba83bb0892112c408864b0be644e23f0c1550bf615e41dd83bf07821f844208457105e24c47c893ef098a3e62420c1550a8a008c1dd8015077e210406e893090830efc1dd87e1078244542a285fb0af2009c00a93ef223a13240a78fe28fc305542a285fb0af2009c1dd8015077e0f04224844d105e24c47bf93ef1f0e13240a78f2c8e73131c0e58ffc82ab1ce42fd83bb077e0f04889914f0fc2131c8ab81551fed1f861dd83bf0782444c262914e8fbb0efc8ab47398bf611742ad8579004e159c1dd8015077e0f0439c87810a7e150433289770c9644948b784c714311ce606b85430bf6156c2bc85670e721994408864b0fba0eec1e08547039630ba3eec3bb0fc21f72408ca11085e27aa39cc5fb0af215144178d2510224fbc21789050e7224aa417c5452a6d204606b85430a8a23f42fd85791a4a4fbc490873981861f7234ec67906861a722bec3bf07824574224916e81af035c1e083bf08ba1ce44b887810bf6156c2bc8567077615f44f985450cca285c254864b230a45bc22a912c8afb1ce42be881113c515f606b873907820efc22e89710f0228242fd84ff0af2159c217857d13e620bc2a288f10cca458a417c42f07760efc28a9557136115f606b85fb0e720f041df855b0af2159c1dd91150a8a453c3328a1709521154325916881af008c00a80dd0e720f041df845d12e21e0450480d713c610bc48385fb09fe0eec41780c30afa21044f9911508ae453a420c907004e0eec00a8515029e2384aaf89b0905f1ce41e083bf08ba25c43c08a0901ae278c21785fb0af20eec1de8f911ef62b4426293ef1f19035e39c83c1077e11744b88781055a241c01183bb002a0efc1e080d71176)) (q (ReplayFast.packedGroup 6 0x874815446b843e086c553846b06c2004c00d821b04323b74044810f1162023c10f8aa701760a4415388b51116410a235c21b01760a4400d8219002622f42f78edd08d6022245ec21b0036086400988bd1dba145404748bd8436087c553851706cd17be10d821f154e02ec14882f90bde0a9a453c81b093d17be3d38366886717bc45b88a7021e10ca45dcaa706cd10ce2a286230026006c047857b043215a410e86650ffe1c4c46889d112fa275442d89bf0a1e1cec103864b086626245a895e30d860d9c2a0841f29e635fa45cce4703f522de453801b00262bdc04748b58d02146475948b18436087445888b384aa3d4c1419078916308747ba88af8506429a456c6250c4e22ae0f9873691532a9cad848a78bde151410c821b043a073c76286231f81228e39f938c9013161440448a18922281a44fce472c3d14163a08504912b0394957487985361baa162c197058921de1af8cb89087168c52948418c7e23ea41cc12f147517862c685e0857f058415f482f8a2e28b2410c67d2b01204602b8e848fc3015c72f47dd80ae38e23e7c0571c191f0600a82910176421239cd4bb2c1d1c461e18efe8ddb582c41346eb8b7e5642373c34d2aa91b461ad94b48d5718dc721467b86924d62310c203268d17ee1a087ce819f1d0c06745ef8a8a00542bd85690aee15c400985410c46246c0e787ff0f1e2b422bcc6bf0d861b14ab945498a9615244fc457592c63f6c4b9456f81760a4415245678cee569a2adc57b0ad215dc2b888c48aa758741c84543a50203fa16cd033207a0b647de4521ab964af4919440b80b60e421e2c20706ae008a00ec2090e8a0072161c2092b5902ee1e285210436087405d82c30816181c15081eb0a86006c10c821b00260224b0245438ea2155427e8543116626041048495133a53dc71a89dd11aa276466189e48a871d442aa84fd0916121c45388ab29ee38d445c88a1116a22f41038cc28963086410d84a99d963aba205c2c30a4215dc2b485ef1f9e0084222801311290b0e2bb8521004211142b482a301da102c2f782c32bae043c2a284a9096224b42ed8a148963175c2e989328953086410d8fc085871c9c2bb85690bde083c9bc811510762b4205dc3c50a4226ec05d82a301da102c39384a9139a25f4012801b0042004c9bc84b109fa12344cc8fdb0a2a274442d8825137e1b444e140bb878a02ec7e782c3133222bc00d8219043a004c2a1897b123601fc74e8e3b0a8a188a2a1c8af0a4226ec4cc848f09610b0e45785211376266424788f52b660b0c258c2190ad215dc10e85ef18ea246a161c52113762664247801b002625ec48d807f017a3aaa05dc8af078a086c10e80bb0586273430382a103d6150a161c8f5078a14844dd849101ca246c05e8eb712f902ee4578521137615a4009820d0a8215144e389d5137e1ffc2a189cd096217e424880bb0a361cf410c821d1f9e246c2ea944105862d4443084cb10ba4b4a2a6c3572bcd02ee2a2820d0a8612c44e689bf13aa02ec4e8864b0a4226ec248917b0baa246a2a1c9bf004a006c01080131c6a53dc4be885b104a27442a989c30412578a290c0f90c22102a0b6c16d11350f1615383c50953073caeb43c5878a1c2c31143c5927a243410c8569043a004c254893923460b0c1e289408953231c25484fd09ff4e1c15244a9926a081c4868219043a2d4428a851b128225146618946892f081403d81788117067c04544858c160a82233c7430205109620286b90d060d821e0c6ed0e1a1baa1dfc3df102a20c4239871b28fd0b161628386877b00543a68fe6877757b4a1894e885f70a5c15342e78d4a1aac39b42b5a3ae0f2a156c6070e110a5639887270d65057e33f85a882ab3f0c44f88a91199035e39f91e50759022e10f821d0db20e1a013ca1b0755008e3a29244803b489cad640158bf6035c28d854d0bf6035c4d28015003a023c0aa83bb0782008c77c8f1d1e061abc2628f2680472694045894d0e72005400e808f02aa0ef41df8811041e0ab44cf802321e643a423290f8804740242fd80230c2a035c013801d077615bc00a83c10d5e0d7c153825101da30ec8e3811482a70ad431040e38b120f32045c0d709fe022c28d8fdb24e60b9a045c01d002a1094071808b002a009c16a815305f6150c467815f1349038e00a8425003a0a54071442581ae13fc00e801505ce2eec04542fb81ae13fc00e801505f60b9c5dd8b5901150bee212802301ae0bec28d88ad092e266a17dc42501c70ef41df95a905aa035c01380151a36146c4d388cf133e26940a980e302820bec4d5442580460ef41df8493091a1094ad489bc884b0ffc00e83bb002a0ef4045944e82bf05040aa80d707760f047ff8fd90d5e22fa071c2d5004618542bc80270ace005429f8153119e26944dc866d0952266c0a085d32035023612896048047038c01180d70a361092011c0e3011a008c2a6815e852b023c2a1415f82aa035c1de8951115a51ac151899f1276039c2ff8239052a1f043e893771a36269a071c15f1362023445d802312b612140aa80d709fe23840ad80e3040e060468d82ad0efe27f44f188312901057e04684671175023607d9273104203ec00e8023002a02340af854312a111b63b886e682bf005400e80fb011a1214011856f04a2148423684ff002a007407d808d05ce) (q (ReplayFast.packedGroup 6 0x252e088810903f525262ca8baa928f495c9f54945873252e41844943825605aa4a0ccc92772289a484c289121124fe9f581e30ec524f632082ce927324e449e8f8b050642ca49ec28505123d5a29cc539115524eeabc83ae85c3027448442d792760b8416b8fd092773f6416d90c692733cf482b8287204524d60cd8197005113c627893148807100c8b84933a8ae560a498c161026924be2bd8114925b082c9ad42c380f608141ab922d058524ae99e92cf255124a63e082a0924f0a5c53d492583e2483c8ca86090905248e2c492a092430b7ca37491f89a2211492180e2923b03e4917469f86ba1a7a48dc917180e2ff42e98c0a922f529c69e85db1ac9245634085190d7504ce3468169223604cc014857b033607ea489c7310b4648d41fc49118e765482487c2032c321882486d1ad262d242e46183f88bc71d3c28b85e29213475401b93bc920f03f422b875e91fb162447e490585ea0e62481c05324f119ae2b6866a91ff003490348fd85be4a6a47dd1c50fe61f1408c862f28de16248e2852b0ff20d249f6480389b2239c40193a291f30d441a58ade91e3003412848ef812a00a2476c03d028e490c1e448e789b20f9a472c58b05ba3bb2295d1c5007a37e226dc2a1054911be1d587e90fda20d43f181e509b611bc29547cb8f96342c570835518c1238e4fd862891c30e943a586cf0cad237e1ea83d3001a15841fc452186b2148246dd44b1c7d1c7e17c871e8b67189c2d948d780824c7246ac6610cb20352256c11b098e12b2003c00702c613d2467c4fd24a923361fd944e91970b947e646b78d021ada464c5092a29231e4398628918b174c76c48c380e25162449d07f246a224cad48727083e4de2449c0ef20fe48d4449847e918317e496648bf81ee00a2342c73f0bb6537a0a2ccb5235a58ba003c4f326721a1416740018002001c0a241b39e4644c42079172814f029c0d948b78e7a174c99e48b58e621c9c35a48b182820d34281815d29da0eaa32bc59f299905b60b6857c802b005432b48a5802a29ba0cec0150339064600a8190831f00540c747cf802a581a3c7c0152c2d199e00a92028beb0054adb457f802a517a2bdc015270115de00a93708adf00548fc455b802a496227fc015263d11ae00a9290887700549414433802a48920e9c0152419037e00a80de835700548cb414d802a17d2014c0150051035600a857e8117530497183c0806b026c141843a804b02ec14882a5004a0e8c2bd85690aee15c401a8345118900d61d180d5029a03ec01a80251c8e02ec14882a7122610cc3e788e90e92016c10183ab0fd21f943e887bf26ee476c493891f28d6589404586cd0e6e139c9c3408b802a15ec2b485770ae21e3a01ac0bb07120e2c04588e9126624a4489820328da282c97381890fda1f943c987e30f7e06ac90c91db006a38420a6c025074602ec148890f06720a944898433072223a4045820312520eac0e987ec804b03541d1821f0036086c0098911029a243c235893711860d4401288a5011213fa0a6c3a30436087c4888aa7124e02ec148855b0bde24bc0a682a489ff01ec76b414d87460d74284843311d2244c0ff95e312450356333814d01aa02ec11c83a3043e086c2ad856f122213fc48985ef09620cac49781592b8601dc3684825974a207a3e7c4330729199e05d8291054d17be10f821b06be24da2bac3b316ae00e495c414d817608e41d1821f0036086410d8013122211ac49b802501123b72012c4330746230c443890f004a004c0a688e902763f720e9c7930c42248a06ac0bb04720e8c48885ef08d60e8c487821b043e15ec00d82190ad200840098937118615d404488a501aa502403d85450cce074a2f7c0bb052213fc15285758432086c0878edc89ff0e8c10d821f017608e44888aa7124e230c148833506be0a9c1528913125e12c41038566896313f49c343a381760a441d184ff054d11ae2ba88b706d10e8e23580bb052217bc15382a5086615d425887cf07460e543eec7490a93016c93f43a381760a441528013003610cc2ba802500420dac1c5808b0a920e8c3ee88e50bb620923e7c21b043a08642bcd5f91dcd15d600a80bb05220a9c2bd856906c20da41c883990d0647b435e44b181760a4415284330042004c06e80bb04ca0a442f782a5086613f4235801b0432086c0098579050a0a0c3ee8ecb0962023c1ff87cf0aea0e2c04583a28af317bc05d826505220a94219846b0432086c10e857909623b147e088b10716188a458c8ed0186259a3eec8c91182232c1c5808b0406239497388de8af302ec1328291054a10cc27e801b0432004c03b808f07fe1f742ba838b01160e8c46088e511be232c1018a0b050e4b9a1d1c0bb05220a9415380130036023c20f946b00ee10cc19a84fd0746087c10d88b10d220d9c2bc815902ba0ccc4ee8a03130e27e433885ff0e7e4bcc4c2457981760e8c45a88bd0cee26544c588ef130215e439d818903fe255a458c0130036023c03b833509fa22c445e8af7132122f61038efc916b280ca6c89869163056c0ae89ff06be25622bac96f1192257c0ae86d10ae917be00d82190436004c76e8089021e22c482180130036086c10c8edd011e02ec2f78265116a2bdc44548b581760a4410f821b0ae2087449b832b2a9207bc395838712e60d7446445ef8432) (ReplayFast.packedGroup 6 0x31ae14282891eb92d665ac91fe90130a8c3a886290c0251ac02d91ff1a9e4e1c2a2853f1076514c56888091fb6331c6798c6b170634dc4878d3a90132b448ff836910b620241448f7499231ad49d086ba9013216c4048c909a9f0ffc6a782850512526c7ae4d4f9a9e283a3afc42700ba35646df91fb0b02158c8bb913522121d7c224920522c936fe839825b221136c685c828520c536a6225849e9b4f07bc50b80d11b47034c69849f985de27e26b9c1b906f20e52204ca4308120a146b9906288133b9c20490b89b33418c6cc905c9b4331fc9a84127824e4eea6cec2f113f133a69e38ce89b3724d41ca4d9988b232a26cad1ff29560ed47bb90df21f6420c854803916ae018417783010fe6078c86581191fbd364e07d8ad110b63644a5590ea9b2352ac87d90f51002420a6c4d4132376003c47fc563088916be117919f0ac223fa113c22714f635c2113d1ff15a2216c11382f51ed5089ea158561148a16048ff93951b120b54a5582ef06024354876907d21c643147eb83b300722d5c2d7809d044d3626568885b295643926c3d1ff066a2d665ac888a91f70b543898f831f6652ac17783011eea3cd426888fa9aff15842b686649adf3d4c4008f94914f3ac47d891350e2629ec5ab88a722c935b66b78d5907fe41cca1580450ac229146b64d6f9ade513c6bbd13320c641546b9c4091da135be6b791331a9f353c62b4d6f941e50ac2b08a451add35c67c48287216135be02283ff1adb52ac8df8d6b911640826acd177229610247924d5785123e7c75784091f11353e1ff949904fa158c1ec4d49ac1a0da2405cee308ca3b8224fc465093e202c7694d4586ba0d5c5bf4d3183560d9a400d40508ca20023afc75f1a4b0d741ab8cfc9a370e641ca82e9142133a6a4c81ab13a9334666c851c999308e46514cc795a25842661d0df1ed20a1c8504cb9a14a3dbc14390fa856b3b7c77d82871d45089e12087f2844b08941138289056a095c7a88f4d1e9632e47a742b59d4a3aac7548e9f056a3a9a65cc46512bd32a62328dd91016127a64dcf492a1d202679c9039207640dc4049044992340f47b7828921f5323e144906c98ff096c7588c579e8a0a1c8154c3b9c7e0a0c7274c2f8d1a05a419882eb154d2ee61fa83f70ac24f5a501c2ef142126a64d483a713fa0df45014bab864207ea1c2c3a702d21a340fd83850e6d26a61d3827b1352170c5004b6b9dba236c5b5427984f20df44854b6ba4d209325acc2ef2a912d4617782f5065d2c4e0b4868d057a0cca560c245005109e613d82790ad655b2537c5e70bd2037c4f14a618dee16dc2f94a5d8e9a1bdc2f486b114310a4e62282931a1d296ea07932a91af0e54ac383988387010491481c2816302c4a4141c38386235a295c4d10a55285e1cc8a17072926ee4dd89b906360e1a4f6c33313da1cac23589f893631d0435046d3870e1b4c4d840a78092029a529c2bd0729292e1c3840a947b02a4a5793a494770ba417b813493730e9439b91f5137106ce0d98a3b1e0a103478c4a3b8822104c89145c78e56171a519d1d3135128b69a5897f275e4a22513d32b00bd28663c786b2942f0ba41c34a158be6387c2dc80b6942734bc9c68cd084a74a5435a868304a50646068819093fb170c4fe45c78b8e266249ec12b1279284636c94a4941f418ca7d905491af0104a3b88d69087210c27584229413564c06e4a07832e07ec09583869317005c4c54a0592fe54744fe8a0383f62806190873693ff230c1fe49fd86fe09ea4fdc63b24c927e61c383949337266c62b83f893ef13c48e849f58ac255224f9c8c307f527c68c7824a93df1cac1bd833293d71be438149e78bce1d244f2c5e90dee278e4cc873693bf1cac1bd832e93bb0d7c46a86b493b701ac128440b88160e524ecd047205e0b7c7dc49d781a6258a4e6c9cd084d2756198833305d20da24e9c56d24c9274614a8ba511aa0d824e7c8d50d65273621585192b552726341835f0719271e3a39630938b181c14880bb07521d343c78736938749a412849c18e6e49a44cc8250937f0c7c39b4007a3de001a4dec72b177226ee2db89b98da60352344d2f70d1203524dac5911c3d2556303829101760ea42f4895493631b5c06a42c985920e1c36c84b493570ea432b921691f73e0c47d8f66934f131c2688fa8934b18ec721499f9e5a3cdc2628f328e071c0c39b499d8bb64d7a4cdc65707f12666345868701a9265e77382851da126562739126815f1d1c14880bb0d4e02bc00a45c18b821cda4c9c50f2a55264635386ad0e6d263e2dd80d49317007c0b549878e6e0e1c320868e930313ac39b44b3a6a606fc259497f86fa02c49e946b18d521ac439b497d89ce1a3a278c07109e11b262f986c901a925ee3c786b492ef030c0608a3292eb1204b17944e92e72edc37f85f292e3109c274842a92df1794568496d8d061ad2469cf2b1ebe3da47b8811911a623b24b5c593278925a62d28d4892cf25542f64965846e391c3208325176e03524b1c251031e06ac0fd495f8b0a115464d887492bb1cac39186b492b7418c827840f1da12566275832902d52006400849e92af296c52b864b14b906c62c781b0914f1fd423288a692ab1e3c2194953ac3e035235ed2070b4a1af49cc42b5856a50124a8d59301b1253e75986b90b1e1e3a4a6c18f03f5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c3a48da68403001408782a30e2204e209ac005022204241518139276a04d40388a32826b0a8c00293b5021e08740548135284615ac084931702720ff41008111146508060a6804d12e104d600282a328464ed42b5810901524c5c08882790271001609c82010e9a4884314813304021d3431486030c02488400281e3054604e465a8fc1226604d435a8225139a516a099c6030c021d341518cb5022601a460295ab010e107c48a8cab026615a45da82f906c104ce39a88d502662742100c20105d6102617a836885d7080400281e3054604e465a910911160cc419695c3056b0bbc8ff420183c60a8c09c8cb504020d9c15a82eb00d22b3470a42ebab86275215ac20106d2078c1518139196a5832100c0051d62078c1518139196a0ad419895c3000a29ec100841d15a2216c88442b5800a08ae4459108800b078c09c8409000a1d3491086290c02180c09a86b50d6608ac11283fc845714641fc8225801a504a09ac2190b2e23541174005914e570c20481e3054604e465a81350009078e3928438800b102489988a7027200140f18bb907fe089430a80fb06ce222c66182b51d7e32e42c2962310e9078e45395c308120a8c09c8cb508c648844cb8725026b0cc419982eb06d1001645395c3081244cc1518139196a241c52588fb0856139c5218139081244cc4538907149623ec21584e107fe089470e80fb06ce222c66182b51d7e1614019887528661fcc3fe876b026a18a43918749000a08bc8cf83930aca0044a0b400587660b54177830113f2202444b81a3000a002446981e311da3f2209ac225114e0ad420491331986161475f88750fee215c3fe876b28663874ae186150e5a180409a822f233e159400882cf070e102c1c9820b0dba04540748f430bb904d6396821901f60bbc180805b0afe04d4404822b11dd292e45395c308120a8c09c8cb508c64884392899714870cc46178368932f089445384092266185407d83671116330c15a8cb912bf103c4af4907844a229c70e92092b86102400694570462467c92089f90e92016c31448fb8272516c70a4225881204e41518a7b2c4a23ec483822507f9241e0068017239a08c247dc5610ad638241184225881244cc45382250a2a10aa112c2a314f6589445392090272083c11245fb847217ea453c409027201143af93d090130b54177830113f2068c4698039018d10261518139196a202476288092b86385430286010e4e1cc409c82a3043a562c00b945b2b5610244e685190d661654594440990120a8c70a81392ad6570c3988cb50811202670a8139180a1d7e20f93868e2332d476e465b8ad60ff22d0c395073215d615e838688133aec113c33119120cca112ce1d022a242c2b59292840304e41518a7b2c4a51cc2b5949a827308048a58139021e08046ac87510c520a8c300946b0c2a03ec112913323f6165c1138409283a22d43af440981f63c6478292050e22127c7884227a97e4302112c139021e08043a886290546044439a82251f81080615187510c5204e4100822d00b652fc39681cf1f8a27e2100c7510c520a8c09c94bf14861854151946b0ea218a43008139021e080439a8111044b308ca43918e840352fcaf789971b62102407d8201050a36a4902905c8403095c81541398ea218a430082a3044e0894100914b1ab2229c70e873501f62dec89991771e4a3ec489a87132136430402e802d0426026ca19865b0796241c2ba87fd204a1dac88480c7234a04e480b4201844e089470e95c30ea218a439a872d05463f042d08c23002e515cac5820108160e1c18b8c7f2211089611387510c521804a3582a30c2a089489988fb0c2a0a8ca3587510c521804113822522663874ae187350e5a20242d08c23002e515cac5820108160e1c18b8da090131854151946b0ea218a43008227044a44cc40480fb149629ec7624a4b9ada3e7c6b7893988963e52112c8a71ae2202411288a71496387439a893916f7308c107918e949738743968ad101d2565408a800f0416467c02d89f89273229c49c80fb1d5e3d4c6b782591b123dd249cc0fb050e42e46548ee720f242dc12c8d89214d08961128939114f547486d42259c3a570c39a872d01f608941008ec518fe16846119351062e515c5254225884e202453d958b15a2005c69a8c232c0a1194112905c9013513c6ab8d76844f089c40491331d620a8c3a886292b162dec404c2272296089c15187510c5244a430186010e6218544539395285616044048d911b2a0cd435a8d869b2353548bb4809a72a44a407d8a7b10122b446c98d91066a22d2453c8a7044e3ac26a7cb5708ae588a453cba3044e1d4431486010546185407d8809114e45da404c3ff2935089e3a886291012089c89989390546562c5bdd49916b310849c3422790120a8c3a886290c021cc45ac93951b7e353c1134b59901223ee82a82891f1120263a886290c020a8c4048fdb29363702404d3871076202415187510c52180c30087310c2a353c6cc91ff285616042b28dc3295647fc9ca88fb01f6371422c8b5909462dec6614dc596b232e26e1c1130c5218041518a7b2b1655aca4d801f29ee49943c083890a8d366691582a30ea218a439886011a9e44a430a80fb14f62b446b78a7b01f635b61448d989a9f353c1108d6c9adf35bc7cf4dc1a4564e546dfd4ab1169) (ReplayFast.packedGroup 6 0x500c9cc86230d6a04a4182805f0bba11bc3518438827f008409f86a9270d04fe010813f0d4a4e1a09fc519000a00843a682a329324d2ca0186252c62044c0858b5d0e661a04780883928ce0c24021813e88df39b450782831c9610047264435a75e0f06112805e85273b2c7544057801a101c46140218ae20e9c01080050b924e1c10782a30ea21c2c27e86232732500c42b84ad0b2226d453085f3087625cc96b93ab24f216e4338868d083641fc70e80112a36499476e83351376581402b8435078211bc39d8293267a284a149c88f111221ec3df952b188a0a4c1328cce88df334c68a8c4b04ca57e440543c18e7e26143f3885d267a0f044518ced0c96338221ac43508de34bc68b8cd5189a3484694842f04ca129c85a446f88de1d0c1d687e90fda1f9441a87e30f7e1f5c3af8da518b2568c677475f8ebe2154253889b26ea2b7242acc5526aa33aa3afcc5326aa339a237c39d1b7a2ccc6e48cf11b56373c103815d0d8e129c0c6846e886b363c66f8b0d1b1634346be8d85040e10d2256c0210ae20e9c10782a3000a1c2c9cc8857095a53dc213875f269a073cac1854707fa589468d8854895b00842b883a7041e0a8c002870b2732215c256884290af481c0068407231d21561cc8395057a284419593d52b85211692e934b002e0ff2421d399074e3b74903800d002e01bc203934b28ae15d61cc839513be15d2332d61f0cc915c60028571273200841b382a3049a3b72404c39523e2151a3afc20f1c3a17d683f89fe8ae3001437b874900420d9c1518b6a880f522470e44038806101c48c912e880f5424203910e887333246274021800a189c1518021272629142b08a6124d10d4e44385f506960d4c57643c7808e56d20b1c40d220500860028439010e49e421c8087010a042c08980050c4e18940b183a7004a1b7417180210b7202d405985f303f6163c9c3841f28d6430c1c2c3a70a6628041d385330e6e0c9c1c393f90ae10b8e1d386dd005206ac3fb81fa8043058c1d38439010e0214085810f0226001431386250546185400f80210dba20042dd80b11c3e27f49768385140a16042b2858f2a3612f417185df21f243741ff80fb0a8e073444b9623078d0b8e00f8005021e042c21c8085010e00840b186dd100216ec05882a313fa189c976862502260e1470f85652a36163ca8082e30a8e07341c486970be90b8e087885b03ee10e4042800502c6008436e86270546042c043880125da18940898e1f0b1e0e9c2dd8a052a020b8c12a909c85c70b8c1c4940f06110b8e17185f5820a0d741ac8ab483ef1c7479f4163887200140b181f71bfa1d7ca3541f788721d7c0b181130872001408586270c4a51ac21190c3016607dc4c5880883ef55fc29989812515058e0898439010a17d400285192732188c4458367010e042c08786270c4a03ecb12880100521fdc0fb83fd02c62026abf81fa8fef063c0cb839483ef177c9cc862307fe18543fb81f7029a04ac091880914c2163c4c4830910a920264c3873707261a3c3198308900302dc0c7819b072917d615189fd0be91fde0fd88b91cae39744008e588e5342847b48283206d1c460ae88bc8beb00143138625054649749d78a2d26961cdc421898a8873001421c83d98b220f6221cc439008617d438884ad86d20ba4454410d821a1004224913a821b400c256810d0f921deca7888448e2310e402185f519b256c236ec3a70c4e18942f389e48beb0014151949926962d7408986270c4a0d9c28c85dd28d60e8e6fe83a28bbb00149cc94732c4a16e422385f30aca163c2b882d310720e944fb91f08ae30c2450883928a331c2c0024439800a5264a8f808f00d251ac6fe83a3087233a2256cf650506427a21cc68d2b610e8e08782a306ce222c2ef902104cf313c6518d3f15e217ec67941398bea00a49b2857e826b0e940fd400583c6001409a874d0272012c9db941d0d6904e600282a3026a1d3431494bf0c061804910820102720e8c133440b8d660be45d243a3839e013420594890e5a04444a588c312160e1c1fe841b043e05a44e84267826a1d3431486030c021cb49108201000a0444084810f03c60a8c09c8cb5045607bc0dc840b06f2067c1998b6b07460d8417c89d10b3615fc27095da8457230c4e6890a844b07246ce839884031ca439a862883a70a14750413583a60da41b38135000a078c1518139196a58344ea8071159a18a439187490746369a0e9c1d307fe04d4002810f03c60a8c09c8cb504020864899822d23f6012c9db85610b0208ac4458225221108ae66c83310cce01c4055962507f9089677c82d5214e43e484090dd221616c418082ef076600cc22a88751fba43243f981190c5e09043e282670575074e00281e3054604e465a81d3001a005c00d8071044a08b42568667087208aa256d0a306cd10e607d8615054604e465a8225226600140e9801b001a078c00b86671116043c175822d276e3be417783012266437487c8fdd221643244af845511fa05cc8e2862f08c6440c3f98bb909c2208c26b84ad21fd0bae87c82799df2103c86e42258272074c03881e3054632d410089d506cd074e0028111021204e4112821923f6012c2b083f907f64884b1287290156074c06e422583c60a8c09c8cb504020d9c4ea820106ce04d4002813902d22b341fd86290ae2)) (q (ReplayFast.packedGroup 6 0x841af93870a2e0e541d28b5d0216044c7808265833e151a0b6c10b022600840b68367074e56c40b48195837a07ea0b6d3870a2e4e1c354874d187a13f40108b5d2932042c0878113295601dc19a8005004a0a8c09c84a328d605b41d3835f0726064c9ad91f509fe056418c827d088a284456885c9032a3b545e34195917a06520b6c0210e9a4e1c251946b000a0cd403b84fd0272526408782a306c20e242a0816d088623ac13244a380d230141fd81b9a73218a2099cad117f900867ed84a3026606e401084a323263f6c1b383a706d20ba4099802505461464088804d147a369c5044519872a464c1518e1d2b860e1c10787510dd618a20dcd19306ce0e9c1b480250546082c28c810901a606e451e8da703f514660f183a705463874ae1945713aa308c70a40d78d8a035a251c0210b2217cc2dc96251c3e2984a0186270c4a17240998fdb22660ffc19a82a3000a185407d836906ce0bdc17483a70e6e19c4346831f09624eac3ff8e1d1d36004450b83872a36068cb0280c5027209945f78bf917f62efc5f18bf50bfe1cecad040c59d9657e404d80c50eca206c251844d20ba099e12b908e84cb04e40ca88bd02ba2f9c6188c2b2b7e306a0cacaaf15461924554413396b20082052c207116100860528369014a0e641c98193074a082c010874d244218a430181330456109a099c0210e9a18a400280a506c248841c991930732064c1d2820b066a0a8c03b810f021604cc0fd842302b20c6427e946714f62b4408640a580420bd417c82e9014a065401282a303c6464c2158427196a099465a836713aa07d4ae181651b4e508c054856b262e0ff20cac02505461d3465592210c5208042cd8427139a15fc00b801900e212dcac58d1b032a515a09ccaa11822057408640a5804a008417a82f905d2044c0858085010e02949c3841f027108f6059802882730d9c1d3810b021e044c03b8025054604e4522831d0ad607ec51987f70a3220040144139a8d613f417a82f90b36078c1748335000a00944ea8159021a2b443a886290afe14b4a29410d954222f45f640a58e9a0d7c65582010c52166c09c857f13164a2caec4021804a0a8c3128021274e0e641c9820b032602942158427196a230c1b4820b0d521ac41b0837b066607d434b95c2814b00841c983990416189c31280250546043c0858085010e0da49ad836106320b8c4d496311422200431380252732430c4de841f28d500861518021084e32d421582e923b24e647ed8265108a02940068071080e08f40868932847b01c41518cb5004a4824a2b823c84cb139cb0640a5884e47643128025054621141fe962504ca044408680a527aa346c0ca80d31a625122132c2a3196a009470e95c307c608f64f6836682db2fcc5e88bf1177e05b411e402185f2189c3128087010a042c087811329560a8c3119387083e51ac7ed8367074e0b8c4d488010b72430c28c838525150016002870b0041094e6928adf06b22bf2010c0050042466493d95c30546164c1179263001a094c903824b0b4a2d42129c005004244cc93d859305461f0c11782f52332570c12982ef0656222c175888b0be616e42ef826684a700840029263001a466493d95c3001e164c11782f505de50cc3e18e1d05464d2c3139133043225ec35a895d04a603842dc8913070e513c56285df214e313c1328cd68f8700143858021000a164c11782f5233249ecae182a32266109c65a82ef0656008489980052332109c215927b2412189c931800d0b264e64a0185f30b722edcb128b6f12f91d7e0f780b703551a5e06880d30d2d1cbe05283fc8e3b17a42f386270f1e25ec37785b28d4716eca4d4697874e06ac01481fb025e0cca332c5b91bfa14644c581fa8beb163c33245dd88462dbc5db89ce8a3306748da44878a661b6a0fbc71d03ee3cea21ac4491f290f063418bb713b90e061a28ca0847b4ddc3ea87d3106e1f0c2be91db1a2107ce0ad88bc82db08e461f8c4902da311a086c0b903e61cbc21a405f8b1e08f4086402180be00149d5800500be00843a682a3269a0e0428c9387090e0f0435a895d0d062daa1e0c0b90b1e1a9453085b3115a0f022b8c6b52c5a1ccc02b83fa890f00849c386a900be14643a680050c4a073c4044381821e017e00284870b2200843a6805f0c4a2984b1882a307022daa256c2cf28cd0e06010874d000a121c2c88a6100be189490487370d02387428c9399136a285c358820b070210a496b4487841e121c02f80050a324e64151920910ae3b72243c021270e1aa4002805f0c4a14649cc86230e9a0a8c90495c31c3a045442b86b1176e11bc1b082f700aa15ec51d8517108111be4ee89ef072510e653082e68703387490485f4821b29844c8405f80423f6c0858113000a14649cc80210e9a0a8c03b86230b9252645ae83d92696017c395872f14c216dc2c786b50d660cd427e813f03f60564a4f946b1bfa0e0427f8319061627741c9836b0db2043421c846f044607dc34b446f98ee31c4636864918bd10e657888bd19e5043676a914d087204342438abb117a318a086ca0f021a448221ccab9117a31821c0cb5d0a2e3c0209fc381072a065491c405f800a00843a682a329324d2c1ec8b5d0226189428c9631027e16cc9d3843905ee30ec02f4439800a0f647368e4700421d34151934b0a32) (q (ReplayFast.packedGroup 6 0x16cc02bcbb70b1e1bbc2f940218c02180c4e84005826600140b281f300ae00841518151226608b411785af2b86164c0f18b6713aa11ba0a8c13300ae008401282a311b63b740a881b90dba101a0dcc2a30042015c0998151097a3b720a8cedd049609340a88017003215ac2b681e7041609f4167816d8aa60e62099c10f00ee00140b281f30042009415181330e9205b436e86290e1205a47ba90f9096204e422c910882db07cc2378f7521f2116438591088267008402b810b021e044c03b800502ca07cc01282a307320e4c0c9935b02da05a4258813903722d9c09984211ee6441422c90f683733dd487c845721ba011c2c88a15035505b61cc8393032647fc46d81f308de3dd487c845708b2437488486250c4e500c9cc893d07b216444b9872b0d1e46bc1c384eb136a108a0b2c02100ae05943a682a3000a3f6c11c8edd046e32d4a35816d0d061ad41c2944f0b2a50040dc438597d62f045e48a9f17fe0d2c10391db24160eaa0b6c165054605b211ccfdb0042015c0b288db29322d741c2823900421d3434186bb09fa1ad4002802505460e8c31492210c06565421c43a38dba500c5db858f273203521c2c74d19220f640f14239821e0a8c002816511b61d3401282390c5248846029595070a2b44814438596ce40845fe42398d461c74a018393095a1b5c11c41b9a40e308c2b688c682db3b743a68b6b049a25748c986ef273105963a69433045e22d491f4133804a011c1ec81e319d1015e099805702da0e9c0b28021054606e410795b119b2538c65a83a310ae3174297923a837304cc02b816d02ca008415193870ea2147466c912903722912099c133054600841c291331dba015c0b684bd874e210c203d19307470a8c107875124d2215a0b6c0250e9205b21c2c13300ae00841518427196a3b74177832b065a570c93d81e2840326642d441338546008402b820102ca0014099842109620b8e0f9910284034664a1582ef03c627d2099c087010a042c087811300ae059401082a3000a4e1ca7b84fd083e51ac03b802503e604e45b3813305c507ce0f98bf906ae2ab20f9c35906ba2a72099c3a702722d9c2ef86250c4e1b74a018a7b0166430c9cc8129070a07ea02bc021270e015c41d913305463b74125824d001a15843ff405782ca008409980570546001444582eb17d62f046048bd30bf62a7a0a8cedd11b6092c4f8800d080d015e0b282a30266109c65a8021041e1d44a7b8edd00ae08043cd920880af015c56686290e16189431393992806164c3478972826704cc9c381650ea2152400284fd00ee222c0f9810f00420e8c0a88b670e76305a1d1d4990a3a4e6425e9473074512f631287512c4a51ac37d84e70a822022251c18f1b3507ce5fc8aad03e62f7a099d387083e51ac0b283ff1116043c089807709fa008400280250546185407d84a3233253dc09c81331cda39747018e751a9d0546151800511162d9c5fe8bc3182a2f540a88aa08947222c5b3846f97862fb460a8bd50bf62a8221cc077021e29145688cd917da2a841ab8138871b010cb1e41658e9a008401284390c5205941d396310d062edc11cc1b112b905969c385171fb6083c012874d087218a41c682392866059211cc74d000a0a8c35a86710cfe4b5c237857128d6513c5e08bd317fe2a7c562815b04720c54adc91da88df19f439982a302162d743518f01037a20e41ca8a110a8d059646d8164888b513c562438d8f9e19fc1c644398c02180c46a88b482cb198421c41338226043c0858085010e20ec33285de818b391c9344021826611141b4851700421d240998005004a11141b086dd02ca0e4436783692c62180c91083a5066a0a8c7ed83f5041e14fca2984a308de44cc41d83d507a601e442b80110aca12f4062446f88de513a251ca9f17d62f2460180a5180111be27e8077021e2b4409c44458fba00821dec6250bce1c1c52e422b9be619741de413380421d24012813306d20d9c0b6c05b0dba18a2099c02502660d8402d87492c062084314867f08d505962a2802082671a0c98488210de6197421d89c6818b4514b0240558cae27ca010c0c500aa0d9c1d3836902da00841519387041e1d4428e868d2c1a215c3018808818b01541b4836702da0084ad8868d2c1a0a8c10583a710ae180c9cc8e1480ab05b402a8133018a00843a68629041e4b7c2a395c310f2346a062c13300aa05b4010833522661d3431492210402299c6f984fd0a2e15041ea83d300f2004401585650976073c002820b0c060a8c42b86010346185407d8e1d2b860454485887901d258148a28c0b153e2fac601873f018a5452099c05500424b5a02ac16500aa1d341518629026652fc0cccd1b0a8d04ce02a800502ca0e543a686290c0648840cc86a923ea0e940b68021041e04ca0ccc16500aa11120b2c05502da0084105874d000a18a491082010c02180c0e781339c3a045411580e9289e04ca02ac74d0c4a4e1c3548809270e1aa49cc86250e9a05b401282a3041601541d39631176e215c23781f52b86059434b4055a70e500c8ec86250e9a05b4012836105ee0ba41c481cf04161aa4ae1920900aa04543588bb70af61b6c2978198888b1d341cc82f9110905b60b68021263505b601082a302da0e641ca82e9088a0d9c9c3851d0d1a2a9ca4991290d7a3852222c16d0732) (ReplayFast.packedGroup 6 0x6e445e8677160904e627e824281bf3f6c1b382e902be021c04281130216043c002833501be0a9c22f83332c6610845688515021e01dc09c8581a0c63e7c1449176866713f4b1940df9fb60d9c174810b004e11fc0af8087010a044c0878005066a0a9c14880bb08be0e2c02d963308422b442cd85c705f62a9c19981fb064206ac2d4827701be1d2c453433380ee1f5427e8333033a19c40dc8d0316ea34145708d07250e33320dcc0770b022c2c58181b916091606388880d0b01171e153829101760a842e3824701be1c0a22fc2910176117c1ca84a304e634c40fd45dd8bba1b04280850915c91b0657685031a3d17766938ae70a1e34622c0cd830912367a199c1ef06660a5c8f48a448943342c45e8b0a86ff1214220415f82be00147ed851306d10a8e7898f1f1fa9057e04381130216001401382a7052202ec25082fb0b760a6c151815f0d621bdc1bf8394854725fc0fd829101760d9c69882a304e60e52250c005054e021c042811302163f6c1b3836905d21de422fc29101760e54251838703f61cb418e82a082bf108c0af859112cd10ce00285f0879b12c421943bd828605045444057959a18a2013c3bd004e0f343568057087b0a9496382ae886b00141534319aa7e0c641bc81fa879b107c01380571be60abc1decfdb004d070e2608f7e8117115c21a4057878e015c08781c280af009c7ed8069011200ac1578625004e1d3401283bd054a48f43e981e10b921a4420f83c707fe0cd4a01939900ae017c1b0926b107232ac16a85dd05d226acab2893d08c646b421e82a1085a496c50c80b104c60dac1c492650b0207ec0aa81fd079a303c51f8c2917e22d0c471808b017e1b021e6c6150ed20f3425080c1051a117c40987ba894328e40618f82879b0f343f987f50f8a206c25080c11f663d9ca038fa689431284a788a388ed3295c6818b951afa02f404588e30d833e0c3609222807f00fc4aa87a50f461eac3e2876901923dfc3188f60897f3d1c25f497d92b244824aac03f0451009e0348367004e0a9c157810b0226021c20f824326f21c9439187270e960a4405d8955072a285c0fd8273035525c691d865692bf1844ad549599f06113488c495593d6128a4a6c8052359202642c95aa8ef3016c151c6ff06420c7c0fd897f0541009e20f925503d607a40fe820d0ea201a4002923d0fa600941b48367078e0f7419a8077054a181c31485c9285e0ba436e940305464bc4553826324ca055401342a3800a0a94303862906ce009436e89691011071e81882a0804f071c4a680271a3e34645888ae4804f009c3f387b712aa0a8c6138c210ef22a924aac0c3051925365d68bb116222a324a3d1ad224d24f637d9399235a5572499d3d325e1071e6ba8b03162235ea0cac1c7032924b623f88270c1250ea48fc19d0a79246639885c6922b535c014491389de13942114907a37a107c62e47d59b1a342458487d51b012406452873691f71d3c48048f986d20d843a788ef8d061aca377c6fd236d17b65e791028b833f7482182db219114e62c78bb70dde17b2258c24702bd04be2e0812e859b4fa42b98a6c826b14e4258412f95720d5c630412b825e04ac09a82cc86a316f4223433986a20d2c19c8ac2897f412c25f8f4091db1d1c35a48eb95ea31bc09d8b868b830d441a58ae08b7b16f42e044b78a5a12da469c5b1128d1146890845122a523265b18b568bf723e42fd8c5e918f3fd49e5860d246923061ad954c91731bc441c48b1ac62270a140c47f08fa4d5c0f581f5050122b6a49836090eb0d4455045bf8b8616fc4c8484590ea29ea205c7310e4e102a01fc03f108922a638b92e8914f0e9c4f148a386ae0cfc5694889a6ae25ba228c4511f3d221eaca888594fa1cda43cc3571555193e58483571a1118d6327863490eb4d5c2f243a387462f441a28a9c90af294c1844855a25e40442689188908b00dc01d8f2c90872aac6168503184920e639587230d65202e60a8aa10a123042400c73b0ef108e601280890472035221cc74708711fde2b285ec8fbb340c6bd8b031aea1f563a187788fa7004493647cf80b61bfa02bc74d074e1a0cb18835f00ae10923e1c06f12b11e6e24488c08ef30d6c46444dd83fe13723bac5e712a91d9601e891e8d3b1d0c34e471d8e8a47ca384c03f26e51bae2968563088e007c2b284ba8d7b0bbc1bb85650ac652cc13f40c5846e0312351c3b70ee91a5e2648a5e89bb057426e46898e824aca333c50f2ae115dea9d85768ccb342c686864b1a05198658b90dc8c930d7452641c38082022400b80b9144e070a2f5c5eb22623eb422b91728c47188c22a8ba88c4743d422490fa8bff43647ec84d121f9154e8f585528bf70d5c55b45af86b20d5c58a457faa76199a2bdc3551a3d15c61a7834d163d154e570833f158d15261ab833f15950e061c08aee8a33080c275c73f14c512f6980818285c3114c17044b1a6ca29e2256d50b155a55345fc446b8bd21d2423580df25ed10ee21d873688df1a2439b44439d2210e63c78a190dde1cda203c0b308850f661cc892d07250eb61cc839328ce0c649ad43a386ae0cfc54d4385821e3be20a5c20b02160214043894c829305240a5802885471d0c39f8c3884fb3c8484c825720d908e6033815e837319dc3a183ad0ef229aa0b2c7430759054602694888267)))) (q (q (ReplayFast.packedGroup 6 0xddc195888b2206156406a829b052e0a4405d810d086e16ec76e92630b26003c11793d320620e2c4b5875108de524221bc42b0b2210da2b7c5c30db5156e6598f748ab3029c06a81b7055e08961078f1a814f029c0d781b3ac6a0aba0d7c00528f9029e06a81b7055e4de4b198723296e073c1ca80a705de012ca4480dd01520e1a053c0d5036e0abc0e793790e4658cc084820f021a560c0d780a70ade08920d7c0d5036e0abc0e795832c660e54a5b93790e4e04242ac81b307ae4e242b08857035e094415041b381aa06dc15796330ab618d442d82530bae06ca2adc2eb122e44222acd47d01aa4de40849633085610a439394b7039e44cc02693c301ba503c054885715f114de0029634890b58bc24242d181ba02a416844f581ca4b82279ca4f1d45136e12280d480eb0fbc03a43cd8c4e0f3213bc2770541128682187a521b904d609a81fa890b33641fa945d0b460cc221ac6110869117e8b88f21081e44ba0afc15f22050f36012842b085216442d3866f196a0f3453791270f3e46b221ac0f9054110967ba82599d5e09647a943ed852e03521e6c42907da19bc4b291ca875b0a5c4f041a1802e06848c743a9801a156219cc99906590cce06a82af01da0a8218cc58522110bb658485d516190b4606a82af02120a820e4c1c9021a0aa2162d4d705a50aa6024814f94b6053c084811102490a9e05480dc847308e43d742a58536562a135d0a521f60a1481e41c78672071c55a833f1565071e1ab834518b506e62ad82a8832b46f433784f309ea1694a56415fa0da096c7904155a9ae0b420a5d4ab00430084086c3a901ab10d415240afa4b646b2010c02126360434a17810d06d20d9c01080910226042c5ae9499015e016cb19851d0e9614fc2a2868d02d21cdc0fd86cf034102be086836906ce00840488005054e044c08580af18fa057c06a816909ee07ec0a591ad0a6e090c2a340d580d2023c02182d5012200140878b5d29224f2c2b693e124ca17ac0aa80d51f56323c8c3415f804202bc199810d06ce31f4048810b0a3a13a4212814b04d6547c048810b0b36065418c414b866631f40488005054e042ca4c94732c5e15ac1139366815f04341b380210122043c03b80af02964ce420194910bd606e20a5c0210122001408683670a3a1a340a582fb1a91052e0108091000a042c08682a7015e0d9c28e81690d1a06542cd951f02960a7c12383188297403416240af81220014153935706ce044c0858b5d0b9208e40af851d0296100c057415f82d231740fd85310975052e1b4836701220014153810b16ba5264a8f823924ca055402182ed27920e346988389126504360108091021a1abc5dd410d8042024400282a70226042ca4c951f02960d843418bbb0a2e117ca4a815f0a8a04344e383cd14fa231a086c72d05360a7c086415f804202443a78bbb0a2e052c1b08005054e042ca4c815f06663ad40e3963082bf00840488bbb08be1d3c27e851702960d843418b5d2622001415381130216043ca4c833500ee4d5c4438ad102be0eb414d90312c610eb61cc83ad0a8232dc151445f80421106385842588660242199c8592a190b1e36789c682970084048811302162d741af8bbb0a2e1aa4780814b037a09941ca42398ae61fda0dccd411a7e2bc467988011a71035689792c920d902be6a18d531aa233dc2fc8520804f25c41fd40218042009c0578005054a0354a1740af804250bc1538021004e1abc21185950d5a1a9c14880bb015e16fc14d82fb0b52254a057c0210d5e009c2118595055e0a4405d810b03721214150872d0c1e156c4e882c7015e23541c941b980421abc35386ad004e108c2ca82af052202ec042823710e2227c0dc8361079a19b20dcc2f90041035635786a70846011c2ca808901aa196431c88ac81ab022403387d30f8200942ad89910542170c11c402180420da40dc851b0849008601380d5004253cc1b341f795b24d2458d40df857a26e4395899904ea55d424240d581be0a940dc80d5036f464c0f1836481ab06e406f87d303c2189415280d50082479c9a287c105420e24b0440d581be06e415286250fa6078406a80470b2202243e08067054216ec13f838b0be5035601380df004206e41b3830b0fa6078401283ff26ae37f40db833305d21b74a01926501aa11440fb897d0e12115c22487f31f323d8c79787c51241035622880d512f906de0db926e8667009c21181b909fa037c01083670fa6009419a80770dba500c93282a302bd0c662a789010a8d0b162ad82a081ab112422b89a71e5d008606f802706be146c30c874f03d60abc01284051be6008441c84230cfa19fc2c891b701aa16ec26d423d82b632f20dcc0df055d06de02181c1036e4c7209cca11027211043968826821b0c641c840df81be043209cc387058a08f206fcfdb06ce037c04380850226042c0028027054e0a449ab80bb0bca04e40fd831d05421cb402d94530a82285a0afcd7516061c44681414b80b627aa09cc19d080d037e06f810d9fb60da206fc10b004e057c043810f000a0cd403b82f71fb60d9c06f82a7071e0a44a7980bb0296056418e83210ebe06ac14d8277027206e4121842115a2160408641b982960564087810b08fe001403b824308422b442cd85a90faa128406a854f0c7606e43328d031a023f5488841b980ee) (ReplayFast.packedGroup 6 0xff238ac7152a550b8683182e122ed196e5c78cfd1abe282c6b342ed99f62e346ae8a0b1ac903ae002899d000a0bb2003c007128503a607580ef0cb603a24a8c4e51c850e0e32083830e6d25369e58402928f1c5434d41c396ee070a455c65707f514ee059853b11550b861709152927b408412a8a0e815f02bc2d7483f907e472a499c21b00e600a229dc53b088d18fe38086f70dfe0a7c31f4917a0863dd488482e121e51d6669b8c010bae3542335c5610cd5103e14f89be85b33bac20790cc85af0b5c16c453584aa421a203c535080d162675a82a1086a56721bec5890eb10de61c8837d032e066c1bc8ac125e114e639587230a7124060868a0891e3045407680d4915b3ac44568c56917f164471648ad98d63ac2451d06322ee0a1485c489f8b460ff2003d339000d071606d81c512a108062f485e704021962419cdbd164253a46d94575840e082451441bd829615d40de82ae8a87043423741bd8c4a04340de802513ce0d9a0dec14b037911461048542837b0da41b383a70856109c2a88833037a0e2446185150a824e6406a845107fa0c7c3fb4833885615441b384270a8e14543a88395074e346c0cf85bb11862b348f892931755114631386250b6648e44b9408b8116114207fc20926fa03fa36ec6dd02091aee3a7851b0d75022e0458958902743e478b825b20c519661d388328bdf17bc40944b18c1e12c2164c4b905910b8614482e0889316dc22442778e9e1962078c0f104ed221610e898e8e8f082c4eb44438e8e110a42cc21b12c5090616f824090730ffc4ba48338e9229ba412c7231379204e34189dc82af14240ab480d8e6627da164c13105911c0e0f781f50e05200604d93a9249e09ba152c2a50e6d02fe05f8a3e8ef31de421347f7929a10d23eac643096a12ec553829d26c91f06211842b00d248f236ecb5306b62a02165d4d705950f4602383d11e39099e023905d0dba099c1e847afa42e449c150431b874e0c6c5db47798cde581207bd1ad196a03da3b4c1bf10651b3e00894c68bc31b3c2f0904e826b1394271813481e703cc241475f8b3e4f2a397c1eb0aa91b0646186c08e5345e489b840f1e4d11fe2a7888488fb251c21341c183820ea207bc47f08fa03dc611445f88be1046209912108223c5a31fc63f0e6d03ce07988be8df7120c07986fa8e23535c53244138826103478143718a2e0da20e0c1c106e118fe062861288931bd431f8c0c852758144be845708920a4a384c74128f226c2381c0b702991b76786825721191b6e50688488d9f17842c591368d83146c28b83f68d5b55a4a744665a81e111a2dfc4930c390b3e09890e0825704ac16745afa6ae19bc21a456f8cde108a171c5af1a2a0d74171453d8022007c9ce823089eb229429e4445980233dc69b8a511aaa13d46a14425933e269c85f8f868783176c32a42f1872a0bc450841af874a27ec3c041338ea206bc32c85750b7e109433293990782083493e81bd02664ecc35a89f30d061112099c10d02650f062df81af000a00943329399084a1d441ca8399074a0f0406d83a30ade154a332c751004a179c2f481b112f5192632492528cb31a04a6545758a3610aa12ccb1f15ca0d3c55e41af800a10940f981af04b2216a2acc3790655109630a85590b7e0bac87c8edd25aa43742128303164a15d46a745598ab216fa324c9771505142e286850b161518e6932889682671d3435281328adf1094060856f06ae0d145234633955e2f845fd462394fe0d0459c41758e7e05d22b7ca23067e28821c1c3830add17ae4b7885a8bcb07d43af45759df203f47ba4559a4f63b721e6ca03073109661e680c104b113e63ff801114f113ce7cb8ae506ba347a1e6c3cd06ae19221e6ca2306b228ba171c5af15c506ce00683fa82bf188c86f90bb21b1029e053815f17760aba0afc0a70366057c15780d501da0b8c107941f0229029e0d9815f014e0f34012894f0b7223ec2ba83a325ae17b42ef8bfc879b00140d980a709e506ce21591331dba057c06a810d053e0f340d9415f8ab213e4899815f0bca029ca9745e5804a043427c85bf01aa0abc214822501da083c9bc804d02a21c9c0fd88c30b860ccc2e3c0a923b9170e337824702d21cbc0d541a1803206822dfc0050ea210f227cc4f9055e2eec171c42b014e54bc17144f9885600140538a1d09f223ec1d18ef889f3029c002842b09e728740f9952f1ded10de22990ee814f13e427992d709f213cc2c880a70e9e1aec7ed80250f1e16ec06a8437055d13ce05384f90d721d3c35d842b0d0219fc3198ba511f62eec30c8ba70aea00940f5812909020fd42018ac50bbe494c279457597762e9c06d45598e9e2eec21e44f9814e1d3c27c9379055d13e641280a68703228c1c042998532030c0608a3885332e5405e8a56814f029c2ac80d505320894157875124fa155438581e703d215d44458559014e035411282af053210dc38587510aaa079c93e81e90aea18940f582a10b7e13e488145bf8b22468c9cc88f089f3156405380d5044a0abc38582990ea215540f3927d03d215d431281eb054219bc1cc84370b7e27e439584f9292116fe2ac82eb01aa029c11282af05321d4493e84370e5243e47ba845724a510de086862524aa0f3466e42998ab2035405382970532436c157875124fa1554385839503d2)) (q (ReplayFast.packedGroup 6 0x151c29692ab02ae19244b5852f000a036c0e1858f0d4e10ea0e1c0050f4e49943678a17120a0fb425441b994a234dc6a1848b088904a69cc80050ea249f406d855503ce07f42e4882f025223bc35c92d70372253422f41b9866a19240e18a511aaa35345c38cf71802329c645873f06da4b143f481db0fa24dfc12b937682534e64a0180250b1e04a40dc443b804a18dc297843a811752443a8855503da009404585e90bce1bd4312846e81174b5c3a8927d0a8e14a43a8927d000a192406d94910aaa07f40458d6715fa354c67e8b8f191604f425e408b800a19242a6852d01162e0c5788d370cce33ca2a6d1bd192a0d9c7ba4529800a4b5c048845e82af055c20145238df6430a27ac5b70d91135600f800f04e624a2252c5e512320cc224ac4d1124508ce1778232892316449cf44738d0623b2238d47d08671c2c219425984b211c42b8857a88e304141ad8c6488cf3ee481b84c7207d06ce1e983d50ac206ca224c65f0a3910be4a881fa817f02fc60741c383862582202c5650ac250a21dfc7050be90e9e34c83d2855725d415542fd83124ad2161c1cb0b39055ea39845e802b005453f410186ae0eba013d399244100863a79631074e3f6c91a88270a663ad4013837b126d005606a802114622cec1038015168a05741ab8101167a141c9a0877f0f0a1e0c41887710fd222541d78b410e1e58049ab4101804228c403d8b3b06ae081c00a8b4502ba0404161818116921dfc3c188310fd20ebc387874309be2d2c1ee851b0852108c97f81b6820300545a285031685008659d8207002a2d140028b490e8a0d5c42487e90f0621ec00e8b3d1fb657b45a5401d82ba141c78a401580422d240808b4b003a2cf47ed8a31002a0aac5a0849101ca2cec3a2854c803b04045a5801d159228c200ec3ff00422d240808b4b0a2e1a043a7801501f601f430c882f03d607b459d84a50e6e007435f852f16822d1c240842d0a46211c3f78849066a25aa00ec8a1003a0f74aa18622804304045a588e9002a055c59e85170d021d3c30c882f03da18ec39b9193249a1acc96b887308be0bf401041578a2e1a043a78eb31c6a32ac314882f03d207b44c8844921122092080c10116921d440ab410182022cea0abc157167a14549bc8a31002a0aac5a08b3b0e860efc2458b3e877f03942a64101802a055c59e82ab168214540808b3e855714541f486450e5e120a080c35b040e17e41558101169a58cc51842ab8bf21224462415782ae0aac0028a31092a2cfa0abc3bf02ae28c21dfc511000a2d2459d823986b61b6a0abcb3b0047081403e85110e860d6cb0a8102802b17dc0ab8b3d002a2d2c11c802316920014302860714622d0459a80e514fe01f410292010ede1db43c188350f7e19eca75888d16722d1411b8cd9066a119c59d4023802a2d2c11c85f714fe2cec103835b004508e60ab8239167900560ab8b3d002a08e611c8b410c0a0aae5a48493167d08e6247848d128506e627a854682a7039490083bf0ed90056393873104721acc53f80150c162cd43048b4102a615cc2b182ab11d219b49bc81b8847329fc00a860b166a18245a0815302ae2cf439a872d0e4e145c5a294e10809054e07382ab1692055c59e85f702a5005653f82ab1692055c59e85f7002a183c3068b351682039c11c815382a609dc5d295c9168a13f45a6815d077e1cf442f842f0c3d08e600a860d16821c9c39a872d0cae29fc0ab8b3d0472145c5a284059796024c1ef8ff0847329fc0ab84051679054e19a82ab169217dc0a98b3a802b29fc1558157167a1c9c39880150d6a052c0408f16802b29fc5a488e9002a23545a68bcb012608e4802842f8ba62cfa202cbcb01262d0c28690008557055c59e85f7000a18143038a3116822cd40728a7f00fa0814900876d102a23642398b4507ba145ca9a81e90c31055e2fb8a7f05562d04202815716921d045a1850f085e2d343258b3f0912174c30f886310f61a7a217c471146210bc59f44719686101453f872726f2016c28a853f166e2f2c5a284d5168d10be1558b4102ae2d242448405085e21a4344442f8bee0aac5a0815716920394244881908e210bc29f8b4682030394102848906b6577c76c87ed0ee62064a46810082af2d0c0028a3114fe180420282ab16821cc42878b3f01b6122c32e853f169a192c0ab8b450a2a53dc8ba81e9036213dc296852882af192c39d8005146208141ae807b02ad197653f82ab168200145188b3f091610142878607166a2d1ca29842f25ea454440b8515106a1e245a244058e6223a45a586bb0a3618043018405002a23541cc41b9904219740dc46bb969629fc7ed8a3105562d045a487310d7603942488335260e1dc43f5884916750aae4ba8a7f0c0a2d245a285f705562d2c3a086770a122d0c1ae95ed0e12220441b9375094e2cfc5a385d30a7e2d32155c6050c220aaa4bac3e90e4e1cc428a94c485573f6c15549439692001451844ff8226042c1219633128a0e54092827309fd0a9681882a484e316c4138475b8612215c4a145578eb6407c2ab8f3892e30d3445e496f808a043c9318b6692d70244053496785be51c224dc31f0499070e24d81c31f0d25968c7896892c70fb413e49598ba62cca4aacd7b0a222c0a470c8e107f1254e7ed92de88bb117482a42e185c23e7a1fcc3f90a2a) (q (ReplayFast.packedGroup 6 0xbec07b81ef06461794194816d13d60e4c5458243083e04e207bc1fb031e0de2073c03f2726086c089810b010a021c07381fb031e24d41c840e7815a0eb401f91ff021e00149c98085049616bc12880f726a2044c085856d0256039c721849b0cd61694043932110e201dc0ac81ef02da27aca33872301e2075444b84210485039e043810b02264e4c01f932123fe126c087808510e202b40028a8f01ce472c1d682510cde15842b685a50cd603dc9a8816126ca4e4c10d8113010a021c01484bb25161ffc489416180ee13ec0ca815909fa108444b81d481cf4e4c10d81130216021404394d70052039c128856d0255039e08981690502241a01fd3930436044c0858085010e035401f838b071e54cc0b0819d03da535c014823102d2039c483423184a215b416241ed8612472c37986ee833b0bbc8e5928e82c3021c0858113272600fc1c79533010a126c43880ad00ee05840ce9395046225bc2b28e43112e1f720ced3930e9627ac37c95f3064a46da0b0c4212c6500fe04380850936035414883ed05aa043c0899393043602b4085800501f60ffc25181fb033a4e54179830527ea35fc128830b035605a42f28161012a4ffc01f859507b500fe9a88b67174600fc81b84670aad0676089810b2726021c042849b0436128c0fd80ad021e01dc0ce919904621664177804f251e2d9c2b291cb02c218e43ee41d5984e2a943688bf0833b044c0859393010e021410d84a301aa0fb4438819d04a232bc18481cd2a650676089810b2726021406a856d048e06741c482c5061212cc28a8242833b169c04380850ac2044c08593930436128c0fd95330eb6145434c40f78b4a15ac31f93e081e313f49bc40ad893607cc04380850226126c1a9888b27c60cd406a80ad120e1a348e581690aee039e160928b0fa902b624d80e703aa0d7469380f71a8a021c042810b0226043c05680f1004a4f8c03b825d03f6067469686c709e617740f6425d893603dc04380850216044c08780ad01e20dac438888b06524f8c4f5839481ef126c05680050c6a03dc17185f903aa0d740738087010a042c089810f01e21514699885b0916348c4f440f783aa021c042810b093602b4438848301ee107c12181f3085a0d4c002863511160cd49bc96330e4a0ce419341d581ce021c042810b093602b44388353000a18d4445833503aa03540f9825d090646b420f842d26f258cc39282bf067310fc2bb425d815a001417d849b03e618d40738aed021e08dc03b82e304ba122442d4281a516190a12ec6891f3e42e443182830f6609720eac113021e126c1a980ad004a0214043818f1116042c9f181fb0652001443881f303aa120c1e3885b0e261f3c2f841d5810e02140858113021e126c05680f101ce001431a802515da222c9f1818f03f606ac19183ed016e05a4573867703aa2ba436388110e820e7c17185f9109a217c2a2861b0baa32920eac8110e820e7c21f885b05c612242eb85f921a242e41b792f881cf021c042810b0226043c24d80ad004a001431a888b27c60d641ab80e7152a063c0fd81ab07da02dc2168281165a10fc42d848b05c617e40f9879b145607548d542818936222c01280870226042c9f1808506b20d5c0738a95066a001431a8353021e02b40788339164e06343a281f30a8a2ccc27985d5094e24aa073c35909360d5c04380850216044c19a93e31116001431a8353004a043c05680f106722c9c2a58745073e4b2c3f280e7005206ac2bb93370ce21c943458b2d148a1b1c42685f9162a4d5c20f855481cf001424d8635010e02140858113021e02b407892cb0fd621943f687e30fca080c0c3835906ae0cd49f1888b06a6009419c8b270a961d141b5839f06fe2cb4945815903ca12f414b9643016a0a0455880e705c512f60ce8357000a18d43a28359016e216c21f82e3091617e430f853f12b10dfe3eb854b073e222c36391f718d20ac4131837f0bca10b429284f286ff222c9f1833503f60cbc059867101ee21342fc82e286731a348e581690aee0ac40fd928b030a063c5968a950d8e4b2c9a7837281e300941a9888b27c603c415e8339005204949b2819712610ce61a9888b057a001431a819b03e60bec1c580b7142210b41c48327057e0d645de8b330daa2cb215fcaed15de2a145748741057d0c9e1ab835d1a8a34cc696873d057f175499740f181e20d5c1ae8cd281e32b6c1ac8ad4815b126c4458353010e0cd415f8085004a00a407880ad000a035442d85f1072a043c0858243083e10849ab888915a215041bf40f181aa135413982bd0e621cb4a9f40ad89360d4c002805b015a087419940ad89360d4c02d80050666035424d835300b6021c19a888b057e021401480b5246a4f8c0878113021603c425e80ad0672198c184838f2a6502b60898087066a126c4458353057e021401493e3015a0c9c05a963309360d4c02d923527c6043c21086ff0bd512f68cc91330bd5126e043808515ed122e002846f90b618d424482e288c31cac39280c509351116354851c887718b432941fd8e860d6476341018102081c3a29579020107b60ae81ff05fa04f423041db8e0a06c4a0193990b6a04a49f741c39e12096c87441298b1e13d4173408b8ea2009404581290bd21c142f38a188253022c09492d72732500c3a8855503da07ac0f3927d000a) (ReplayFast.packedGroup 6 0x158410f9003007608c478b842902e6095c8498073102602346f5830b171108c696f800328f9087e0e58e83055107d62ed8c8c833b0464317929681070004225844f22420004225913320c500068a98b4f016601340e780012af63fea000cb4f01664f0c8b38583033a07d48af84cf28fa03ec002862b22664b7c82e83ff00060b9401d82291e1e1eac0b9877b0002020a0facb4f01664f0c8b3819d009a39f41ea91332386151c82e85150aa2147c10e915b0a62390c93281f51296502a10ec2e50b0618b426481dd1056208c3d6886d0782212a0f8c7a910a61eac01d82e50c5a20a421d41ed81d600149b0419d88962d3c0a8947d03da39f4087811113d63c3c0ce913320b9067612d825721e6067484741eda786459c026805b046a073c82e80931ff60b9406e80a9216e0a145e58a98816702cc22c8938816702cc7cf403f8d8e00fa0eac3a5140d06763998964832b000c463406b80d629620c8c5bb25250636029826682db086c2e140df8c0e037a0b0c21b0e8d05561788398828f082c0c8413983e224b2095c003011d047e097885b1392154a08ec8af208503de2c8879e81cf045c08d926522d5032e018803b1d79032629a904e818f418c2c6912080af1d3402b40b7a2660c2205ac45b08f102ce2299152815b07d419789da80db3ad421a806d0b110276a718eb50659021e66083411a4102169d581bc80c30abc06a8607054100fe0c69328806f00f40a39243079d002e2c8842a801305cc34b4007863e0d9a001c14b086602b48848003078e1084003803f015a043c089810b010a021c1ff800922663dd49a88263051240f481c8459001500268648f75001244cc07d90e90016420404d83b500c2410c01b8909127e0acc469400ba10203ec73090a72086440c10e800b05aa4c842e0400b9cc224248ea80950f4600a43aa936511ce43fa004c45921f1000e056810f1eea043c0568b67000e00fc1ff800300124d446619395009e0ecc18c803913660f2c3f987c5001642a486590831fbe026c4b382690481002e14390a68013000c08780ad16ce001c1ff800921ba0c6401c83cb0ff2214c88482890baa410c8ff9395009e0b54864910b1fba18bc3d84009815a03ec1ff90dd063200246a790fa801302b400190dd07fe0c6407d828900120b548ff800a8013000c14480ad21ba0ffc18c80fb00124e54005cd4f2079002608780ad21ba0c645b383ff000e00fc0568077219200144e58b0901f600246a790fc801300e41e587fd0ed61fcc3e283b30c5e002415d82b906d6420492d823b001643ca004c0090232047408f80c703fe4adc0bc4003821e02b45b38007007e021404380fb07fe02cc05a8003012a027404c8097016e0c641e587fd0ed6032c06480ad01ce00fc0038087043a0214014933b0fc2044c085807701ee04ac92d90f2825724d41c581fb025604e40ac81e50fda0eac54e8bc702761d8207bc087010a042c08980ad000e0874014803f267603dc0d180ad021e2d9c1ff839905aa128207bc0e726ca049410e87e10a7a47fc9ca89350716225c0fd8159025604e407b87450e7a2fea09cc1ff04062a72095c3a1073a2f4207bc1e50fda0ebc5f840c98226042c08780b3043a02d404a8029013a039c0928b6701f6000c18c83cb0ffa1dac065933b012e02643f08005019214f455591ff17ba0e2c0ff815b074230dc0f287ed28da2fda064d043063203243d240e7a7ce3962064c0fb1a9e0b5a05bc0ad21b902d65b380fb01cd02ce5b380fb01ce026c8534007815a043c089810b010a021c07d83ff043e001c1e380b3016e02d406480f7012a00a4a6b8e030136392207bcb671eea039e87c90dd06322322064c2b526a102de003841f007e021404380f701ce087c0858113021a535c014810f01920ff40f785610ad615b405b942b06ee09ec0aa82f309fd03de043821f010a042c08980ad021a001c059810f083e00fc66c83e901921c0c1bb810d021e044c08580fb058a0b2c2b282d52856245a064c21f03f624d406440e7800e043c1f488928193032466c889f0661032616293c10ada18f427b83fc8167001c20f8536800f02b40878113021602140438005000e02d405985df117e039a059c007007e02b4042808707fe02cc87c810b0226043c07d82b5019102d610f93e7016a2452064c21f11b63dd4a6b8029012a02d48849043006e0a2406487630eaa4204874940521e502ce003821f015a043c089810b010a021c1ff9199021a535c0148095016610848218f7521ba43e42dd800501f619a426981a32a6650b43858944816703dc2114007815a021404383ff000e02cc93c90dd0216044c8cc810f01f6236ca6b821f00523dd404a9043007251a43fe876b115e0322059c007015a043c04392790cc1001e056810f000e442487c84591ee9001e15a8087010a042c089810f007e04ac16a821f021a535c01480b303f604e47808515000d04e6089810b015a0434043810f007e04ac16a8085043e535c01480b303f605649a8807719b22a840b084fd0271058605691031fb6202a09cc97117d902ce10f958f016652742b284a4825703ec08780ad010e087c042810b022638c4a6b8029012a44247ba89092085039e64d80e681ef0014210963481cf43ec21b8f6e807f00fc07380870216044c9c9810f010a21c410d800501aa))))) (q (q (q (ReplayFast.packedGroup 6 0xef21dfd01d20aa0f942318dfd08b90ef645987a487733e8487c43b5927a422a086c14b021a466424880c90aba085458b84571f4108561da8f748193032486e410d821a08542ae8712842b01142108214821b04341dc883b01910ee6086814b10764372086c14b0772043488443b9876e11547d043b7a0e6095484d43b59e8a09547a9410d88aa43e2050c10d0141045e0868116875b0434a9942c3821a0b0a1d2c10d0ed10e7e08686c0872704341df41db821a076a094c10d02510a9608682a48707043427c437f821a22aa1bec10d0b390de6086838286ef04342074375821a279a09ac10d0269070608681c086df043423f4359821a1c421a8c10d13f5068608681a0867304341a84147821a051a198c10d0a710cbe0868e42864f04348e74319821a16f218ac10d110d0c1608688b085e7043423542f1821a10e2173c10d1e010156086805485c704344f542d7821a27ca169c10d133505860868160859b04344e142cb821a1ac2162c10d231d0b060868972857f043442c42bb821a252a15ac10d12150ace08688c28553043432b4299821a16ca144c10d05cd0a060868bb684f7043453c4271821a1bfa134c10d14c9099e08695d884bb0434ac9424b821a18ea124c10d29c1090e086944884830434355423d821a1902119c10d2491049608681248463043439b41fb821a07ea10fc29f2251087608689a484230d5c1418210842f04344e04211917a49c40ef845083eb043421741f1840e29a20f2c1ff29c907761018ae08277068c09d8b03077a2ae209dc13b027a31e20e5c4cb099a40620e2c3ff119906969ab80d4806300c43724163800a2ebc5d88a8d06ba1d045bc820725b61fa443d95ed175a058c35094db0ce21c6c5b08fb702d2038c28a8b87033b04040c3c23713a9038e0028baf2c66038c5d94163951a0d740028baf0e824b6c3f4887b2bda2eb410384fd0a224de4b198b870c8a2ecc5d085f91f6e038e2ea8014819707bc2ac40bf853202fc00a40b58ece511a04fc433208643740878f7500062d7407d9109016a156c884904321f243747ba8457007240840b194611fba52f4885809f2592245c01e8c96813f0b542e092c306d60ddc46990a6812f019c9e4800324790166527807f0102289201ec4e1013d00be317802f01c61254afa86e10dbe1fcc3fe877d00b100de268803d076618bc08c845b0196226429580370dc21b7c3f987f903fe06943e288531242259c9cd815b25de19e43ed87df0fb21f440f28851062a025c2d68240829f012c153409f896e007cb2240598eca23f40ff87c512ce061c4908119042e00f41d9889d033a0dd40a78059013e1d4a0cec7db10f6536a0b9c15d0479053e3cb888329b5049e0228069019a0486001808881c70df40714117a912252c0e240e7abf6400a065c5830caa4a7444c40b38a8a4242050d2492c71023602580dc8107003c00f9499015224ba029c0cb1f7a00bc76640518a7e30da01fc35d221100ee2eb85cb093a20742af40318e1a251a016c28507da42f2004c03108b244fc046803108b200249539003061a45c48d08011008e014c5388f1720c645ac0b9811b098632c412b825b05b6424c87c824914e500260188459011a45e4004900300a200b403b803f25324bec2cc86eb0836418c8b591710982020c3d187a91046214c01d408388b24754409960505aa0b742028a72807f116489f403b839a57445398c9923c62392016d13f1e2e107497d400988b20234004803b005a00fc89f8f1720c6107411f403f8b0607c471e403ba2d63c5c375963a801311640468009007644fc8b8916b08361bac1e9403b8012133c0b98459011a45ac899852d20c6190c53a811914e5002622c8009005b01e489f841b22e10026264811b08b205cc53a800907fe08fc831400989921164046842d001229cc264811b02e629d411990628013048410b862d0b060ee401682df02e612ac44e8009033a46c472287770d2a1a4c2e686df07421ed441187a103ba4d2401f87e328c617f44274031806244cc7a24031811a00c47d386eb0ffe003c00882cc806300c479a808d01063ecc8d08011008e3abc0598fab0986096c7ba82571ea600ec16a82db193e3d9a01dceaf0076039c05040b3a342011c757825b016502862c382210b92028411440e782361eac3bd942502e605c47d580b3987a3dd2041c0311e6a00ec2c38221011a1724172821d0992147c40288ad10961eac3d4877b10a647042188c8c80634bec0188fab08424f6c757825b1ee900c60188f8900a24a9c97d9299011a1bac0938f671f4e15841ff8fb3010613f426080b3100610a47198f53061649aa018c08d25f64a9c7d9805101064a643758fa7024e07347b381210c5a158c20e841b1d5e3eac01884c101ce12bc28f866481cf161c41588230f5a21b40fa82288167135c26c8fa724ce159494c40a18952249c456408d800202ca041c2d505ba4a8c7b340018002113c041844b2241020e041800108964f0c0268e8322f202348b892df1076470c93a83ff0836158c05090030396053a050c21f1e2e44fc02e803104220edc12d90f904621e8c3da87550b8e42e405082710ea60dac08b811901ce434426b82d307ce0c5c849421f8442087a118c221109636c43f89604843f171c6d8408d89fa000422593c322f2020c11092df24ea) (ReplayFast.packedGroup 6 0x142a984930302144c8bb4187839e082c478418182fe0e8c2eb855282ff0014816800506ae0cfc5674173a89e058c9b583d482c7513c03c8be4821b043406441598e5a29f42404115820a0fd412481932475041615983f681d70a4401640e38bd2179c17840c3904208aa041c20903f900b607180c3017600b4075808282031a3417140eb8e8a000c1078fdb11e213cc05c80eb2c66151429f851502c64b2c1b687e9031221ec6db8b1b2bda36b2075cfdb09e6000c10788f1000a17c408480d5020203ac06880d322120d9c1b482f51a6207ec0c782451f8103ae0028101041e000c47880d501723f6c3a2816304064b2c3f487e710f61edc42e828d04c604143cd86e301d60eec6cb8db7033e1b642d085ae81d7000c10788f1017200140b192cb0fce1edc080828d04c6080c7ed84f301d60664053410589e61d145818d7b2bda3edc6ba85f92b5e35a2080c5d7295103ae27e856709fa1454ad38db30e3617542904083805a038c00280c318a235e400280831b762c741ab820707561f9c3db87ed0f261fa43e880ed0006083c08a80b91fb636e431586852afa0a346da8c8304c603ac2a08bae81d7081c0d6948509d6061467186bf070e0ac415e8313197d020e0028fdb1b721d0c2a2853f1af2058c3718db4805b038c06180bb01aa00140168335069615247cb8357157a1a0c3a78b1d15ea020c07587ed0fd61f8c43281050c2248d45649631085a4d5c2998eb500da07dc1c58379065903ae64592cb164215145464083800a0d5c58e8203151a151459080eb1606124c30e886110ba22dc2a08b1a805b00b40418101040e080c0828a8d10d615143f78985164104063a280052b5a1fac43281012b5a1fac432871d067635a2082caf50e3a2c3a080cd430bf21d6469b84890c3d020e0028b1d1aa2081c1d587e90f06020c00e8dae8107001458e802d0106040458e820707561fa43d987831aa202040f88181197e0564aa1868d030e097a041c005163a081c1d587e91aa202040418005163a040627e8bbb29f1020e3c1962f000a2c7410381f1030232fc0ac868d15922752016c0050c2248d49ab83dd005a2c746a88207010200ec6d78ac91b7253e43a194d3075e32fc3f4868d02d21ecc12f8237086a089c92d403b840e057400e85070efe1e0c41887e92b7a137a016d35707ba083c3089235085a1d14016806d0866020c92d85c50076081c42487e90f0620d4082810102e615042234173970e00745d64105a9221474b1991870baa20ca080c207177613f437381011a9a057426f867106dd0406040801d030232040ac887702e500ee1ee820f15ea2c6401d8a8d25961fa43f6883510f61f8c2828b1f0e9e2eec27e8f5915961a0cb1891f10d7e219c58d403b9d6a15140c98b2105ae17542b09109029646ec7e0402da6ae184491a80ed15920fcc016820704062a342a2814716420f8c4c280770fd21ecc080402d95924d5c1f984d70e8a184491a80ed075e1fa43f587b310f6219401d8b1f15ea040403b907f028e519420882eb08be569c9ae80cf141a0da427384e10e3650741748d4905b20b54ae5895b1c6600b2080c26104be08841118237157a05fc21a403b8e8a0ebc3f487b315924d5c1ee8611246a118c01d8d530102040413082370442088c21a810502ff10cc92d8b1306ce3b74087855a807703ec0bf803b047105fe27e85112c6635542ea88a90a4100ee3a283af0fd621943f4887b100e1e0c9ae89b10e3619cc33a95cb0ba2175c2e5803b0102084c0bf403b8ba2268c4d0803a84270204080841504260ecc3ce40e3800a030c5e28c25154a1d1496d8357040e1fa43f58783100e1ecc43280e318020efc38e8081003a30641308c2115924d5ca978c2707ba08e420a817f092652f2071c005184a1d1455292db0fd621943f687930fd221ec103835701da000c1078fdb022a309c05c95ed184256bc28a83bd18320d9c2fc81692b960c9c15d80e3030a06b21dfc005184a1d1455292db0fd21e0c1038357180200746108ac92a5e4d7461343bb99ca27a46de433b8bae16fa061c3bb077e2fc40618d1f04b2001468e8c650a8a0cec690864d0baa17c41b4910c8187001468e8c6515ca2de468185d7018653743c887b92af90efe5f880051a3a340c2eb83be87770eec68f8c4507822fc40028d1d078e34842ea83bf9fb610cc1df9176878f3f6c0028d1d00b6340c2eb83c7159248d49ab853f100a01b21e3cfdb19ee001468e8d030926343c5648d1907be001468e8ae50c3a218c4038081082d0f0627e8bba87771a4462283bb15ca33dc04084f3077e43e40a58f16877f33dc0028d1d0926340a1ddc0051a3a1d043488ae5077e346427995ed077621fc1ee886526ae343c34484891a050efe07683bd00061a441b38169041e0e9428a90db03f61d2c8de81bb0a62151a1dec0030a2a029a0b1cfdb02c50e9628a937881eb005c81880f485bb276416e901905b6434a16ec2dd119504362199199029602441ff841f07720e943f98755021a420487483e5280a118c87981e11bf90e960a59199077202441ff855d042a0f0c0128b5703b6178212ac04324de0e94044410d829646641dc8091083e0ffc08683bd26ae07841df8dfd04aa423c845846516020d5c68043bd829646641dc8091083e0ffc2ae810d03c24d2c1df88b310ea)) (q (ReplayFast.packedGroup 6 0xf4c2b083d5001a0fec270905f061a106c00492df00f2237c23183d30ac20f5400683fb09c245bc273800f25f63e6c04d914f08ea0dba04dcdd9101e1eb471e900a8013106c1ea800d07a615841fd84e1047e4bec41d92df00f20c3483583dd00123e9c8058f1d230603f417282571212425404d96432179002e00592ff0e1617c492a820d072a00f40f592ab0c4a1d449cc84232aba151c3c084ed23e1002e29b800b08520adc92a87510c4a07ac16080d50b4618940058025014e054c70f806100e625a20a9c6590eea0d9a0a1c37b090d04960d0825080af1d343148df3085610a420591a11292003441780568207440409940ff82e6513c0b183d507a61bac29880110aca546a079cf311fca116c80240e995a2007206cd4032685032631782df2be902660e08143150d02262d38073057d01f60248125126500d602680ab00e6169c10d946501b2075c08880e9057d00ae583857d1609008e0dd80d301a206ac15d401d803a00ac01a8005146a2a241028023172e142403d92d10efe20c49ba8787110219dc5ca952b094e2e7c29f8b98806b008c5cb801d006a2e6c015801d00462e5c33b89b111061fbc5ba802b10922a2201ac501172900ae11c801c804700745ba8743006a2d7c346816900562e0c3488a890a22081c1ad83af0fd21f943c187b30fae02240028751146a01f40119341091e07645c9860504621afc12f8237154e089c158837316d9022600e802b17062e6c5ba8a8906b600d45af868d02d21a440ce403580562a2400e8679170614441a48035173626c444187ef10922dd201ac01d006a1d0c5ba4035803a00140bb8a34805703cc00e8b7514361d0c544835b075e1fa43c18035005653cc5af81f10a1e2e52015c153083a0aac1f780f3146a2e4c0728b75003a2a241ad8743006a03fc28a810329ee07a48448a1b075e1fa43e887830fca0e741ff88f311ee052c04481270f8200ac0ab8b5f0cde056c9b7831303e208ec0648fdd035a046428783c901324ae20abc75111ea1a341f882ad036e0d9417986bf11c62e7a0a9c0f3146a00d428a842b15122dd400e801522662e542878ecf12c60844772403581e600d2081cb7501e60074544835b146a0aac5c99247173503ce54480051736007434885152c662e7c0bd8b7481c7016c4134035946a01ec5444027800a38040de80d5123a46b41f5877501ed00765ce801d000a28d401a8b8301e62e4c2478a8900fa039401380e3173e2dd4544873f02060cd412c40f3804e00d45c1874f11ea49540f592ab244216e44a7814b25ae117a013c005146a2a241028035170601f427e8517172e05740a98b930c0a038c3a79221004e1a9423d82810be5009e01a874f1512001451a8205170601f427e8517172e05740a98b9324424b5c3028b9501c623d401380f301220712079c00d00320ea4079835127963ae2013c005146a08145c1807d09fa05740a980271725038e5448005146a00d45c1807d040a1d3c47a80e309fa145c5cb815d02a62e4c30292210bce17a43c7827082a7123c0a940e3806a2e0c5448b950a1a23d407186050c060a54533815681c7556c2f385e9088500d606a851b11ea181c0db80e3036e172430388f5030e2a245ba83570a36001451a82050e9e2e7c9cc84eb006a5574362854724f203dc5b68011035d061e71a81eb0a360014700922f25560fac2dc80d5129e1dd40c3401d973a2e6c1578b750e8a2a2496d87e90f060d5c1038fdb170600745648b9684b30d0447d8b5e82f7081c5ce835b2b5a1fa443d8b950c96143c34f40318e7a05ec43d80310d36224438d95cc82f71cf4431888f02f508e61ae8a88828704f40a18ab6838304f40a08b5480cb03241dc84010769018e0318065038108ce0028b6515260d045be422b85d222ea10ad5eb0a162552109c27b06a2138c452823083fb2a54542834f150107de19285a504a2006413441d78212051a017c811005d00de4088036838f20443cc41ad90221d720ccc8110e41030637e86f3046102ee1bb8366807b001401e80bb083e16e4a1d80f7037a17cc2c993990aa207841198dfd26ae481c08640bb83ae16e400281b101ee06f42f985930c4a0e643e080d5128a215c2b79096807b001407b81bd0b7217cc2c99399280606c43128427085604cc0398627020a063ca1d803d01760a6435f853324720dec2a381cd0712066412c87cb095a287c06084248333001416e889718ca321c2ba88e2817704cc27389950d1e11dc05d81938aa207ea0c7c95d0609061e07b81bc821b12440864181804a076a097c3312a7a0a249fa411f8a2e1d3c35b4105800a4f542a080da81c300e42c28c9281770ca41908132806b181c14880bb0d021d346558231258e11ec27a4021800a0adc0c08187000652640878335006a008411f80471f4208541db857f08b21a0c42d4021806a06040c38003021e082c19a80212c72049c0508065124a03847854021866a060401a8cd9030e000c087820b1f421c4c064885b023e5844200840d01c20ed47f081ef00ca527c082859f004100d60c081870006043c07d81a3066a019c9e388712c72011c389885b025e047cb0882d5071200d4063848d03260d5c0c78d0083272c040c7cac90041031e002864e806b0b8401a829727c900d60638f9f217200d4831418182fe061c0018ac5038e) (q (ReplayFast.packedGroup 6 0x28a05ac3ff00ca0244a2740a5880e2b4204bc0970771019605a874f289e0ffc0a5902100420e3413b949916ba029403281130216043c06b8ad101d200ac1ab80c71a02340c246813d200502d6a27814b0169035e18a84070d060b9a052d44f0186100a032d44f104e087c032944f014a4e5445a40b5a89e100c061902110b6513c0878712814b100ca2783ff003633446b54081886606f2028cf4504b63aba01dc081185a2aac05a8c2517ee02945e680510a063f6c60383570076554c1ee83df186e038c60e4051986a2aac6128081185a19dc05a813d0a0607fc0ae80d709ba05f42538787186622044c9805081af0d7455540b597ee21e45558015010230b40ae8187186e1cfc0bc8c25108602d40a08bcd01ae047a0c3c545002905e65558207002a0204616815d0e7e0ebc3f687e3184a210c2a08651016a30cc5e684c90a4e047e1c48be881032aac5fb8c25030e151461b873f040e0ec43f487e70f0621ec42e818b186a1d3c2a08c331306191c328811f179a0cd41af8bdd02b6020495684cf02f10206040807b180e0e94520418b86b624442878714830f061c56482ae830f309461a80150cce2fda0bdc4230186109a0a8c6250a4501360a8804d142d05b60018167841e23c20b0c029084d055e93c81bc82770d64af941358e4a07da03ac16700e904b618c853a80af04b402b401f801e007a026c04d0b8d04be1808303203104a610a873880e301c40b6410d81a20582081c3b72211027615e809c82030a1c46940df826a0872061c44101be030a078c35311160af419540c3a332052c086844100061f4c0f0841f01e2030c06a891d0c4e1894210814b00ee019c8f3818f020213cc0ce8dfd0bbe1f72080c6270c4a0a8c0ce835081e3110400182ae8127189c312824b0976024c1a840df80060952067cfdd20860b94885406380c64982061c58f01861c1c09740c3800a030c9d08091233206f408640c38436076a05ec0250b1e4e642f981290315024e297808389c60a6202bc4ef13a65502018c29b04fe1b2c118402b960600ac5868aa101062c2c3258b0b00562c3402b8b090baa216c018408380ae2c240158b0d15421754041801d15c20774ae287171491020e570820d00562c34550805716121754581873d0e9e15542a08517160e2c1425392e703a224aa015caa115c2015c5848545003a4b2c3f6808315e200ac5128499017a1062015c545003a00ac0c4853f160d00ae57080571612151400e92cb0fda1e4c0ee874b160648dc55c80f100b62b8402b8b090a8a007496587e910f600ac5648b0b019e0404563402b80b62c1457080571612151400e92cb0fda1f8c3f488350e962c0c04193790a7e1474583802b05fa2b1c35f96308107015c5848ae10a8a1d2c00e92cb0fda1e4c3f18083074a14fc5828b071606188444d8ab907162b5a041c05716120f84512406d803a024c06f405780da1d440028057004e10f202bcae100ae2a845858083003a0014512885b0e861d440618b0101ca4dfc03b842b084e14548938133037a10f2061d63701aa46b4385803c8107001451282090a8215145818b07161a192c0ab405780da234407e851b0186078c759814b00ad01b60028059012203540db8f1715e200140488027289e104c22f8a2500b2123c58091ad15c20414550820900da2c2c42d8083014609e475786770fd22c143d9826104462ae41418ea1052e08aa036d1ad0c0a145c75a806d02061fdc92d86d9059503f628d800a81bf04ec7ee40b78c4a0a642d484f4804f05ec15b92d7004a189c312859114c238bc14c80b72266009c0c384911dba035414885910c2a00940028a61001206843ff801107264e5c24880291d360ffc28a836706a21a1c34589990402037c25488850b560e541e8818d0af2068c07e849f10020a0c4ab905883430d8c343868b1332080418d888528cd009e89982b7004a4b5c05b859114c20a64312867d0cfe1a0444281a1035a03540a580270f5e10a20d6d63b014d068624882cb1db9067628a800a816f1644530819d07da164453082990c4e18949cb87ff001a25a41668305064a0e4c05b9466833b189c31285910bce4f7c10b417b856e0094312859102f606742f38a6101aa0dd44e28366833b05ec89982b70c4e18942c885f30b6e061c24882cb01aa02ecb02418780164b5a0bdd1330b221ffc0238812803f007c054892882ef319c4608abf069e2cba0b9ca95069a2dfa0b5c74f12d903ae07580d482d31a0c2bf402f85be00ba0abc73f0eae260a095c73d0ba631ea090c067011f0484047401b808a49dc033812a8033003400d80192b0624ba0a9c0931fba026604c88ea80ab056402a4131836a06fc0fd40018002405a06ec3851ee9026e06881ab064d01e60989524805320ec01481cf0aa24b7c28d85150a8e0134abd82a724ea158c2b091a122660024a3e86ed12020374ac18bd71316026c02d80788137001404d82e30c260a7c1b48edc81371f0c1908edc8053073c06d804d291244cc02691a124ea55ec5eb8111021215a48e192df057607d404d82c5005202ac3c085150a7e05ac18e832306120e5a04dc111238604240fa804d054e49d42b492bf2b06247c39682a101a901e6002833304a2523c19180b68013106c96b809b0012460420d80788137106c27081b28013106c11f800900f2) (ReplayFast.packedGroup 6 0xe5446b80d703aa066c4998427016a0bb201bc0051f3e003401d803501d2003c017804f05de0e5401c817f1cb643ec7ee90c721fa0a1c01b403990ee24dc00d95c2801b003c06a802f045e08b48cf930f23fe25742b088f1001a02ec70e820b04a20a5c23988d6801f00d402c814b283a3e7c17a88f10072082c007839100ba0dac22d80f4805f00bc002803b0c6a10cc028c051019a102445140cd84d602f48fd8f9e80a343e406a829702961024b02402f800a00ec31a8433005e3e7c2c084330ac6102405e83ed017602c402840bd97b243ea017c0050c6a10cc01a83c3021e02b4a0e822d0b2e43f487d82eb1dea072480185ff05de00bc86340ad821e10cc01a83c3102650bc2cd4095821e204a049c0d3013501e607c8c1e807b419c7668fbd20661344017401787da0ee2008c2ff2841002606a8009036d002e1ff80cd0169002600b800b0022163c3128009017a0e9a00bc1010015004608e80108017002c004817a8023002c00484290022109a005c0fd00120694005803d0c4a005c29f9403072a1d440cf91f10f02154427181f5012606441644017812a01640058005007a37f400b91c90266002442285b900b21c2c0aa839903624e6406b885704a100f63858546801700242a08151001232ec0e6800b00b200142a28095001202d40dc802503b64e64a018541041a0a8c03c84b50c8607d427180ac8017025402c811a8013002406c8059001600f49cc841f083604cc03983f881b3002c02c803d2c5e047404a8132807b002c061803d0c0a036475a80590c4e19bc8e5823d0016139c14c8145001216e40a140d9807a016496b8132807b002401e80d882270c240a483948013002c01280590bd21d242f380090226181408e813300e6237410b411d8186002a089c00b00120164089811b818604ca089c00b0bd2265446e829880170164002800b12d504161e180348203164402c8707002206b207ec00500b225aa07cc4d1098a3ffa07bc85503960c1a07ac0fb217204048bb40e98b0a45da072c03920ed036e107861910b617b2067c0b5090a083c03f834715920e7c7fa8e1c80ff02d403f82ea817f052c83f40b784e60a9204bc0ed07b102565338010808f2e144168d42806b00d489080470296011c17b8361008e509cb02831d008e509cb0293d9026201ac2b09298808f44cc04b8812806b44848999121006a011c090803502960ee2029c587045100d6409906300b2014c06a82912242581414b90b922ee161c2d89003050a0254114887d0f463e7c3da886f04de00d48a9409585aa0b6c1b0831721a100d604a803526ae23fc05b40bbac263c5a05bc09107ad020e0b287e910f61a7202ec05922ed003e17a919f001e08bc2b1805922664c3c8d286bd04fe0dac8bc900322ee434416f811916461f243fd912108b6471201bc2df006d014600181130141009e0f6802a80270d045b44011805212440088903004e01640288813002611347874011a266016401484910022014483180270022113482e80138b2238ba008d39700b2096c7ee82210922002401485911dba01440e180cf221601742c5801121fe046c1f68e2f023a1a8c87940118b221ffc0088013016e02eca01939924ca13d404140bb816e16443ff801300221d242f3862507060d443668542816f16443ff8013002217c49f98c430e02084a028c0511ee9028e36e81fd06aa05ca047c017001e023a045c4931281020607582ae808703bc10782c3075a010c83f406189ce111202fc1cb1881016605f87510102028c31280d5029601648d6935701f2041438580f72732017c337948f063e04b40fd820d00c219242a8808b1f5501862a8845e80bf016404080d5235a10d44bf93570ea21fdc21f82a5101a150438580f7020a052c8ec80a30952154422f864880b30204312805f004a016405d80e501b6018422280b681b7189402f80810ea2016405d80e505a60fd406d824881cb178c115837080c316442f4856101760164040814b0c4a476405185c908e215442548061016a19242a08523052600ac69d8d410dd233ca030c2b52b1a25fc03040bb80b21d4406a8625053a02ec53086f70ac204fca47819280b302043a8814b0c4a017c8ec80a3004a467493e8555011623e40f3870b05d24e641ca827d07da58bc1c386d32b4a29dc2c886490f9a01647564085a5ce2e2a040c2b70016028c0ab8011001e020401385910302146c1b38751010a106c06194270c4a035404982c126ae0c7c6fe84a9031a1134b0240bb84620b2c05d846081b703d406a40bf855e028e0a5847102cd02460b0842880f701ec681407f819a027a03dcc0f01aa0a440168a5704120244051802b00f60074236925e80f701ec051802b012234dc06a8291005a295c03f82af0a8a08346be8985131a1fa40ef8783119e4d02048c09101470d5c015409181aa01ec69b8291005a295c2478d6926ae0abc104807f012208dc3378eb50d1a0d94051893a8123035403d8d37052200b452b848f1ad201fc3fb854101b602fc0488eae81471d0c39f8d7b1afa145c45c407b8056303c68180d506ae0a440168a57055e01ec30380a31af603f440f40a3840e028c3f487ed0f061dcca458d7529ee0aac1068d69003a039419e40e38c2e1b7c0cc40d9a35a035206bc3cd0729017e17c870700be0362063c2070d5a)))) (q (q (ReplayFast.packedGroup 6 0x864007804b0212044404d8013045a016c046825d06520b8a009c00f02120864025809b00160014009805b05a1004e005800f282211cc21981090432012c04d80b9000a088411a839101960aec0d580ab0026028c0bb84ad0f964aec3dd87b90f261fac96594450305004e0af806c8017000c00590db0006002c0f588f0801708640258109005e00cc0e794110172005c01a800504420e5401c81ef0016004c00a814f01ae235c01b86bf12ba250439e85d50f7a0a3a00ac00515de18cc5988a9715a64b2c1a187e716661edc4ae954f0515004e01c800b002e004c1c0400b83de04240259411002e00d4001821903560a9c05588d70e561cb41969133003620e4048800a8027004c0a780d68027005c0028013002a08cc0c48d2b0682331200ac01303a202e400b84330006088439e803d007e00540208044807f05c40c4803f1e4900f60099419002e10cc01e8189202e00fe2ea8bf506822f6a01ec0490029004ea0c94110172005c01a84330442004c01f812e80730e54a0c804b282202e400b80350866088410c82bb030a067c2518039007a004c0978381007f00fc00a82330093175480b403f800a07fc0d387910f1a1ee43f3946d007e2f4464e85d5051d00fe0ff81a70f221ee43c5883d0f2a1e3400680050742056c0e3803f128234ac45a9219085a11a491a8d12807f1cf401f828f1c6e2fd201fc73d0742038c1878fd2802700fc02480131701012609e8086807f088401f8045027a03aa022c34516b500fe0b7873f007e005411980418baa4b1201fc73f260900f626d832a8073001401c8aeb16622a4c5058b2a807300dc01c8aef152e1d141b640398e7a175414787b911221fac01c933d15d100e62ea873d25964cf45484037802a2aa454e8a0b155d005e00b803585ea00ce001822d01aa570c04b4017a266000c00b8166805f0bbcb29839907b2159404d9474802f47ec2b2804f0212012ca088219002e00cc0e7800301aa0a440888fdd014e00bc1ca800301aa0a440cb84a300ea18e401640338866000c88482eb000a246a017c02d03ea3b0a00dc0d5053e01cc03884a30575005e06a829f009e0424a088fdd0006029c2a7800301aa0a4408880a7005a037c761401189ce227a006c00300360034a0e8166801b003400d8059006a0f0c00884bf000a3e7c00180e901f658144ad82fb0b0203948134011802200bc00b401180360354148800d006a00cc357801120c23ef4266802c806700d41e18003001a256cb02801b00b2419401c82f705d200f2006c00d01aa000c01b80330442006c01a960507860a5c3bc90b906be0a1400b400d81aa000c01b80330442006c00680352c0a513414b866f1b620d7c00b400d81aa000c01b80330442006c0069605052e36c45f58a9f002e0f141af85f90b5e2ffa01bc00f006e00e6084821b003603541b0809306d20a7c1cc82c7072100de11080032c0900be00d8059066a02b40284027996a03b41278111009201f4038825c8037000c409801b21f2009c0b8804f2005009e0018f168037006c219802722ed006e015801b2866013c006802f006e49ec8bb85d7154900de08291211f3e116c019c43322ed00be0829121005e10cc07984d10e3100be2a2801b020a4484084811100965064a08890100f2017c272853f04cd006e0018812802f00d406a80ed052207cc0018005044a43e478b805908120da41b390ad006645dc83182d506160c5c18e82fb048e091402990d1057642e408687a30b621ed43e2886f04da18c48a9836b059e45aa007c00302cd002e129816b1589000e0a58003001e002c98d80b48017023c0058277041e18640018c13032a1d7c1b7400f8016083c3a78003001e018c00b810b003657244e4838b0275006e00180630a8a02642fd8fdc801f000c002891b0866005c0079108802f042c005820f0006018c047810f08664c6c13b801b2856011409393950142158c2b28169116a04e4058832f014a0a84afe400f801610cc00180051236040c047810f00064c6c3a78067043e0c1453e8cc68017000c2198017005e003c005810f006e43e42c081f2805f00bc001800f007201949fb8ff500d2083c02084e900ba041c0a3803e80bb01040018065090a001403f808b019d01060018065090a00142f689410926036a01fc041120100e60018037002f094c00b4037818614da00bc10f001e000c0028b67005634fc01f8017123500be007800300ee03ec231802f021e10cc01b8b67093a00ac69f881b007e037486e87f501c100de0018252802f000c129800f0a8a005c094402f821e000c007806500d258e4017808f006e10cc45681f2806f03bcb21890d24b603c4445835309e20272017c00f00ca01a40019639013d005e3858b66801f000c98d400d800a00ec006800f00b2228c007800d02960fb4b02400f801a001401d800f005e005c63a402f801a0252010c6cb0dae0e52007c02f001a204c0618bba801b10cc0078035005e1a4400694330072043c02782ef20060174010817f08e600da02ec3c321fa0bac06490c68073001406a800f286603b401a83c3005e00e400d81270006002c45a82a1111234f201cc0d5001e0034ae18039000a3e7c017803b017a0bbc19b817e80730a5c05d4037801e001406a80ed006a0f0c01780370172044408791fb0096158c4ae80bb0fe2) (q (ReplayFast.packedGroup 5 0x2fc0698a3701de25e4107805903760c9c0ac8cf725be015c159814d03f2153c1bf401b802a0034679848919ea02fc0e78015001a33cc2448cf5017e02e40008cff0ba62b7c107805916e607fc0958ccb003610b400e8cf9033e090c80b801502460bdc794401d8312486464281a88037083c91a95a90e4e18349bc949f04ca090a000c01500b215143a596330a7e006c05f80ef008628dc376815900c208c419c805b013200740008cf2803b006c107853f002a02fc37696330e9603bc51b81590552527c12181850a8a0184118805b01320ce405c804300b20cd45b895ad0fda1e4c0d480010039006eb1984fd002a0cd400680050166006c244802b19e601ec3a2882c80371514b1984fd002a0cd45798cf50e8a011a00bc00d0006532489a40158016083c00188f1002a006c00b80212712009c084820f01aa0a7c0178d7f00660434069806f022d00ce00180190006029c28e8d7f0e3e0942017c003014e083c2a2874b089214fc37880c10032139c41f82cc804f000c013800c8043006c00b8003001a4b7c010802786a609e4a5b854502a5008621980170036005410780d5053e07241848021071604d4171402181aa0a7c1f692df000a04246b98caf0cde222c032891b2211005e00180a70a2a10cc084801b002a083c002802901aa0a440168017048202440138c9703e6216c31a85d7004246042639016804310cc89a40178006029c00a80d5000a0bec01485150212086c107801704ce0cbc25c853f142215b4048847d00e602ac08681130731005e00180a7002a0354148802d0052006c00b80270545005e00180a70052003400280d505224d5c016846f002d006e10780150436000c00d806b21b60084126920700460062010c74f002a006c035820f15920a7c10e8291005a000c86d895305863f6c75a821b00ca325c56285fb004658c401085ee803700545648fdb1d6a1d3c00180c5108203541488225096200b44a981c900ca2b1464b40178392225a00ac0031db9004e19a8c0719f6004c2a28afb1aca081c2a08d3d0d0a3572009c01319f60cd40408b8d04060eac3f48783002a0d7c57d8cad027a056c0f2849709fa2eec52a4015971a33ec19a808118e60e64487853f1ab9004e1b48d63010233ec009838f171a199c57d401385f20ba46b180811aca192c86982f72032046419a8cfb02ca1fa443d82d5135a26bc60380130712336c57d86c529f2081c4c98175010619d433985cf0bb20e6c15c401385f20bdc6b180811aca192c80c8b8d027a2bea005c00f0222004c0058005045a47ec02d838b071e15842b19439066614fc09240138026507400740138016) (ReplayFast.packedGroup 4 0x124c005801500b2000c01392df27b630f400b895b01ce1ca41cc839505d20dac16c89670f921f1c3fd87a9238a212c781828504ae3a841f69086804f0074000801500064de4010845e803b00540018005001e0074009802725be117a013c01d002a0014009800f00160164001854f25be005c032895b01aa01841ca803b016e074a00ec01d000a00547ed831101024f6c007937901ee0086391804c803b151c00a8fdb06ce003c2a78015072a346c0cf80a9054a0c8415d401b86d20052000c001000a006c48d80268037007400d8001002a0cd40068aff0042212405f87ed0f2602e457f85411aaa541c5c84027803a150400d8b71002a0cd497487171f6d007600d8001001a00740108027005634ec10386c314925792013c00d00020074010801b002a0cd42448af31a8e081c3428bfe8043352c2448d40803b0004002802112360072010c0010042005405f86ed07ba02e400d8335136e2bfc6b08d671092031c3f68d5b0f260fcc0eb8b910312573c6aa401d80020074010c015017e1bb451b80ef041e1d3c56485470376015200ec015017e1bb451b80b901de006c000820f066a007401080d301121fdc06a402196e2021200ec1a30a32196c38b8520803700040068cf315be33fc24485d319ea006c09b95670a82005405f86ed002a))) (q (ReplayFast.packedGroup 3 0xc0b3820f001604241be8015283a58cc00180290e96016400c800d000e000406a859b016a001433788dd06ed001606a8291005a58cc0148001016a001427082a2800f3f6c006800b0006083c00c8015283a58cc014874b00b2166c2138011000e093c46e82308023000cb198029084e1454002c53f2c661d2c00280d510121fdc199801f11c20044018400d801658cc61e80148003005400280010025002e001800d002e024400a8fdb00360d9c17c800b041e01642a3801d0a9e1454014859b01aa0e5400c95d71a36257c36c8275114d007600b8015001a000c9bc80210855005e0b6800d8006059c006801d0002) (q (ReplayFast.packedGroup 1 0xc3a78fdb15921504000811501fe21040b1400b801e00940848005064e03446d18014800f0094002820b0006487400a80d500460d841c480ae800b) (ReplayFast.packedGroup 0 0x482af000e002c00285450416)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35000 : (runProg 6 (evenMask 217) (s35000,get4 s35000 0) p35000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h52 h76 h84 h86 h88 h94 h96 h102 h104 h106 h110 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u46 := (R u110 Z2348 110)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s35000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R Z7153 u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z760 15),Z4688,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1819,(R (R Z5375 u86 86) u106 106),Z1819,Z1819⟩,⟨(R u127 Z2834 127),Z6050,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u20 Z161 20),Z3863,(R (R Z7340 u52 52) u116 116),(R u20 Z161 20)⟩,⟨Z1075,(R Z4907 u76 76),Z1075,Z1075⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5566 u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3050 127),Z6623,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4166,Z7677,(R Z377 u24 24)⟩,⟨(R u94 Z1331 94),(R (R Z5021 u76 76) u102 102),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2245,(R (R Z5717 u96 96) u102 102),Z2245,Z2245⟩,⟨(R u94 Z3218 94),Z6842,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z590,(R Z4522 u96 96),(R (R Z7840 u52 52) u116 116),Z590⟩,⟨(R u94 Z1483 94),(R Z5147 u96 96),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2541,(R Z5804 u102 102),Z2541,Z2541⟩,⟨Z3433,Z6996,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,Z7192,(R u65 Z29 65)⟩,⟨Z864,(R Z4738 u76 76),Z864,Z864⟩,⟨Z1859,(R (R Z5397 u86 86) u106 106),Z1859,Z1859⟩,⟨(R (R Z2884 u24 24) u52 52),Z6131,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z213 1),(R Z3974 u76 76),Z7424,(R u1 Z213 1)⟩,⟨Z1181,(R (R (R Z4943 u76 76) u86 86) u102 102),Z1181,Z1181⟩,⟨(R Z2055 u48 48),(R Z5607 u96 96),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R Z3096 u52 52),Z6716,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4284 u86 86),(R (R (R Z7751 u52 52) u104 104) u116 116),(R u1 Z426 1)⟩,⟨Z1377,(R (R Z5041 u76 76) u106 106),Z1377,Z1377⟩,⟨Z2313,(R (R Z5737 u96 96) u106 106),Z2313,Z2313⟩,⟨(R u63 Z3247 63),(R (R Z6875 u52 52) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,(R Z4561 u106 106),Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5165 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2633 113),Z5827,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3467,(R Z7020 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,Z7233,(R u65 Z62 65)⟩,⟨Z937,(R Z4796 u86 86),Z937,Z937⟩,⟨(R Z1918 u102 102),(R Z5447 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2956 113),(R (R Z6223 u52 52) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z263,(R Z4050 u76 76),(R (R Z7486 u52 52) u116 116),Z263⟩,⟨Z1265,(R Z4977 u76 76),Z1265,Z1265⟩,⟨Z2139,(R Z5637 u106 106),Z2139,Z2139⟩,⟨(R u63 Z3125 63),(R (R Z6745 u52 52) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z475,(R Z4342 u106 106),(R Z7781 u104 104),Z475⟩,⟨Z1400,(R Z5080 u86 86),Z1400,Z1400⟩,⟨(R u112 (R u110 Z2378 110) 112),(R Z5760 u102 102),(R u112 (R u110 Z2378 110) 112),(R u112 (R u110 Z2378 110) 112)⟩,⟨(R u63 Z3269 63),(R Z6910 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4596 u102 102) u106 106),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5317 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z5855,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3539,Z7058,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R Z7273 u104 104),(R u1 Z104 1)⟩,⟨(R (R (R u20 Z996 20) u24 24) u52 52),Z4877,(R (R (R u20 Z996 20) u24 24) u52 52),(R (R (R u20 Z996 20) u24 24) u52 52)⟩,⟨(R Z1950 u46 46),(R (R Z5533 u96 96) u102 102),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3006,(R (R Z6482 u52 52) u116 116),Z3006,Z3006⟩⟩,⟨⟨Z300,(R Z4112 u76 76),Z7651,Z300⟩,⟨Z1302,(R (R (R Z5003 u76 76) u96 96) u102 102),Z1302,Z1302⟩,⟨Z2217,(R Z5688 u106 106),Z2217,Z2217⟩,⟨Z3188,Z6784,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z550 79),(R Z4472 u96 96),Z7810,(R u79 Z550 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5120 u106 106),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2525 113),Z5782,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3366,Z6961,Z3366,Z3366⟩⟩,⟨⟨(R u15 Z737 15),Z4630,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1786,(R Z5351 u86 86),Z1786,Z1786⟩,⟨Z2777,Z5915,Z2777,Z2777⟩,⟨Z3596,Z7117,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3661,Z7158,(R u1 Z12 1)⟩,⟨(R u15 Z766 15),Z4700,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1825,(R Z5380 u86 86),Z1825,Z1825⟩,⟨(R u127 Z2846 127),Z6070,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3873,Z7361,(R (R Z188 u76 76) u84 84)⟩,⟨Z1095,(R (R Z4912 u76 76) u102 102),Z1095,Z1095⟩,⟨Z2033,Z5572,Z2033,Z2033⟩,⟨(R u127 Z3061 127),Z6655,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4184,(R (R Z7685 u52 52) u116 116),(R u88 Z382 88)⟩,⟨Z1338,(R (R Z5026 u76 76) u102 102),Z1338,Z1338⟩,⟨Z2252,(R (R Z5722 u96 96) u102 102),Z2252,Z2252⟩,⟨(R u110 (R u94 Z3222 94) 110),(R (R Z6853 u52 52) u116 116),(R u110 (R u94 Z3222 94) 110),(R u110 (R u94 Z3222 94) 110)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4532 u96 96),(R (R Z7847 u52 52) u116 116),(R u15 Z622 15)⟩,⟨(R u94 Z1532 94),Z5151,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u49 Z2549 49),(R Z5809 u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3439,(R (R Z7006 u52 52) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3704,Z7197,(R u65 Z34 65)⟩,⟨Z889,(R (R Z4744 u76 76) u106 106),Z889,Z889⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5402 u86 86) u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6159 u52 52) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4008 u96 96),Z7432,(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4947 u76 76) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2104,Z5611,Z2104,Z2104⟩,⟨Z3107,Z6723,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z441 65),(R Z4294 u86 86),(R (R Z7756 u52 52) u116 116),(R u65 Z441 65)⟩,⟨Z1387,(R Z5046 u76 76),Z1387,Z1387⟩,⟨(R Z2319 u46 46),(R Z5742 u96 96),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3252 127),Z6884,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4570,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5170,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2645 u116 116),Z5836,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3493,Z7026,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7249,(R u65 Z66 65)⟩,⟨Z962,(R Z4831 u106 106),Z962,Z962⟩,⟨Z1925,(R Z5459 u96 96),Z1925,Z1925⟩,⟨Z2976,Z6302,Z2976,Z2976⟩⟩,⟨⟨Z270,(R Z4074 u76 76),(R (R Z7575 u52 52) u116 116),Z270⟩,⟨Z1280,(R Z4983 u76 76),Z1280,Z1280⟩,⟨Z2146,Z5650,Z2146,Z2146⟩,⟨(R u127 Z3151 127),Z6755,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z491,Z4364,(R (R Z7788 u52 52) u116 116),Z491⟩,⟨Z1404,(R Z5085 u86 86),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5766,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),Z6917,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4604 u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1734,(R Z5330 u86 86),Z1734,Z1734⟩,⟨Z2753,Z5862,Z2753,Z2753⟩,⟨Z3560,Z7070,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3831,Z7278,(R u65 Z118 65)⟩,⟨Z1032,(R Z4883 u106 106),Z1032,Z1032⟩,⟨Z1981,(R Z5540 u96 96),Z1981,Z1981⟩,⟨(R Z3014 u106 106),Z6547,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4126 u86 86),(R (R Z7657 u52 52) u116 116),(R u79 Z328 79)⟩,⟨(R u94 Z1315 94),(R (R Z5007 u76 76) u96 96),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2224,Z5696,Z2224,Z2224⟩,⟨(R (R Z3201 u30 30) u46 46),Z6791,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4480 u102 102),Z7817,(R u79 Z557 79)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5126,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2529 113),(R (R Z5789 u102 102) u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,Z6972,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z743 79),Z4646,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1796,(R Z5360 u86 86),Z1796,Z1796⟩,⟨Z2790,Z5955,Z2790,Z2790⟩,⟨Z3616,Z7132,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R (R Z7164 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4708,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1833,(R (R Z5384 u86 86) u102 102),Z1833,Z1833⟩,⟨(R u127 Z2852 127),Z6082,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3877,Z7376,(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,(R Z4916 u76 76),Z1129,Z1129⟩,⟨Z2040,Z5586,Z2040,Z2040⟩,⟨Z3071,(R (R Z6678 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u88 Z393 88),(R Z4262 u86 86),Z7740,(R u88 Z393 88)⟩,⟨Z1356,(R Z5030 u76 76),Z1356,Z1356⟩,⟨Z2262,(R Z5727 u96 96),Z2262,Z2262⟩,⟨(R u63 Z3234 63),Z6861,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4546 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),Z5156,(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨(R u113 Z2573 113),(R Z5817 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3455,Z7010,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z7217,(R u1 Z38 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4752 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1880,(R Z5407 u86 86),Z1880,Z1880⟩,⟨(R u49 Z2932 49),Z6186,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4016 u102 102),(R (R Z7458 u52 52) u116 116),(R u65 Z237 65)⟩,⟨Z1235,(R Z4964 u76 76),Z1235,Z1235⟩,⟨Z2109,(R (R Z5618 u102 102) u106 106),Z2109,Z2109⟩,⟨Z3116,Z6729,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z450 65),(R Z4308 u86 86),Z7761,(R u65 Z450 65)⟩,⟨Z1392,(R Z5055 u76 76),Z1392,Z1392⟩,⟨(R u110 Z2328 110),(R Z5750 u96 96),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3257 127),(R Z6894 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),Z4580,(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5176 u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2707 49),(R Z5841 u106 106),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3505,(R (R Z7034 u52 52) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,Z7255,(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R Z4861 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R Z5491 u106 106),Z1931,Z1931⟩,⟨Z2984,(R (R Z6339 u52 52) u116 116),Z2984,Z2984⟩⟩,⟨⟨Z275,(R (R Z4086 u76 76) u102 102),(R (R (R Z7615 u52 52) u104 104) u116 116),Z275⟩,⟨Z1286,(R Z4989 u76 76),Z1286,Z1286⟩,⟨Z2156,(R Z5658 u96 96),Z2156,Z2156⟩,⟨(R u127 Z3162 127),(R (R Z6761 u52 52) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4432,(R Z7798 u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1408 20),(R Z5093 u102 102),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z5771 u106 106),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z6925 u104 104),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4614 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1754,(R (R Z5341 u86 86) u96 96),Z1754,Z1754⟩,⟨Z2766,Z5872,Z2766,Z2766⟩,⟨Z3575,(R Z7100 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3848,Z7286,(R u65 Z129 65)⟩,⟨Z1048,Z4889,Z1048,Z1048⟩,⟨Z2001,Z5546,Z2001,Z2001⟩,⟨Z3018,Z6563,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),(R Z4148 u96 96),Z7662,(R u79 Z340 79)⟩,⟨(R u94 Z1320 94),(R (R Z5012 u76 76) u102 102),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2235,Z5707,Z2235,Z2235⟩,⟨(R u110 Z3209 110),Z6820,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z579,Z4504,(R (R (R Z7824 u52 52) u104 104) u116 116),Z579⟩,⟨(R Z1469 u30 30),Z5136,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2533 113),(R Z5794 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z6976,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z748 79),(R Z4656 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1808,(R (R (R Z5366 u86 86) u96 96) u106 106),Z1808,Z1808⟩,⟨(R (R Z2803 u86 86) u102 102),Z6011,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3620,(R Z7138 u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3686,(R (R Z7171 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4732,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1844 u52 52),(R (R Z5390 u86 86) u106 106),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2880 u52 52),Z6094,(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u1 Z199 1),Z3881,(R (R Z7389 u52 52) u116 116),(R u1 Z199 1)⟩,⟨(R u88 Z1158 88),(R (R Z4938 u76 76) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2049,(R (R Z5601 u96 96) u106 106),Z2049,Z2049⟩,⟨(R Z3092 u52 52),(R (R Z6707 u52 52) u116 116),(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4276 u86 86),(R (R Z7745 u52 52) u116 116),(R u1 Z414 1)⟩,⟨Z1370,(R (R Z5036 u76 76) u106 106),Z1370,Z1370⟩,⟨Z2276,(R (R Z5732 u96 96) u106 106),Z2276,Z2276⟩,⟨(R u63 Z3239 63),(R Z6867 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4554 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R Z5160 u102 102),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u113 Z2577 113),(R Z5822 u106 106),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3462,Z7015,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3724,Z7229,(R u1 Z42 1)⟩,⟨(R u20 Z922 20),(R Z4761 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1896,(R Z5417 u86 86),Z1896,Z1896⟩,⟨(R u113 Z2947 113),(R Z6207 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,Z4026,(R (R (R Z7471 u52 52) u104 104) u116 116),Z247⟩,⟨Z1259,(R (R Z4970 u76 76) u102 102),Z1259,Z1259⟩,⟨(R Z2133 u106 106),Z5627,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3121 u116 116),Z6738,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z460,Z4330,Z7768,Z460⟩,⟨(R u20 Z1396 20),(R Z5075 u86 86),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2340,(R Z5755 u102 102),Z2340,Z2340⟩,⟨Z3264,Z6905,Z3264,Z3264⟩⟩,⟨⟨(R u94 Z705 94),Z4588,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5181,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2732 113),(R Z5850 u106 106),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3531,Z7041,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3816,Z7264,(R u1 Z89 1)⟩,⟨(R u20 Z978 20),(R Z4871 u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1940,Z5502,Z1940,Z1940⟩,⟨Z2995,Z6462,Z2995,Z2995⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4096 u76 76) u106 106),(R Z7645 u104 104),(R (R Z296 u86 86) u102 102)⟩,⟨Z1291,(R (R Z4995 u76 76) u106 106),Z1291,Z1291⟩,⟨Z2191,Z5667,Z2191,Z2191⟩,⟨(R u127 Z3166 127),Z6771,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z512,Z4446,Z7803,Z512⟩,⟨(R u20 Z1412 20),Z5113,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2511 49),Z5777,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3324,(R Z6939 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R Z4622 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1762 u106 106),(R Z5346 u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2771,Z5887,Z2771,Z2771⟩,⟨Z3591,(R Z7111 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3859,(R (R Z7304 u52 52) u116 116),(R u20 Z149 20)⟩,⟨(R Z1070 u86 86),Z4895,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2019,(R (R Z5552 u102 102) u106 106),Z2019,Z2019⟩,⟨(R u63 Z3025 63),(R Z6602 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4156 u102 102),(R (R (R Z7670 u52 52) u104 104) u116 116),(R u79 Z346 79)⟩,⟨(R u94 Z1327 94),(R Z5016 u76 76),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R Z2240 u111 111),(R Z5712 u96 96),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u110 (R u94 Z3213 94) 110),(R (R Z6826 u52 52) u116 116),(R u110 (R u94 Z3213 94) 110),(R u110 (R u94 Z3213 94) 110)⟩⟩,⟨⟨Z586,(R Z4514 u96 96),(R (R (R Z7831 u52 52) u104 104) u116 116),Z586⟩,⟨(R u94 Z1479 94),(R (R Z5141 u96 96) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2537 113),(R (R Z5799 u102 102) u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,Z6981,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z754 79),Z4674,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1814,(R (R Z5371 u86 86) u96 96),Z1814,Z1814⟩,⟨(R u63 Z2814 63),Z6030,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3637,Z7146,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R (R (R Z7155 u52 52) u104 104) u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z4690,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1820,(R Z5376 u86 86),Z1820,Z1820⟩,⟨(R u127 Z2837 127),Z6054,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z163,Z3864,Z7341,Z163⟩,⟨Z1082,(R Z4908 u76 76),Z1082,Z1082⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5569 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3051 127),(R (R (R Z6642 u52 52) u104 104) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4168,(R (R Z7679 u52 52) u116 116),(R Z378 u24 24)⟩,⟨(R u94 Z1332 94),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2246,(R (R (R Z5718 u96 96) u102 102) u106 106),Z2246,Z2246⟩,⟨(R u110 (R u94 Z3219 94) 110),(R (R Z6845 u52 52) u116 116),(R u110 (R u94 Z3219 94) 110),(R u110 (R u94 Z3219 94) 110)⟩⟩,⟨⟨Z591,(R Z4524 u96 96),(R (R Z7841 u52 52) u116 116),Z591⟩,⟨Z1491,(R Z5148 u102 102),Z1491,Z1491⟩,⟨(R u49 Z2546 49),(R Z5805 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,(R (R Z6998 u52 52) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3697,Z7193,(R u65 Z30 65)⟩,⟨(R u20 Z875 20),(R (R Z4740 u76 76) u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5398 u86 86) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2885 u24 24) u52 52),Z6139,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z218,(R Z3976 u76 76),Z7426,Z218⟩,⟨(R u88 Z1218 88),(R (R Z4944 u76 76) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2056 u48 48),(R Z5608 u102 102),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z3097 u52 52),Z6719,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4286 u86 86) u106 106),(R Z7752 u104 104),(R u65 Z434 65)⟩,⟨Z1381,(R Z5042 u76 76),Z1381,Z1381⟩,⟨(R Z2316 u46 46),(R Z5738 u96 96),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3248 127),Z6876,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,(R Z4563 u106 106),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5166,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2634 113),Z5830,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,(R Z7021 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,(R (R Z7235 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z943,(R Z4815 u96 96),Z943,Z943⟩,⟨(R Z1919 u102 102),(R Z5454 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2958 113),Z6226,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z267,(R (R Z4058 u76 76) u86 86),(R (R Z7487 u52 52) u116 116),Z267⟩,⟨Z1268,(R (R Z4980 u76 76) u96 96),Z1268,Z1268⟩,⟨Z2140,Z5642,Z2140,Z2140⟩,⟨(R u63 Z3127 63),Z6747,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z478,(R Z4344 u106 106),Z7782,Z478⟩,⟨Z1401,(R (R Z5081 u86 86) u106 106),Z1401,Z1401⟩,⟨(R u110 Z2384 110),(R Z5761 u106 106),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3271 63),Z6912,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4598 u102 102),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1712,(R (R Z5318 u86 86) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2744 113),Z5856,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3540,Z7062,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R (R (R Z7275 u52 52) u104 104) u116 116),(R u65 Z115 65)⟩,⟨Z1023,Z4878,Z1023,Z1023⟩,⟨Z1977,(R Z5534 u96 96),Z1977,Z1977⟩,⟨Z3009,Z6487,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z308 15),(R Z4116 u76 76),Z7652,(R u15 Z308 15)⟩,⟨Z1303,(R (R Z5004 u76 76) u96 96),Z1303,Z1303⟩,⟨Z2218,(R Z5690 u106 106),Z2218,Z2218⟩,⟨(R Z3198 u46 46),Z6785,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z551 79),Z4474,Z7811,(R u79 Z551 79)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5121,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2526 113),Z5786,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,Z6963,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z739 15),Z4640,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1787,(R (R Z5352 u86 86) u96 96),Z1787,Z1787⟩,⟨Z2778,Z5931,Z2778,Z2778⟩,⟨Z3613,Z7129,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3663,(R (R Z7160 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),Z4701,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1827,(R Z5381 u86 86),Z1827,Z1827⟩,⟨(R u127 Z2847 127),Z6071,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z189 u76 76),Z3874,(R (R Z7367 u52 52) u116 116),(R Z189 u76 76)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4913 u76 76),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2034,Z5575,Z2034,Z2034⟩,⟨(R u127 Z3062 127),(R (R Z6663 u52 52) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4188,(R (R Z7686 u52 52) u116 116),(R u88 Z385 88)⟩,⟨Z1341,(R (R Z5027 u76 76) u102 102),Z1341,Z1341⟩,⟨Z2256,(R (R Z5723 u96 96) u102 102),Z2256,Z2256⟩,⟨(R u110 (R u94 Z3223 94) 110),(R Z6856 u104 104),(R u110 (R u94 Z3223 94) 110),(R u110 (R u94 Z3223 94) 110)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4534 u96 96),Z7848,(R u15 Z632 15)⟩,⟨(R u94 Z1533 94),Z5152,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2550 49),(R Z5810 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3451,Z7007,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3706,(R (R Z7199 u52 52) u116 116),Z35⟩,⟨Z910,(R Z4745 u76 76),Z910,Z910⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5403 u86 86),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2912,Z6163,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z227 65),Z4010,Z7433,(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4949 u76 76) u86 86),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2105,Z5612,Z2105,Z2105⟩,⟨Z3109,(R Z6724 u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u65 Z446 65),(R Z4296 u86 86),Z7757,(R u65 Z446 65)⟩,⟨Z1388,(R Z5048 u76 76),Z1388,Z1388⟩,⟨Z2321,(R Z5744 u96 96),Z2321,Z2321⟩,⟨(R u127 Z3253 127),Z6889,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),Z4572,(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5171,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2700,Z5837,Z2700,Z2700⟩,⟨Z3495,(R (R Z7028 u52 52) u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R Z7250 u104 104),(R u65 Z67 65)⟩,⟨(R Z964 u84 84),(R (R Z4852 u96 96) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1927,(R Z5462 u96 96),Z1927,Z1927⟩,⟨Z2977,Z6314,Z2977,Z2977⟩⟩,⟨⟨Z271,(R (R Z4078 u76 76) u96 96),Z7576,Z271⟩,⟨Z1282,(R (R Z4984 u76 76) u106 106),Z1282,Z1282⟩,⟨Z2150,(R Z5653 u96 96),Z2150,Z2150⟩,⟨(R u127 Z3152 127),Z6756,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z502,Z4368,(R (R Z7794 u52 52) u116 116),Z502⟩,⟨(R u20 Z1405 20),(R Z5086 u86 86),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5767,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6922,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u110 Z715 110),(R Z4609 u102 102),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1735,(R (R Z5333 u86 86) u106 106),Z1735,Z1735⟩,⟨Z2757,Z5866,Z2757,Z2757⟩,⟨Z3561,(R (R Z7079 u52 52) u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3832,(R (R Z7280 u52 52) u116 116),(R u65 Z126 65)⟩,⟨Z1037,(R Z4884 u106 106),Z1037,Z1037⟩,⟨Z1984,(R Z5542 u102 102),Z1984,Z1984⟩,⟨(R Z3015 u106 106),Z6551,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4140,Z7658,(R u79 Z331 79)⟩,⟨Z1316,(R (R Z5009 u76 76) u96 96),Z1316,Z1316⟩,⟨Z2225,Z5697,Z2225,Z2225⟩,⟨(R (R Z3202 u30 30) u46 46),(R (R Z6815 u52 52) u116 116),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R Z562 u76 76),Z4484,(R (R (R Z7820 u52 52) u104 104) u116 116),(R Z562 u76 76)⟩,⟨Z1447,Z5128,Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R Z5790 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,Z6973,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z744 79),Z4648,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1797,(R (R Z5363 u86 86) u96 96),Z1797,Z1797⟩,⟨(R Z2800 u102 102),Z5962,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3617,(R (R Z7134 u52 52) u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z7165,(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4724,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1836,(R (R Z5387 u86 86) u102 102),Z1836,Z1836⟩,⟨Z2855,Z6083,Z2855,Z2855⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3878,(R (R (R Z7380 u52 52) u104 104) u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1153 u24 24),(R Z4918 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2042,(R Z5591 u106 106),Z2042,Z2042⟩,⟨Z3074,(R (R Z6679 u52 52) u116 116),Z3074,Z3074⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4270 u86 86) u96 96),(R Z7741 u104 104),(R u88 Z396 88)⟩,⟨Z1364,(R Z5031 u76 76),Z1364,Z1364⟩,⟨(R Z2264 u48 48),(R Z5729 u96 96),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u63 Z3235 63),Z6862,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4548 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R Z5157 u102 102),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u113 Z2574 113),(R Z5818 u106 106),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3456,Z7011,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3718,(R Z7220 u104 104),(R u1 Z39 1)⟩,⟨(R Z914 u84 84),Z4758,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1892,(R Z5409 u86 86),Z1892,Z1892⟩,⟨(R u113 Z2940 113),Z6194,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4018,Z7459,(R u65 Z238 65)⟩,⟨Z1241,(R Z4966 u76 76),Z1241,Z1241⟩,⟨Z2121,(R Z5622 u102 102),Z2121,Z2121⟩,⟨(R Z3118 u116 116),Z6731,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4310 u86 86),Z7762,(R u65 Z452 65)⟩,⟨Z1393,(R Z5056 u76 76),Z1393,Z1393⟩,⟨(R u110 Z2329 110),(R Z5752 u96 96),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3259 127),Z6895,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z702,Z4582,Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5177 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2719 49),(R Z5842 u106 106),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3510,(R (R Z7035 u52 52) u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,Z7256,(R u65 Z71 65)⟩,⟨Z969,Z4863,Z969,Z969⟩,⟨Z1934,(R Z5493 u106 106),Z1934,Z1934⟩,⟨Z2989,(R (R Z6439 u52 52) u116 116),Z2989,Z2989⟩⟩,⟨⟨Z284,(R (R Z4088 u76 76) u102 102),(R (R Z7631 u52 52) u116 116),Z284⟩,⟨Z1287,(R Z4990 u76 76),Z1287,Z1287⟩,⟨(R Z2158 u46 46),(R Z5661 u96 96),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u127 Z3163 127),Z6762,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4436 u102 102),(R (R (R Z7800 u52 52) u104 104) u116 116),(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1409 20),(R Z5104 u96 96),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u112 (R u110 Z2496 110) 112),(R Z5772 u106 106),(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3317,(R (R Z6929 u52 52) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z727 15),(R Z4616 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5342 u86 86),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2767,Z5875,Z2767,Z2767⟩,⟨Z3577,(R (R Z7104 u52 52) u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3849,(R (R Z7290 u52 52) u116 116),(R u65 Z130 65)⟩,⟨Z1063,Z4891,Z1063,Z1063⟩,⟨Z2002,Z5548,Z2002,Z2002⟩,⟨(R u63 Z3019 63),Z6579,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4153 u102 102),(R (R Z7664 u52 52) u116 116),(R u79 Z341 79)⟩,⟨(R u94 Z1321 94),(R Z5013 u76 76),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R Z2236 u111 111),(R (R Z5708 u96 96) u102 102),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u94 Z3210 94),Z6821,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z580,Z4506,(R Z7825 u104 104),Z580⟩,⟨(R Z1470 u30 30),(R Z5138 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2534 113),(R Z5795 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,Z6977,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z749 79),(R Z4664 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1809,(R (R Z5367 u86 86) u96 96),Z1809,Z1809⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6018 u52 52) u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3632,Z7139,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3690,Z7172,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4733 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1846,(R Z5391 u86 86),Z1846,Z1846⟩,⟨(R (R Z2881 u24 24) u52 52),Z6095,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z200 1),Z3882,(R (R Z7395 u52 52) u116 116),(R u1 Z200 1)⟩,⟨(R u88 Z1159 88),(R (R Z4939 u76 76) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2051 u48 48),(R Z5603 u96 96),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z3093 u52 52),Z6713,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4278 u86 86) u102 102),Z7746,(R u1 Z415 1)⟩,⟨Z1371,(R (R Z5037 u76 76) u106 106),Z1371,Z1371⟩,⟨(R u112 Z2285 112),(R (R Z5733 u96 96) u106 106),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u63 Z3241 63),(R Z6868 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4556 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,(R Z5162 u102 102),Z1553,Z1553⟩,⟨(R Z2593 u116 116),Z5823,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3463,(R Z7016 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3725,Z7230,(R u1 Z43 1)⟩,⟨(R u20 Z925 20),Z4762,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1897,(R Z5424 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2952 113),Z6210,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z250,Z4040,(R Z7472 u104 104),Z250⟩,⟨Z1260,(R Z4971 u76 76),Z1260,Z1260⟩,⟨(R Z2134 u106 106),Z5630,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3122 u116 116),Z6740,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z471,Z4332,(R (R Z7773 u52 52) u116 116),Z471⟩,⟨Z1397,(R (R Z5077 u86 86) u96 96),Z1397,Z1397⟩,⟨Z2341,(R Z5756 u102 102),Z2341,Z2341⟩,⟨(R u63 Z3265 63),Z6907,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4590 u102 102),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5182,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2733 113),(R Z5851 u106 106),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3533,Z7043,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R Z7265 u104 104),(R u1 Z91 1)⟩,⟨(R u20 Z984 20),(R Z4874 u102 102),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1943,(R Z5510 u96 96),Z1943,Z1943⟩,⟨Z2998,(R Z6465 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4098 u76 76),Z7646,(R (R Z297 u86 86) u102 102)⟩,⟨Z1296,(R Z5000 u76 76),Z1296,Z1296⟩,⟨Z2211,Z5669,Z2211,Z2211⟩,⟨Z3175,(R Z6772 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z518 15),Z4460,(R (R Z7805 u52 52) u116 116),(R u15 Z518 15)⟩,⟨Z1413,(R Z5116 u96 96),Z1413,Z1413⟩,⟨(R u49 Z2514 49),Z5778,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,Z6941,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),(R Z4624 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5347 u86 86),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2773,Z5895,Z2773,Z2773⟩,⟨Z3593,Z7112,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3860,Z7306,(R u20 Z158 20)⟩,⟨(R Z1071 u86 86),Z4896,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2022,(R Z5557 u102 102),Z2022,Z2022⟩,⟨(R u63 Z3037 63),Z6607,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z353,Z4158,(R Z7671 u104 104),Z353⟩,⟨Z1328,(R Z5018 u76 76),Z1328,Z1328⟩,⟨(R Z2241 u111 111),(R Z5714 u96 96),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u110 Z3215 110),Z6827,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z587,(R Z4516 u96 96),(R Z7832 u104 104),Z587⟩,⟨(R u94 Z1480 94),(R Z5142 u96 96),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2538 113),(R (R Z5800 u102 102) u106 106),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,Z6993,Z3418,Z3418⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4676,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1815,(R (R Z5372 u86 86) u96 96),Z1815,Z1815⟩,⟨(R u63 Z2815 63),Z6031,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3639,(R (R Z7149 u52 52) u116 116),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R Z7156 u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),Z4692,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1822,(R Z5377 u86 86),Z1822,Z1822⟩,⟨(R u127 Z2840 127),Z6063,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z174,Z3866,Z7356,Z174⟩,⟨Z1083,(R (R Z4910 u76 76) u96 96),Z1083,Z1083⟩,⟨(R Z2029 u111 111),(R Z5570 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3056 127),(R (R (R Z6643 u52 52) u104 104) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4172,Z7680,(R Z379 u24 24)⟩,⟨(R u94 Z1333 94),(R (R Z5023 u76 76) u102 102),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2250,(R (R Z5719 u96 96) u102 102),Z2250,Z2250⟩,⟨(R u110 Z3220 110),Z6846,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z618,(R (R Z4528 u96 96) u106 106),Z7842,Z618⟩,⟨Z1493,Z5149,Z1493,Z1493⟩,⟨(R u49 Z2547 49),(R Z5806 u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3436,Z6999,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3701,Z7194,(R u65 Z31 65)⟩,⟨(R u20 Z876 20),(R (R Z4742 u76 76) u102 102),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R Z1866 u104 104),(R (R Z5400 u86 86) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u88 Z2889 88),Z6147,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3986 u86 86),(R Z7427 u104 104),(R u65 Z221 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R (R Z4945 u76 76) u86 86) u106 106),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2083,Z5609,Z2083,Z2083⟩,⟨Z3100,Z6721,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4288 u86 86) u106 106),(R Z7753 u104 104),(R u65 Z437 65)⟩,⟨Z1382,(R Z5044 u76 76),Z1382,Z1382⟩,⟨(R Z2317 u46 46),(R Z5740 u96 96),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3249 127),(R (R Z6881 u52 52) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z676,(R Z4564 u106 106),Z676,Z676⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5167,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z5831,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,Z7022,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,Z7236,(R u65 Z64 65)⟩,⟨Z960,Z4824,Z960,Z960⟩,⟨(R Z1920 u102 102),(R (R Z5457 u96 96) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2961,Z6230,Z2961,Z2961⟩⟩,⟨⟨Z268,(R (R Z4060 u76 76) u86 86),Z7569,Z268⟩,⟨Z1273,(R Z4981 u76 76),Z1273,Z1273⟩,⟨Z2144,Z5644,Z2144,Z2144⟩,⟨(R u63 Z3128 63),Z6749,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z483,Z4346,(R (R Z7784 u52 52) u116 116),Z483⟩,⟨(R u20 Z1402 20),(R Z5082 u86 86),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u112 (R u110 Z2390 110) 112),Z5762,(R u112 (R u110 Z2390 110) 112),(R u112 (R u110 Z2390 110) 112)⟩,⟨(R u63 Z3273 63),(R (R Z6914 u52 52) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u110 Z712 110),(R Z4600 u102 102),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1723,(R (R Z5320 u86 86) u106 106),Z1723,Z1723⟩,⟨(R u113 Z2745 113),Z5860,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3553,(R (R Z7065 u52 52) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R Z7276 u104 104),(R u65 Z116 65)⟩,⟨Z1025,Z4881,Z1025,Z1025⟩,⟨Z1978,(R (R Z5535 u96 96) u106 106),Z1978,Z1978⟩,⟨(R Z3012 u106 106),Z6535,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4118 u76 76),(R Z7653 u104 104),(R u15 Z309 15)⟩,⟨Z1308,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1308,Z1308⟩,⟨Z2219,(R Z5691 u106 106),Z2219,Z2219⟩,⟨(R Z3199 u30 30),Z6788,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),Z4476,(R (R Z7815 u52 52) u116 116),(R u79 Z555 79)⟩,⟨(R (R Z1443 u76 76) u96 96),Z5124,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2527 113),Z5787,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3373,(R Z6964 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z741 15),Z4642,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1788,(R Z5353 u86 86),Z1788,Z1788⟩,⟨Z2779,(R (R Z5943 u52 52) u116 116),Z2779,Z2779⟩,⟨Z3614,(R Z7130 u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3665,Z7161,(R u65 Z19 65)⟩,⟨(R u112 (R u79 Z788 79) 112),Z4703,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1829,(R (R Z5382 u86 86) u102 102),Z1829,Z1829⟩,⟨(R u127 Z2849 127),(R Z6075 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z190 u84 84),Z3875,Z7371,(R Z190 u84 84)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z4914 u76 76) u106 106),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2036,Z5579,Z2036,Z2036⟩,⟨(R u127 Z3063 127),Z6667,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z390,(R Z4254 u86 86),Z7687,Z390⟩,⟨Z1343,(R (R Z5028 u76 76) u102 102),Z1343,Z1343⟩,⟨Z2257,(R (R Z5724 u96 96) u102 102),Z2257,Z2257⟩,⟨(R u63 Z3232 63),Z6857,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4536 u96 96),(R (R Z7852 u52 52) u116 116),(R u15 Z634 15)⟩,⟨(R u94 Z1536 94),Z5154,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2551 49),(R Z5814 u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3452,Z7008,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,Z7201,(R u1 Z36 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4746 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1871,(R Z5405 u86 86),Z1871,Z1871⟩,⟨(R u49 Z2920 49),Z6174,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4012,(R (R Z7450 u52 52) u116 116),(R u65 Z232 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z4950 u76 76) u86 86),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2107,Z5614,Z2107,Z2107⟩,⟨Z3110,Z6726,Z3110,Z3110⟩⟩,⟨⟨(R u65 Z447 65),(R Z4302 u86 86),Z7758,(R u65 Z447 65)⟩,⟨Z1389,(R Z5049 u76 76),Z1389,Z1389⟩,⟨(R u110 Z2326 110),(R Z5745 u96 96),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3254 127),Z6891,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),Z4577,(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z5172 u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2701 49),(R Z5838 u106 106),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3496,Z7029,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,Z7252,(R u65 Z68 65)⟩,⟨(R Z965 u84 84),(R Z4857 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1928,(R Z5463 u96 96),Z1928,Z1928⟩,⟨Z2978,(R Z6322 u104 104),Z2978,Z2978⟩⟩,⟨⟨Z272,(R (R Z4080 u76 76) u96 96),(R (R Z7594 u52 52) u116 116),Z272⟩,⟨Z1283,(R Z4986 u76 76),Z1283,Z1283⟩,⟨Z2151,(R (R Z5654 u96 96) u102 102),Z2151,Z2151⟩,⟨(R u127 Z3153 127),(R Z6757 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4384,(R (R Z7795 u52 52) u116 116),(R Z506 u76 76)⟩,⟨Z1406,(R Z5087 u86 86),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5768 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),Z6923,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u110 (R u94 Z716 94) 110),(R Z4610 u102 102),(R u110 (R u94 Z716 94) 110),(R u110 (R u94 Z716 94) 110)⟩,⟨Z1736,(R Z5337 u86 86),Z1736,Z1736⟩,⟨Z2761,Z5867,Z2761,Z2761⟩,⟨Z3566,Z7095,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3842,(R (R Z7284 u52 52) u116 116),(R u65 Z127 65)⟩,⟨Z1045,(R Z4886 u106 106),Z1045,Z1045⟩,⟨Z1989,Z5543,Z1989,Z1989⟩,⟨(R Z3016 u106 106),(R (R Z6558 u52 52) u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z334 79),Z4142,Z7659,(R u79 Z334 79)⟩,⟨Z1317,(R (R Z5010 u76 76) u96 96),Z1317,Z1317⟩,⟨Z2229,Z5700,Z2229,Z2229⟩,⟨(R (R Z3203 u30 30) u46 46),Z6817,(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨Z568,(R Z4488 u106 106),(R Z7821 u104 104),Z568⟩,⟨Z1464,(R Z5129 u102 102),Z1464,Z1464⟩,⟨(R u113 Z2531 113),(R Z5791 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,Z6974,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z745 79),(R Z4650 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1799,(R (R (R Z5364 u86 86) u96 96) u102 102),Z1799,Z1799⟩,⟨(R Z2801 u86 86),Z5991,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3618,Z7135,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z7166,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4726,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1842 u52 52),(R (R Z5388 u86 86) u102 102),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2859,(R (R Z6090 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨Z194,Z3879,(R (R Z7385 u52 52) u116 116),Z194⟩,⟨(R Z1154 u24 24),(R Z4919 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2043,(R Z5598 u96 96),Z2043,Z2043⟩,⟨Z3083,Z6683,Z3083,Z3083⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4272 u86 86) u96 96),Z7742,(R Z401 u104 104)⟩,⟨Z1366,(R Z5034 u76 76),Z1366,Z1366⟩,⟨(R u112 Z2273 112),(R Z5730 u96 96),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u63 Z3237 63),(R Z6863 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4550 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R Z5158 u102 102) u106 106),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u113 Z2575 113),(R Z5820 u106 106),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3458,(R (R Z7013 u52 52) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R (R Z7224 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R Z915 u86 86),(R Z4759 u102 102),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1893,(R Z5415 u86 86),Z1893,Z1893⟩,⟨(R u113 Z2943 113),Z6198,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4022 u106 106),Z7462,(R u65 Z239 65)⟩,⟨Z1256,(R (R Z4968 u76 76) u96 96),Z1256,Z1256⟩,⟨(R Z2130 u106 106),(R Z5623 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3119 u116 116),Z6735,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z455,(R Z4326 u96 96),(R (R Z7766 u52 52) u116 116),Z455⟩,⟨Z1394,(R Z5073 u86 86),Z1394,Z1394⟩,⟨(R u110 Z2330 110),(R Z5753 u102 102),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3261 127),(R (R Z6898 u52 52) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4584,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5178,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2727 113),(R Z5844 u106 106),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3517,Z7036,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z87,Z3811,(R (R Z7262 u52 52) u116 116),Z87⟩,⟨(R u20 Z972 20),Z4865,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1936,Z5498,Z1936,Z1936⟩,⟨Z2990,Z6443,Z2990,Z2990⟩⟩,⟨⟨(R Z294 u86 86),(R Z4090 u76 76),Z7643,(R Z294 u86 86)⟩,⟨Z1288,(R (R Z4991 u76 76) u96 96),Z1288,Z1288⟩,⟨(R Z2159 u46 46),(R Z5662 u96 96),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u127 Z3164 127),Z6763,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4440,(R Z7801 u104 104),(R Z510 u106 106)⟩,⟨Z1410,Z5105,Z1410,Z1410⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z5773 u106 106),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3318,Z6936,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z728 15),(R Z4618 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5343 u86 86) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2768,Z5879,Z2768,Z2768⟩,⟨Z3578,Z7108,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z139,Z3854,(R (R Z7291 u52 52) u116 116),Z139⟩,⟨Z1064,Z4892,Z1064,Z1064⟩,⟨Z2015,Z5549,Z2015,Z2015⟩,⟨(R u63 Z3023 63),(R (R Z6590 u52 52) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4154 u102 102),Z7665,(R u79 Z343 79)⟩,⟨(R u94 Z1325 94),(R (R Z5014 u76 76) u106 106),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R Z2237 u111 111),(R Z5709 u96 96),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u110 Z3211 110),(R Z6822 u104 104),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨Z581,Z4508,(R Z7826 u104 104),Z581⟩,⟨(R Z1471 u30 30),(R (R Z5139 u96 96) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2535 113),(R (R Z5796 u102 102) u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3399,(R (R Z6979 u52 52) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z751 79),(R Z4668 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1812,(R (R Z5368 u86 86) u96 96),Z1812,Z1812⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6019 u52 52) u116 116),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3633,(R (R Z7142 u52 52) u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3691,(R (R Z7185 u52 52) u116 116),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4735 u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1848,(R Z5394 u86 86),Z1848,Z1848⟩,⟨(R (R Z2882 u24 24) u52 52),Z6098,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z201 1),Z3885,(R (R Z7396 u52 52) u116 116),(R u1 Z201 1)⟩,⟨(R u88 Z1161 88),(R (R (R Z4941 u76 76) u86 86) u96 96),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2052 u48 48),(R Z5605 u96 96),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3094,Z6714,Z3094,Z3094⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4280 u86 86) u102 102),Z7747,(R u1 Z420 1)⟩,⟨Z1375,(R (R Z5039 u76 76) u106 106),Z1375,Z1375⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z5735 u96 96) u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3242 63),(R (R Z6871 u52 52) u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4558,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5163 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),Z5825,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3464,(R Z7017 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R Z7231 u104 104),(R u1 Z44 1)⟩,⟨(R u20 Z926 20),(R Z4789 u86 86),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1911,(R Z5436 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2953 113),Z6214,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z261,Z4042,(R (R Z7476 u52 52) u116 116),Z261⟩,⟨Z1262,(R (R Z4972 u76 76) u106 106),Z1262,Z1262⟩,⟨Z2135,(R Z5632 u106 106),Z2135,Z2135⟩,⟨(R Z3123 u116 116),(R Z6741 u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z472,(R Z4334 u102 102),Z7775,Z472⟩,⟨Z1398,(R Z5078 u86 86),Z1398,Z1398⟩,⟨(R Z2347 u111 111),(R Z5758 u102 102),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3266 63),Z6908,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u110 (R u94 Z707 94) 110),(R Z4592 u102 102),(R u110 (R u94 Z707 94) 110),(R u110 (R u94 Z707 94) 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5185,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),(R Z5852 u106 106),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3534,(R Z7046 u104 104),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R (R Z7269 u52 52) u116 116),(R u1 Z92 1)⟩,⟨(R (R (R u20 Z993 20) u24 24) u52 52),(R Z4875 u102 102),(R (R (R u20 Z993 20) u24 24) u52 52),(R (R (R u20 Z993 20) u24 24) u52 52)⟩,⟨(R Z1948 u46 46),(R Z5514 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z3002,(R Z6466 u104 104),Z3002,Z3002⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4100 u76 76),(R (R Z7649 u52 52) u116 116),(R (R Z298 u86 86) u102 102)⟩,⟨Z1297,(R Z5001 u76 76),Z1297,Z1297⟩,⟨Z2212,(R Z5678 u102 102),Z2212,Z2212⟩,⟨Z3177,(R (R Z6776 u52 52) u116 116),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z519 15),Z4468,Z7807,(R u15 Z519 15)⟩,⟨(R u20 Z1414 20),Z5117,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2515 49),Z5780,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R (R Z6943 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z734 15),Z4626,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1765,(R Z5349 u86 86),Z1765,Z1765⟩,⟨Z2774,Z5903,Z2774,Z2774⟩,⟨Z3594,(R (R Z7115 u52 52) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z159,Z3861,Z7334,Z159⟩,⟨(R Z1072 u86 86),Z4897,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5558 u102 102),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z3045 127),(R (R Z6618 u52 52) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z366,Z4160,(R Z7672 u104 104),Z366⟩,⟨Z1329,(R Z5019 u76 76),Z1329,Z1329⟩,⟨Z2242,(R Z5715 u96 96),Z2242,Z2242⟩,⟨(R u94 Z3216 94),Z6828,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z588,(R (R Z4518 u96 96) u102 102),Z7835,Z588⟩,⟨(R u94 Z1481 94),(R Z5145 u96 96),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2539 113),(R (R Z5801 u102 102) u106 106),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3420,(R Z6994 u104 104),Z3420,Z3420⟩⟩,⟨⟨Z758,Z4684,Z758,Z758⟩,⟨Z1817,(R (R Z5373 u86 86) u102 102),Z1817,Z1817⟩,⟨(R u63 Z2824 63),Z6034,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3641,Z7151,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3654,(R Z7157 u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z764 15),Z4698,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1823,(R Z5379 u86 86),Z1823,Z1823⟩,⟨(R u127 Z2841 127),Z6067,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z180,Z3868,(R (R Z7359 u52 52) u116 116),Z180⟩,⟨Z1086,(R Z4911 u76 76),Z1086,Z1086⟩,⟨Z2031,(R Z5571 u106 106),Z2031,Z2031⟩,⟨(R u127 Z3057 127),(R Z6649 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z380,Z4180,Z7681,Z380⟩,⟨Z1334,(R (R Z5024 u76 76) u102 102),Z1334,Z1334⟩,⟨Z2251,(R (R Z5720 u96 96) u102 102),Z2251,Z2251⟩,⟨(R u94 Z3221 94),Z6847,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4530 u96 96),(R (R Z7846 u52 52) u116 116),(R u15 Z621 15)⟩,⟨Z1499,(R Z5150 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2548 49),(R Z5808 u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,Z7000,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,(R Z7195 u104 104),(R u65 Z32 65)⟩,⟨(R u20 Z877 20),(R Z4743 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5401 u86 86) u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u88 Z2900 88),Z6151,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4006 u96 96),(R (R Z7431 u52 52) u116 116),(R u65 Z225 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z4946 u76 76) u86 86),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2084,(R Z5610 u106 106),Z2084,Z2084⟩,⟨Z3101,Z6722,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z440 65),(R Z4290 u86 86),Z7754,(R u65 Z440 65)⟩,⟨Z1383,(R Z5045 u76 76),Z1383,Z1383⟩,⟨(R Z2318 u46 46),(R Z5741 u96 96),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3250 127),(R (R Z6882 u52 52) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4568,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5169,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),Z5835,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,(R (R Z7024 u52 52) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,Z7237,(R u65 Z65 65)⟩,⟨Z961,(R Z4827 u96 96),Z961,Z961⟩,⟨(R Z1922 u102 102),(R Z5458 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2965,(R (R Z6282 u52 52) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z269,(R Z4062 u76 76),(R Z7571 u104 104),Z269⟩,⟨Z1274,(R (R Z4982 u76 76) u102 102),Z1274,Z1274⟩,⟨Z2145,Z5645,Z2145,Z2145⟩,⟨(R u63 Z3140 63),Z6751,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z484,Z4362,Z7786,Z484⟩,⟨(R u20 Z1403 20),(R Z5083 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u110 (R (R Z2399 u102 102) u106 106) 110),Z5763,(R u110 (R (R Z2399 u102 102) u106 106) 110),(R u110 (R (R Z2399 u102 102) u106 106) 110)⟩,⟨(R u127 Z3291 127),Z6915,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u110 (R u94 Z713 94) 110),(R Z4602 u102 102),(R u110 (R u94 Z713 94) 110),(R u110 (R u94 Z713 94) 110)⟩,⟨Z1733,(R (R Z5329 u86 86) u96 96),Z1733,Z1733⟩,⟨Z2750,Z5861,Z2750,Z2750⟩,⟨Z3559,Z7067,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R Z7277 u104 104),(R u65 Z117 65)⟩,⟨Z1031,Z4882,Z1031,Z1031⟩,⟨Z1980,(R Z5539 u96 96),Z1980,Z1980⟩,⟨Z3013,Z6539,Z3013,Z3013⟩⟩,⟨⟨(R u15 Z320 15),(R Z4120 u76 76),Z7655,(R u15 Z320 15)⟩,⟨(R Z1314 u30 30),(R (R Z5006 u76 76) u96 96),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2223,(R Z5692 u106 106),Z2223,Z2223⟩,⟨(R (R Z3200 u30 30) u46 46),(R (R Z6790 u52 52) u116 116),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4478 u102 102),(R (R Z7816 u52 52) u116 116),(R u79 Z556 79)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5125,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2528 113),Z5788,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,(R (R Z6968 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z742 79),Z4644,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,(R Z5357 u86 86),Z1789,Z1789⟩,⟨Z2781,Z5947,Z2781,Z2781⟩,⟨Z3615,Z7131,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,Z7162,(R u65 Z20 65)⟩,⟨(R u112 (R u79 Z793 79) 112),Z4704,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1831,(R (R (R Z5383 u86 86) u102 102) u106 106),Z1831,Z1831⟩,⟨(R u127 Z2850 127),Z6079,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3876,(R (R Z7374 u52 52) u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4915 u76 76),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2037,Z5584,Z2037,Z2037⟩,⟨Z3068,Z6669,Z3068,Z3068⟩⟩,⟨⟨(R u88 Z391 88),(R Z4258 u86 86),(R (R Z7738 u52 52) u116 116),(R u88 Z391 88)⟩,⟨Z1345,(R (R Z5029 u76 76) u106 106),Z1345,Z1345⟩,⟨Z2258,(R (R Z5725 u96 96) u106 106),Z2258,Z2258⟩,⟨(R u63 Z3233 63),(R (R Z6860 u52 52) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4544 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 Z1545 94),Z5155,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u113 Z2572 113),(R Z5816 u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3454,(R Z7009 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3710,Z7215,(R u1 Z37 1)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4749 u76 76),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1873,(R Z5406 u86 86),Z1873,Z1873⟩,⟨(R u49 Z2921 49),Z6182,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4014 u102 102),Z7451,(R u65 Z233 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z4951 u76 76) u86 86),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2108,Z5615,Z2108,Z2108⟩,⟨Z3113,(R (R Z6728 u52 52) u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u65 Z449 65),(R Z4306 u86 86),(R (R Z7760 u52 52) u116 116),(R u65 Z449 65)⟩,⟨Z1390,(R Z5054 u76 76),Z1390,Z1390⟩,⟨(R u110 Z2327 110),(R Z5746 u96 96),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3256 127),Z6893,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),Z4579,(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R Z1629 u30 30),(R Z5175 u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2706 49),(R Z5840 u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,Z7030,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3769,(R (R Z7254 u52 52) u116 116),(R u65 Z69 65)⟩,⟨(R Z966 u84 84),(R Z4859 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1930,(R Z5464 u102 102),Z1930,Z1930⟩,⟨Z2981,(R (R Z6338 u52 52) u116 116),Z2981,Z2981⟩⟩,⟨⟨Z273,(R Z4084 u76 76),Z7596,Z273⟩,⟨Z1285,(R Z4988 u76 76),Z1285,Z1285⟩,⟨Z2152,(R (R Z5656 u96 96) u106 106),Z2152,Z2152⟩,⟨(R u127 Z3154 127),Z6759,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4428 u96 96),(R Z7797 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1407,Z5092,Z1407,Z1407⟩,⟨(R u112 (R u110 Z2492 110) 112),(R Z5769 u106 106),(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6924,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u110 (R u94 Z717 94) 110),(R Z4612 u102 102),(R u110 (R u94 Z717 94) 110),(R u110 (R u94 Z717 94) 110)⟩,⟨Z1737,(R Z5338 u86 86),Z1737,Z1737⟩,⟨Z2762,Z5868,Z2762,Z2762⟩,⟨Z3572,Z7097,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,Z7285,(R u65 Z128 65)⟩,⟨Z1046,(R Z4887 u106 106),Z1046,Z1046⟩,⟨Z1990,(R Z5544 u106 106),Z1990,Z1990⟩,⟨(R Z3017 u106 106),(R (R Z6559 u52 52) u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4146 u96 96),(R Z7660 u104 104),(R u79 Z335 79)⟩,⟨(R u94 Z1319 94),(R (R Z5011 u76 76) u96 96),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2230,Z5701,Z2230,Z2230⟩,⟨Z3208,Z6819,Z3208,Z3208⟩⟩,⟨⟨Z577,Z4490,(R Z7822 u104 104),Z577⟩,⟨Z1465,Z5132,Z1465,Z1465⟩,⟨(R u113 Z2532 113),(R Z5793 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3394,(R Z6975 u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z747 79),(R Z4652 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1800,(R (R Z5365 u86 86) u96 96),Z1800,Z1800⟩,⟨(R (R Z2802 u86 86) u102 102),Z5995,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3619,Z7136,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R (R Z7170 u52 52) u116 116),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4728,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1843 u52 52),(R (R Z5389 u86 86) u102 102),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2862,(R (R Z6091 u52 52) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z195 1),Z3880,Z7387,(R u1 Z195 1)⟩,⟨(R u88 Z1156 88),(R Z4920 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2046,(R (R Z5599 u96 96) u102 102),Z2046,Z2046⟩,⟨Z3087,(R (R Z6703 u52 52) u116 116),Z3087,Z3087⟩⟩,⟨⟨Z406,(R Z4274 u86 86),Z7743,Z406⟩,⟨Z1369,(R Z5035 u76 76),Z1369,Z1369⟩,⟨(R u112 Z2274 112),(R Z5731 u96 96),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u63 Z3238 63),(R (R (R Z6866 u52 52) u104 104) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4552 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z5159 u102 102),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2576 113),(R Z5821 u106 106),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3460,Z7014,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3722,Z7228,(R u1 Z41 1)⟩,⟨Z917,Z4760,Z917,Z917⟩,⟨Z1894,(R Z5416 u86 86),Z1894,Z1894⟩,⟨(R u113 Z2946 113),(R Z6206 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z244,(R Z4024 u106 106),(R (R Z7465 u52 52) u116 116),Z244⟩,⟨Z1257,(R Z4969 u76 76),Z1257,Z1257⟩,⟨(R Z2131 u106 106),(R Z5624 u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3120,Z6736,Z3120,Z3120⟩⟩,⟨⟨Z459,(R Z4328 u96 96),(R (R Z7767 u52 52) u116 116),Z459⟩,⟨Z1395,(R Z5074 u86 86),Z1395,Z1395⟩,⟨Z2339,(R (R Z5754 u102 102) u106 106),Z2339,Z2339⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6900,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u110 Z704 110),Z4586,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5180,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2731 113),(R Z5845 u106 106),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3528,Z7038,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z7263,Z88⟩,⟨(R u20 Z973 20),(R (R Z4869 u102 102) u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1937,Z5501,Z1937,Z1937⟩,⟨Z2992,Z6458,Z2992,Z2992⟩⟩,⟨⟨(R Z295 u102 102),(R Z4092 u76 76),Z7644,(R Z295 u102 102)⟩,⟨Z1290,(R (R Z4993 u76 76) u102 102),Z1290,Z1290⟩,⟨Z2189,(R Z5663 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3165 127),Z6767,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4444 u106 106),(R Z7802 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1411 20),Z5109,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2510 49),Z5774,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3323,Z6937,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z730 15),(R Z4620 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1761 u102 102),(R (R Z5345 u86 86) u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2769,Z5883,Z2769,Z2769⟩,⟨Z3589,Z7109,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3858,Z7292,Z141⟩,⟨Z1065,Z4893,Z1065,Z1065⟩,⟨Z2016,Z5550,Z2016,Z2016⟩,⟨(R u63 Z3024 63),(R (R Z6591 u52 52) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4155 u102 102),(R Z7668 u104 104),(R u79 Z344 79)⟩,⟨(R u94 Z1326 94),(R Z5015 u76 76),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2238 u111 111),(R (R Z5710 u96 96) u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u94 Z3212 94),Z6824,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z585,Z4512,(R (R (R Z7830 u52 52) u104 104) u116 116),Z585⟩,⟨(R u94 Z1478 94),(R Z5140 u96 96),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2536 113),(R (R Z5797 u102 102) u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,Z6980,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z752 79),(R Z4672 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1813,(R (R Z5370 u86 86) u96 96),Z1813,Z1813⟩,⟨Z2806,Z6023,Z2806,Z2806⟩,⟨Z3635,(R Z7145 u104 104),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3694,Z7190,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4737 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1853,(R Z5396 u86 86),Z1853,Z1853⟩,⟨(R Z2883 u24 24),Z6102,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z206 1),Z3886,(R Z7416 u104 104),(R u1 Z206 1)⟩,⟨(R u88 Z1162 88),(R (R Z4942 u76 76) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2053,(R Z5606 u96 96),Z2053,Z2053⟩,⟨(R Z3095 u52 52),Z6715,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4282 u86 86),(R Z7749 u104 104),(R u1 Z423 1)⟩,⟨Z1376,(R (R Z5040 u76 76) u106 106),Z1376,Z1376⟩,⟨Z2295,(R (R Z5736 u96 96) u106 106),Z2295,Z2295⟩,⟨(R u63 Z3244 63),Z6873,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4560,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5164 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2632 113),Z5826,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3465,(R (R (R Z7019 u52 52) u104 104) u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,Z7232,(R u1 Z45 1)⟩,⟨Z934,(R (R Z4792 u86 86) u106 106),Z934,Z934⟩,⟨Z1912,(R Z5443 u96 96),Z1912,Z1912⟩,⟨(R u113 Z2955 113),(R (R Z6222 u52 52) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z262,Z4044,Z7481,Z262⟩,⟨Z1264,(R Z4976 u76 76),Z1264,Z1264⟩,⟨Z2138,(R Z5635 u106 106),Z2138,Z2138⟩,⟨Z3124,Z6742,Z3124,Z3124⟩⟩,⟨⟨Z474,(R Z4336 u102 102),(R (R (R Z7779 u52 52) u104 104) u116 116),Z474⟩,⟨(R u20 Z1399 20),(R (R Z5079 u86 86) u102 102),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u112 (R u110 Z2377 110) 112),(R Z5759 u102 102),(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨(R u63 Z3268 63),Z6909,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z4594 u102 102) u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5316 u86 86) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z5854,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,(R (R Z7050 u52 52) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R Z7272 u104 104),(R u1 Z100 1)⟩,⟨(R (R (R u20 Z995 20) u24 24) u52 52),(R Z4876 u106 106),(R (R (R u20 Z995 20) u24 24) u52 52),(R (R (R u20 Z995 20) u24 24) u52 52)⟩,⟨(R Z1949 u46 46),(R Z5532 u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3004,(R Z6467 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4102 u76 76),Z7650,(R (R Z299 u86 86) u102 102)⟩,⟨Z1298,(R (R Z5002 u76 76) u96 96),Z1298,Z1298⟩,⟨Z2214,(R Z5679 u102 102),Z2214,Z2214⟩,⟨Z3182,Z6781,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z531 15),(R Z4470 u96 96),(R (R Z7809 u52 52) u116 116),(R u15 Z531 15)⟩,⟨Z1424,(R Z5118 u102 102),Z1424,Z1424⟩,⟨(R u49 Z2524 49),Z5781,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,Z6959,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z735 15),Z4628,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1770,(R Z5350 u86 86),Z1770,Z1770⟩,⟨Z2776,Z5907,Z2776,Z2776⟩,⟨Z3595,Z7116,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3862,Z7338,(R u20 Z160 20)⟩,⟨(R Z1074 u86 86),(R (R Z4905 u76 76) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5564,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3049 127),(R (R Z6619 u52 52) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4164 u106 106),(R (R Z7675 u52 52) u116 116),(R Z374 u24 24)⟩,⟨Z1330,(R Z5020 u76 76),Z1330,Z1330⟩,⟨Z2244,(R Z5716 u96 96),Z2244,Z2244⟩,⟨(R u110 Z3217 110),(R Z6841 u104 104),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z589,(R (R Z4520 u96 96) u102 102),Z7836,Z589⟩,⟨(R u94 Z1482 94),(R Z5146 u96 96),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2540 113),(R Z5802 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,Z6995,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z759 15),Z4686,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1818,(R Z5374 u86 86),Z1818,Z1818⟩,⟨(R u63 Z2826 63),Z6042,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3642,(R Z7152 u104 104),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35000 ok35000)
