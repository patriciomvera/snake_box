import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s19132 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100061195714576) (lf 155653) (lf 155653)) (node (lf 92487031319406406334308386) (lf 102260219150394) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7315693605) (lf 747674507984289804) (lf 7315693605) (lf 7315693605)) (node (lf 3539279) (lf 129749620686940) (lf 3539279) (lf 3539279))) (node (node (lf 774704907278172292) (lf 864793387331960856) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737953558553) (lf 6375637000) (lf 35737953558553) (lf 35737953558553)) (node (lf 1657386792662171752) (lf 828743701471100948) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 100066497314832)) (node (node (lf 14698127515) (lf 864776897878818844) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601592) (lf 105015306682418) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16846250203) (lf 129749620391972) (lf 16846250203) (lf 16846250203)) (lf 1135002774548742190)) (node (node (lf 1035927981061849222) (lf 864786793483468846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1089990970752647314) (lf 909818389160312840) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 3424537) (lf 101162049568824) (lf 3424537) (lf 3424537)) (lf 138551552344148))) (node (node (node (lf 7158066364012550996100) (lf 5772050448) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1482805) (lf 105558888267840) (lf 1482805) (lf 1482805)) (node (lf 8121098345) (lf 828739304229896204) (lf 8121098345) (lf 8121098345)) (lf 3277149)) (node (node (lf 3422724115) (lf 8053686296) (lf 3422724115) (lf 3422724115)) (node (lf 105565532897460) (lf 860278797688422412) (lf 105565532897460) (lf 105565532897460)) (node (lf 16846315731) (lf 945837292588253204) (lf 16846315731) (lf 16846315731)) (lf 10939727888)) (node (node (lf 85837127663781805736280076) (lf 9298140883638609985564) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940561512599404548) (lf 6376095814) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 114852565098911132447113276) (lf 828753597881057318) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 102265520750650)) (node (node (lf 90068884532266470469812234) (lf 819754093328646196) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 104576584825608357357961242) (lf 101159633616904) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260709) (lf 1062950674377801784) (lf 3260709) (lf 3260709)) (lf 138551552344184))) (node (node (node (lf 11208351879) (lf 85769423388696) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864341) (lf 5772001356) (lf 64325255864341) (lf 64325255864341)) (node (lf 1941613) (lf 9002920912068589207564) (lf 1941613) (lf 1941613)) (lf 3506545)) (node (node (lf 46732801187861) (lf 138546787516440) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227823600260169882) (lf 81370236551188) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135041812513980596) (lf 828755793682972708) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 10939449368)) (node (node (lf 188431) (lf 7084387488397454164012) (lf 188431) (lf 188431)) (node (lf 99739700883462732043010058) (lf 76969840574472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 115457138689183988937637950) (lf 828755796904312874) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 107215269527616)) (node (node (lf 59926403964941) (lf 98964100186164) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725718491165) (lf 6979878920) (lf 68725718491165) (lf 68725718491165)) (node (lf 3326259) (lf 129749620588604) (lf 3326259) (lf 3326259)) (lf 774704900767711248))) (node (node (node (lf 13624369291) (lf 95665028186136) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957927) (lf 5772050510) (lf 101717107957927) (lf 101717107957927)) (node (lf 130307833233580) (lf 81370840072212) (lf 130307833233580) (lf 130307833233580)) (lf 3441021)) (node (node (lf 12282159239) (lf 810733702350274588) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 134148203995172) (lf 68723839311901) (lf 68723839311901)) (node (lf 13872528070710259515448) (lf 101159096746020) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 107212853379100)) (node (node (lf 417827) (lf 94563772039212) (lf 417827) (lf 417827)) (node (lf 59929625468941) (lf 91262015537160) (lf 59929625468941) (lf 59929625468941)) (node (lf 3285391) (lf 97862709379122) (lf 3285391) (lf 3285391)) (lf 138551552344140)) (node (node (lf 11745452175) (lf 1135006070466281524) (lf 11745452175) (lf 11745452175)) (node (lf 1925351) (lf 7453151215494289850380) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 134148204068932) (lf 3547567) (lf 3547567)) (lf 1135001672419213328)))) (node (node (node (node (lf 1204357) (lf 105558351282192) (lf 1204357) (lf 1204357)) (node (lf 100617462112403) (lf 102262098264122) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443613413) (lf 765688907030675468) (lf 16443613413) (lf 16443613413)) (lf 3359063)) (node (node (lf 3154255887) (lf 105558217064472) (lf 3154255887) (lf 3154255887)) (node (lf 66524279136281) (lf 105015708942344) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990771) (lf 81370840268820) (lf 1990771) (lf 1990771)) (lf 10939367440)) (node (node (lf 14698111115) (lf 85767544733724) (lf 14698111115) (lf 14698111115)) (node (lf 12953567416) (lf 6376095804) (lf 12953567416) (lf 12953567416)) (node (lf 2072701) (lf 1062960569982205988) (lf 2072701) (lf 2072701)) (lf 98961147322420)) (node (node (lf 7046750245) (lf 95665565302830) (lf 7046750245) (lf 7046750245)) (node (lf 64327135158341) (lf 1098969576328445960) (lf 64327135158341) (lf 64327135158341)) (node (lf 3391773) (lf 945857082321043512) (lf 3391773) (lf 3391773)) (lf 13087146070))) (node (node (node (lf 2483101701) (lf 7516897296) (lf 2483101701) (lf 2483101701)) (node (lf 64325255864371) (lf 1135012667535769664) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449960491) (lf 945832893065166860) (lf 7449960491) (lf 7449960491)) (lf 3162467)) (node (node (lf 10403094675) (lf 119852807864344) (lf 10403094675) (lf 10403094675)) (node (lf 12886417588) (lf 76972189859852) (lf 12886417588) (lf 12886417588)) (node (lf 68727597867123) (lf 1098959680724238356) (lf 68727597867123) (lf 68727597867123)) (lf 89620666875928)) (node (node (lf 86321998758028) (lf 6862999537914772619308) (lf 86321998758028) (lf 86321998758028)) (node (lf 47834057990151) (lf 111063493050442) (lf 47834057990151) (lf 47834057990151)) (node (lf 139105000128748) (lf 1098969576328626214) (lf 139105000128748) (lf 139105000128748)) (lf 107214866661434)) (node (node (lf 129205167022219) (lf 837768494790950964) (lf 129205167022219) (lf 129205167022219)) (node (lf 137453652033690) (lf 1062950674377408520) (lf 137453652033690) (lf 137453652033690)) (node (lf 3522857) (lf 6174572604) (lf 3522857) (lf 3522857)) (lf 98959536357392))) (node (node (node (lf 13745036271621) (lf 864785690750451736) (lf 13745036271621) (lf 13745036271621)) (node (lf 64324987297813) (lf 7516880972) (lf 64324987297813) (lf 64324987297813)) (node (lf 68727060930605) (lf 1062926485121892364) (lf 68727060930605) (lf 68727060930605)) (lf 3252619)) (node (node (lf 99516339626117) (lf 774704902915325980) (lf 99516339626117) (lf 99516339626117)) (node (lf 68723839311931) (lf 105015306240036) (lf 68723839311931) (lf 68723839311931)) (node (lf 138554908639412) (lf 945849385739436068) (lf 138554908639412) (lf 138554908639412)) (lf 10939662360)) (node (node (lf 1564827) (lf 864785692092792876) (lf 1564827) (lf 1564827)) (node (lf 119860392116362) (lf 76972793364488) (lf 119860392116362) (lf 119860392116362)) (node (lf 2023663) (lf 1062942977796046890) (lf 2023663) (lf 2023663)) (lf 13086867532)) (node (node (lf 59927477723149) (lf 98963563331636) (lf 59927477723149) (lf 59927477723149)) (node (lf 778331) (lf 1062960569982205960) (lf 778331) (lf 778331)) (node (lf 3522871) (lf 6979895364) (lf 3522871) (lf 3522871)) (lf 85767007469584))) (node (node (node (lf 24740957921293) (lf 864790088797028376) (lf 24740957921293) (lf 24740957921293)) (node (lf 135802102669479) (lf 138546787303502) (lf 135802102669479) (lf 135802102669479)) (node (lf 7584211051) (lf 7748380189865518874644) (lf 7584211051) (lf 7584211051)) (lf 3359103)) (node (node (lf 10330320810210796666888) (lf 819740899860201500) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570745373) (lf 105014501015590) (lf 68723570745373) (lf 68723570745373)) (node (lf 2056315) (lf 1062950674377408548) (lf 2056315) (lf 2056315)) (lf 1135014318951071772)) (node (node (lf 3557138469) (lf 94565516886060) (lf 3557138469) (lf 3557138469)) (node (lf 12322920488879339945998) (lf 4026826760) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 3375377) (lf 1098976173398458418) (lf 3375377) (lf 3375377)) (lf 10939662414)) (node (node (lf 16040452239) (lf 100061195894838) (lf 16040452239) (lf 16040452239)) (node (lf 1925315) (lf 765688905285795852) (lf 1925315) (lf 1925315)) (node (lf 3293509) (lf 134148203970630) (lf 3293509) (lf 3293509)) (lf 95663283355664)))) (node (node (node (node (lf 1204359) (lf 105561169854480) (lf 1204359) (lf 1204359)) (node (lf 102816619585683) (lf 105558351380544) (lf 102816619585683) (lf 102816619585683)) (node (lf 16040911015) (lf 765688909446594572) (lf 16040911015) (lf 16040911015)) (lf 3539287)) (node (node (lf 11745222791) (lf 105560632983576) (lf 11745222791) (lf 11745222791)) (node (lf 3825639449) (lf 6375915528) (lf 3825639449) (lf 3825639449)) (node (lf 8255332403) (lf 81370035027988) (lf 8255332403) (lf 8255332403)) (lf 5637431312)) (node (node (lf 33537051025421) (lf 85767544750108) (lf 33537051025421) (lf 33537051025421)) (node (lf 614467) (lf 129749620613180) (lf 614467) (lf 614467)) (node (lf 68727329366109) (lf 129749620588580) (lf 68727329366109) (lf 68727329366109)) (lf 837769597188259894)) (node (node (lf 3825508361) (lf 1135002771931119662) (lf 3825508361) (lf 3825508361)) (node (lf 51132995510293) (lf 93464662720520) (lf 51132995510293) (lf 51132995510293)) (node (lf 3522845) (lf 1098979471933341752) (lf 3522845) (lf 3522845)) (lf 119857707090010))) (node (node (node (lf 2483200005) (lf 138546787581968) (lf 2483200005) (lf 2483200005)) (node (lf 29140480991253) (lf 1135012667535835200) (lf 29140480991253) (lf 29140480991253)) (node (lf 15906726091) (lf 1098955282677465100) (lf 15906726091) (lf 15906726091)) (lf 3244397)) (node (node (lf 14161207443) (lf 119852807913496) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 76972794044428) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66528305913909) (lf 828753594659684388) (lf 66528305913909) (lf 66528305913909)) (lf 100066497314840)) (node (node (lf 10537304204) (lf 810742496564248620) (lf 10537304204) (lf 10537304204)) (node (lf 12027736550504384708614) (lf 129749620613212) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1056891) (lf 1098969576328691750) (lf 1056891) (lf 1056891)) (lf 102265521111098)) (node (node (lf 8633913990596238000266) (lf 864790090139303988) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 68725718605909) (lf 111055640952840) (lf 68725718605909) (lf 68725718605909)) (node (lf 3391789) (lf 111056849027132) (lf 3391789) (lf 3391789)) (lf 5100470288))) (node (node (node (lf 5033517067) (lf 94565516541976) (lf 5033517067) (lf 5033517067)) (node (lf 134702591025301) (lf 8053768268) (lf 134702591025301) (lf 134702591025301)) (node (lf 110016382146554406048989228) (lf 747678904554389524) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3449251)) (node (node (lf 98966046916740) (lf 774704905868115996) (lf 98966046916740) (lf 98966046916740)) (node (lf 33539064438813) (lf 6375899172) (lf 33539064438813) (lf 33539064438813)) (node (lf 8121147447) (lf 1098971775351734308) (lf 8121147447) (lf 8121147447)) (lf 878297595318222876)) (node (node (lf 2214830097) (lf 94563235102764) (lf 2214830097) (lf 2214830097)) (node (lf 59928551710789) (lf 801722100888010760) (lf 59928551710789) (lf 59928551710789)) (node (lf 8658067569) (lf 8707773023381373927466) (lf 8658067569) (lf 8658067569)) (lf 13086933068)) (node (node (lf 130303739125901) (lf 981883680853753908) (lf 130303739125901) (lf 130303739125901)) (node (lf 942181) (lf 6980075528) (lf 942181) (lf 942181)) (node (lf 3309885) (lf 1098989367538040900) (lf 3309885) (lf 3309885)) (lf 1134992876326060048))) (node (node (node (lf 81000834017446539126980612) (lf 981883680853491736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925142) (lf 119854284357716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7449731119) (lf 765693305077186580) (lf 7449731119) (lf 7449731119)) (lf 3473791)) (node (node (lf 10330428900450345582600) (lf 837755298235498524) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 516155) (lf 105014501277734) (lf 516155) (lf 516155)) (node (lf 8389615675) (lf 6174507044) (lf 8389615675) (lf 8389615675)) (lf 819750800632234030)) (node (node (lf 3691372583) (lf 1135001672419770412) (lf 3691372583) (lf 3691372583)) (node (lf 47834460741651) (lf 6979616776) (lf 47834460741651) (lf 47834460741651)) (node (lf 3490065) (lf 9002956961756329164850) (lf 3490065) (lf 3490065)) (lf 138551552344142)) (node (node (lf 12886327468) (lf 100063075008566) (lf 12886327468) (lf 12886327468)) (node (lf 8929278100447367282850) (lf 76970377641996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293511) (lf 1098989367538188362) (lf 3293511) (lf 3293511)) (lf 864790088797028368)))) (node (node (node (node (lf 1335435) (lf 119852807847952) (lf 1335435) (lf 1335435)) (node (lf 8929061901273753084066) (lf 105560633081920) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7584161895) (lf 828739301277106188) (lf 7584161895) (lf 7584161895)) (lf 3473755)) (node (node (lf 1224988445433233416) (lf 5637767192) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120705081) (lf 129749620613128) (lf 8120705081) (lf 8120705081)) (node (lf 16443662547) (lf 909808494763917332) (lf 16443662547) (lf 16443662547)) (lf 119857706909712)) (node (node (lf 51131384569869) (lf 85769423847452) (lf 51131384569869) (lf 51131384569869)) (node (lf 55531042086981) (lf 6376095812) (lf 55531042086981) (lf 55531042086981)) (node (lf 114852675792889672658419804) (lf 1099008059235991588) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 981891933365026870)) (node (node (lf 1333122668064718856) (lf 1135002771931398190) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12618104422856248573974) (lf 97862709297160) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3490079) (lf 9002956965054864048184) (lf 3490079) (lf 3490079)) (lf 1135026965952036954))) (node (node (node (lf 9933258885) (lf 837755296490422296) (lf 9933258885) (lf 9933258885)) (node (lf 33538930286613) (lf 105561170247744) (lf 33538930286613) (lf 33538930286613)) (node (lf 16846250187) (lf 1062926485121695756) (lf 16846250187) (lf 16846250187)) (lf 3408241)) (node (node (lf 1220629) (lf 119854284357656) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 81370236289044) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 112434676557187076642734132) (lf 91265639432228) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 10939367448)) (node (node (lf 221207) (lf 810742498980167724) (lf 221207) (lf 221207)) (node (lf 58829174317131) (lf 666609712007053320) (lf 58829174317131) (lf 58829174317131)) (node (lf 1007735) (lf 1098969576328888358) (lf 1007735) (lf 1007735)) (lf 107215269249088)) (node (node (lf 24741897609229) (lf 98961281613876) (lf 24741897609229) (lf 24741897609229)) (node (lf 68725718605853) (lf 134148203708424) (lf 68725718605853) (lf 68725718605853)) (node (lf 3506479) (lf 115454895603772) (lf 3506479) (lf 3506479)) (lf 119852807421968))) (node (node (node (lf 13624254603) (lf 95662612267032) (lf 13624254603) (lf 13624254603)) (node (lf 134152768102548) (lf 1135026961187029068) (lf 134152768102548) (lf 134152768102548)) (node (lf 139104127639725) (lf 81367887282196) (lf 139104127639725) (lf 139104127639725)) (lf 3187075)) (node (node (lf 3691192343) (lf 6862999529118679597084) (lf 3691192343) (lf 3691192343)) (node (lf 35738221977629) (lf 6376095780) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577781943) (lf 97862709297188) (lf 16577781943) (lf 16577781943)) (lf 864780749122306076)) (node (node (lf 4362346513) (lf 94565516804140) (lf 4362346513) (lf 4362346513)) (node (lf 59928551710733) (lf 81370034634760) (lf 59928551710733) (lf 59928551710733)) (node (lf 8657969217) (lf 828760194950823986) (lf 8657969217) (lf 8657969217)) (lf 13087146060)) (node (node (lf 11142112669538808283150) (lf 98963563397172) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1925349) (lf 134148204068872) (lf 1925349) (lf 1925349)) (node (lf 3440961) (lf 6980075588) (lf 3440961) (lf 3440961)) (lf 94563637493776))) (node (node (node (lf 774704907278172292) (lf 864791188308672536) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737953558581) (lf 138546787582036) (lf 35737953558581) (lf 35737953558581)) (node (lf 62129856946281) (lf 9002812830075578630164) (lf 62129856946281) (lf 62129856946281)) (lf 10938941456)) (node (node (lf 6107389979) (lf 864776895462899740) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 105014769811498) (lf 1564859) (lf 1564859)) (node (lf 16980599003) (lf 111055641018404) (lf 16980599003) (lf 16980599003)) (lf 95668451065902)) (node (node (lf 127005338427527) (lf 810743598491795502) (lf 127005338427527) (lf 127005338427527)) (node (lf 102158438020456222074355730) (lf 801731996492808200) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 3277077) (lf 101159633649720) (lf 3277077) (lf 3277077)) (lf 7516880963)) (node (node (lf 1573038) (lf 864793388674187322) (lf 1573038) (lf 1573038)) (node (lf 7047258181) (lf 76972793561100) (lf 7047258181) (lf 7047258181)) (node (lf 3359055) (lf 1062964968028864594) (lf 3359055) (lf 3359055)) (lf 98963563118608))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864793387331960848) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92487031301390908245950482) (lf 102262098198586) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852564549) (lf 747674508521160716) (lf 7852564549) (lf 7852564549)) (node (lf 3162451) (lf 134148204068956) (lf 3162451) (lf 3162451))) (node (node (lf 94568470126724) (lf 102259682131992) (lf 94568470126724) (lf 94568470126724)) (node (lf 66524816023607) (lf 91265840758792) (lf 66524816023607) (lf 66524816023607)) (node (lf 1657395039200723052) (lf 8707691946493453205524) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 102265520603152)) (node (node (lf 12550627475) (lf 864776898415689756) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268288241696) (lf 105015708975160) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250171) (lf 134148203773988) (lf 16846250171) (lf 16846250171)) (lf 837768497676632116)) (node (node (lf 8486322024707295297670) (lf 95662746730542) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132995625029) (lf 91265639432200) (lf 51132995625029) (lf 51132995625029)) (node (lf 3473689) (lf 1062950674377441336) (lf 3473689) (lf 3473689)) (lf 119857706909782))) (node (node (node (lf 1089541) (lf 7516880912) (lf 1089541) (lf 1089541)) (node (lf 33538930286643) (lf 981890277923471424) (lf 33538930286643) (lf 33538930286643)) (node (lf 7315742795) (lf 8707691942095406694412) (lf 7315742795) (lf 7315742795)) (lf 3342685)) (node (node (lf 5570207763) (lf 138546787221528) (lf 5570207763) (lf 5570207763)) (node (lf 105565532897460) (lf 801717705861644300) (lf 105565532897460) (lf 105565532897460)) (node (lf 16846315699) (lf 9002956945263654748180) (lf 16846315699) (lf 16846315699)) (lf 13087211536)) (node (node (lf 85837127663780156267462668) (lf 1134992876326748188) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 11953940565910645915652) (lf 6980100166) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 114852675792886373586534460) (lf 91264028999718) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 107214866579514)) (node (node (lf 102816082665643) (lf 819754096281436212) (lf 102816082665643) (lf 102816082665643)) (node (lf 104576584825608357357895706) (lf 945857082320945160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3309861) (lf 9003074058645175894072) (lf 3309861) (lf 3309861)) (lf 85763786211344))) (node (node (node (lf 11208417415) (lf 85769960259608) (lf 11208417415) (lf 11208417415)) (node (lf 33538661720085) (lf 8053702732) (lf 33538661720085) (lf 33538661720085)) (node (lf 68727060930667) (lf 945832893736435724) (lf 68727060930667) (lf 68727060930667)) (lf 3539313)) (node (node (lf 83418980840614172431630340) (lf 138546787581976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35738222026805) (lf 81370840555540) (lf 35738222026805) (lf 35738222026805)) (node (lf 138554908754100) (lf 93462515236900) (lf 138554908754100) (lf 138554908754100)) (lf 13086933016)) (node (node (lf 86441664369572614215221262) (lf 837764093791649836) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291179273090748661770) (lf 76970377445384) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 8707691958588081111082) (lf 2056439) (lf 2056439)) (lf 1135012670153392192)) (node (node (lf 33538124849165) (lf 1135006070465986612) (lf 33538124849165) (lf 33538124849165)) (node (lf 12839492372788973043788) (lf 129749620391944) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3359031) (lf 134148203970620) (lf 3359031) (lf 3359031)) (lf 810733698323546128))) (node (node (node (lf 13624500363) (lf 95665565057048) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957911) (lf 119852807913550) (lf 101717107957911) (lf 101717107957911)) (node (lf 138554371817644) (lf 1062930883167944724) (lf 138554371817644) (lf 138554371817644)) (lf 3473789)) (node (node (lf 100065692762246) (lf 810733702887145500) (lf 100065692762246) (lf 100065692762246)) (node (lf 33538661785629) (lf 860280998456541222) (lf 33538661785629) (lf 33538661785629)) (node (lf 13872496543863466164280) (lf 101159633616932) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 981891931620196380)) (node (node (lf 1368227) (lf 94565516869676) (lf 1368227) (lf 1368227)) (node (lf 12249124504285601153036) (lf 93461307228168) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 3293443) (lf 97863514685490) (lf 3293443) (lf 3293443)) (lf 13086916686)) (node (node (lf 16040452267) (lf 1135006070466347060) (lf 16040452267) (lf 16040452267)) (node (lf 1990887) (lf 8707529812508821061644) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 1099008059235991620) (lf 3178821) (lf 3178821)) (lf 95662612267024)))) (node (node (node (node (lf 1335429) (lf 105558753935376) (lf 1335429) (lf 1335429)) (node (lf 133602945179827) (lf 1135009369000935482) (lf 133602945179827) (lf 133602945179827)) (node (lf 16376496357) (lf 7453250294686092181516) (lf 16376496357) (lf 16376496357)) (lf 3408215)) (node (node (lf 5301739535) (lf 105558351282200) (lf 5301739535) (lf 5301739535)) (node (lf 4362543157) (lf 101161445556232) (lf 4362543157) (lf 4362543157)) (node (lf 7852679251) (lf 1098959680723976212) (lf 7852679251) (lf 7852679251)) (lf 13086851088)) (node (node (lf 14698373275) (lf 85769423781916) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 6979838012) (lf 1597507) (lf 1597507)) (node (lf 68727732084797) (lf 115454895603748) (lf 68727732084797) (lf 68727732084797)) (lf 98966985949236)) (node (node (lf 3825524745) (lf 95663149400110) (lf 3825524745) (lf 3825524745)) (node (lf 46734814781461) (lf 828755793682972680) (lf 46734814781461) (lf 46734814781461)) (node (lf 3440925) (lf 101161244327992) (lf 3440925) (lf 3440925)) (lf 10939727958))) (node (node (node (lf 4630585349) (lf 138546787303440) (lf 4630585349) (lf 4630585349)) (node (lf 33538661834789) (lf 105560633147456) (lf 33538661834789) (lf 33538661834789)) (node (lf 7181262891) (lf 76971988451340) (lf 7181262891) (lf 7181262891)) (lf 3309923)) (node (node (lf 12013707411) (lf 7516831768) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 909804096918732812) (lf 1531963) (lf 1531963)) (node (lf 68727597867109) (lf 1098959680724336660) (lf 68727597867109) (lf 68727597867109)) (lf 107212852920344)) (node (node (lf 86321998758028) (lf 7084360466799689891884) (lf 86321998758028) (lf 86321998758028)) (node (lf 12027736550504854511682) (lf 1062960569982378058) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980590836) (lf 945847186716393510) (lf 16980590836) (lf 16980590836)) (lf 981891933633462330)) (node (node (lf 6862972516324592599178) (lf 9297996781644673400884) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 137453651968154) (lf 1098979471933243400) (lf 137453651968154) (lf 137453651968154)) (node (lf 3162411) (lf 6979878972) (lf 3162411) (lf 3162411)) (lf 100059182202896))) (node (node (node (lf 1677860873) (lf 94563100622872) (lf 1677860873) (lf 1677860873)) (node (lf 101716973740181) (lf 8053751884) (lf 101716973740181) (lf 101716973740181)) (node (lf 62129722466349) (lf 1098955282677727244) (lf 62129722466349) (lf 62129722466349)) (lf 3375481)) (node (node (lf 810733704834072708) (lf 774704903049543708) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064504365) (lf 105015708942372) (lf 33539064504365) (lf 33539064504365)) (node (lf 2023543) (lf 93464662720548) (lf 2023543) (lf 2023543)) (lf 10939727896)) (node (node (lf 1237135) (lf 864785693971841068) (lf 1237135) (lf 1237135)) (node (lf 128656485138570) (lf 1062926485121237000) (lf 128656485138570) (lf 128656485138570)) (node (lf 1958079) (lf 93464662933546) (lf 1958079) (lf 1958079)) (lf 10939433036)) (node (node (lf 11068532865973856010252) (lf 98964100202548) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 778327) (lf 115454895603720) (lf 778327) (lf 778327)) (node (lf 3359035) (lf 111056849027140) (lf 3359035) (lf 3359035)) (lf 85767544340496))) (node (node (node (lf 42333143965709) (lf 98961147199512) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617327796375) (lf 119852807929940) (lf 100617327796375) (lf 100617327796375)) (node (lf 7584211047) (lf 747678908983590932) (lf 7584211047) (lf 7584211047)) (lf 3383707)) (node (node (lf 10330428900450345598996) (lf 9297978754052024352796) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 95509714830349899919687724) (lf 105014501081126) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 8389615731) (lf 1098979471933243428) (lf 8389615731) (lf 8389615731)) (lf 94568939356204)) (node (node (lf 3020201989) (lf 1135001672419557420) (lf 3020201989) (lf 3020201989)) (node (lf 12322920488879339913230) (lf 4563697672) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 3408145) (lf 909824987438334002) (lf 3408145) (lf 3408145)) (lf 13087146062)) (node (node (lf 96218744414351) (lf 100063074943030) (lf 96218744414351) (lf 96218744414351)) (node (lf 1925283) (lf 801717702841630732) (lf 1925283) (lf 1925283)) (node (lf 3342661) (lf 945866978596896842) (lf 3342661) (lf 3342661)) (lf 95665028186128)))) (node (node (node (node (lf 1335431) (lf 1135012667535654928) (lf 1335431) (lf 1335431)) (node (lf 133603213631667) (lf 105558754033728) (lf 133603213631667) (lf 133603213631667)) (node (lf 16577781927) (lf 8707628891700623392780) (lf 16577781927) (lf 16577781927)) (lf 3359067)) (node (node (lf 95667109314694) (lf 105561169854488) (lf 95667109314694) (lf 95667109314694)) (node (lf 8120639541) (lf 115455096930312) (lf 8120639541) (lf 8120639541)) (node (lf 7718199347) (lf 81370840334356) (lf 7718199347) (lf 7718199347)) (lf 13086916624)) (node (node (lf 33537050976269) (lf 85767678967836) (lf 33537050976269) (lf 33537050976269)) (node (lf 680003) (lf 6375915588) (lf 680003) (lf 680003)) (node (lf 68727329366077) (lf 134148203970596) (lf 68727329366077) (lf 68727329366077)) (lf 878307492667850806)) (node (node (lf 7046897701) (lf 95665028497454) (lf 7046897701) (lf 7046897701)) (node (lf 64327672045589) (lf 93465468026888) (lf 64327672045589) (lf 64327672045589)) (node (lf 3359007) (lf 909828285973217336) (lf 3359007) (lf 3359007)) (lf 119859854573658))) (node (node (node (lf 4630683653) (lf 774704900767711256) (lf 4630683653) (lf 4630683653)) (node (lf 64324987412517) (lf 981890279399964736) (lf 64324987412517) (lf 64324987412517)) (node (lf 15906726059) (lf 909804095509397516) (lf 15906726059) (lf 15906726059)) (lf 3309933)) (node (node (lf 12013756563) (lf 7516880920) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 1062926485121916940) (lf 138001260109995) (lf 138001260109995)) (node (lf 68727329169461) (lf 91263491948580) (lf 68727329169461) (lf 68727329169461)) (lf 107214597963800)) (node (node (lf 270363) (lf 810742496698466348) (lf 270363) (lf 270363)) (node (lf 98531217821735768159698950) (lf 134148203970623) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1056887) (lf 945847188192903206) (lf 1056887) (lf 1056887)) (lf 1135014320964337722)) (node (node (lf 8633913991695749628042) (lf 864790092018352180) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133398294557) (lf 6174507016) (lf 51133398294557) (lf 51133398294557)) (node (lf 3506477) (lf 111057654333500) (lf 3506477) (lf 3506477)) (lf 5234688016))) (node (node (node (lf 9597722763) (lf 94566053412888) (lf 9597722763) (lf 9597722763)) (node (lf 101167217918100) (lf 138546787303500) (lf 101167217918100) (lf 101167217918100)) (node (lf 110016824881924623630434348) (lf 765693303332306964) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3473785)) (node (node (lf 810733704834072708) (lf 9297933718055750565916) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570860077) (lf 6375915556) (lf 68723570860077) (lf 68723570860077)) (node (lf 7986896951) (lf 828760191729549348) (lf 7986896951) (lf 7986896951)) (lf 878300893853155356)) (node (node (lf 4362346525) (lf 94563637755948) (lf 4362346525) (lf 4362346525)) (node (lf 42336231399437) (lf 81367887151112) (lf 42336231399437) (lf 42336231399437)) (node (lf 8658067521) (lf 1062942977796309034) (lf 8658067521) (lf 8658067521)) (lf 119857706909772)) (node (node (lf 15906218125) (lf 98963563380788) (lf 15906218125) (lf 15906218125)) (node (lf 942187) (lf 129749620588552) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 115454895603780) (lf 3350935) (lf 3350935)) (lf 810742494416699408))) (node (node (node (lf 81000834017453136196747268) (lf 98963563118616) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 9076653869361651826838) (lf 1135026961187029076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16040943791) (lf 8707628896098669903892) (lf 16040943791) (lf 16040943791)) (lf 3506559)) (node (node (lf 1269787) (lf 837755300114546716) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 91266445205542) (lf 516151) (lf 516151)) (node (lf 8255135803) (lf 6979813412) (lf 8255135803) (lf 8255135803)) (lf 837765199141748782)) (node (node (lf 3691307015) (lf 1135001672419835948) (lf 3691307015) (lf 3691307015)) (node (lf 102158438020456222141603906) (lf 129749620129800) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 3522833) (lf 1062947375842820146) (lf 3522833) (lf 3522833)) (lf 13086933076)) (node (node (lf 12886327468) (lf 1135007169977696310) (lf 12886327468) (lf 12886327468)) (node (lf 1876069) (lf 909804095509135372) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 1098989367538286666) (lf 3342663) (lf 3342663)) (lf 98961147199504)))) (node (node (node (node (lf 1597579) (lf 7516815376) (lf 1597579) (lf 1597579)) (node (lf 8929043885775664726162) (lf 105561169952832) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8121032807) (lf 828739301813977100) (lf 8121032807) (lf 8121032807)) (lf 3490139)) (node (node (lf 1224996691971784716) (lf 5771984920) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524816023577) (lf 134148203995144) (lf 66524816023577) (lf 66524816023577)) (node (lf 16443662515) (lf 8707773011286746021908) (lf 16443662515) (lf 16443662515)) (lf 119859854393360)) (node (node (lf 85835946946058649289785356) (lf 85769960718364) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 46734412128261) (lf 12818645060) (lf 46734412128261) (lf 46734412128261)) (node (lf 114852675792889672658419772) (lf 765703200144965670) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 100066497790006)) (node (node (lf 1400875) (lf 1135002771931463726) (lf 1400875) (lf 1400875)) (node (lf 51133398278219) (lf 97863514603528) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522847) (lf 101162049830968) (lf 3522847) (lf 3522847)) (lf 13087211632))) (node (node (node (lf 1105927) (lf 864776894657298456) (lf 1105927) (lf 1105927)) (node (lf 64325524332597) (lf 1135012667536048192) (lf 64325524332597) (lf 64325524332597)) (node (lf 16846250155) (lf 1098955282677530636) (lf 16846250155) (lf 16846250155)) (lf 3441009)) (node (node (lf 29139004497941) (lf 119854821228568) (lf 29139004497941) (lf 29139004497941)) (node (lf 1126004372998078634) (lf 81370236354580) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139104664576181) (lf 91266444738596) (lf 139104664576181) (lf 139104664576181)) (lf 13086851096)) (node (node (lf 221199) (lf 9297969755648862617644) (lf 221199) (lf 221199)) (node (lf 43435877294091) (lf 76968229961736) (lf 43435877294091) (lf 43435877294091)) (node (lf 1007727) (lf 1062940778773151782) (lf 1007727) (lf 1007727)) (lf 107215269298240)) (node (node (lf 59926403964965) (lf 98961684267060) (lf 59926403964965) (lf 59926403964965)) (node (lf 68725718556749) (lf 111055641018376) (lf 68725718556749) (lf 68725718556749)) (node (lf 3522863) (lf 115455700910140) (lf 3522863) (lf 3522863)) (lf 7516389392))) (node (node (node (lf 11476787339) (lf 95662746484760) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 8053981260) (lf 1499191) (lf 1499191)) (node (lf 139104127590573) (lf 81368424153108) (lf 139104127590573) (lf 139104127590573)) (lf 3375485)) (node (node (lf 5838675991) (lf 7084360458003596869660) (lf 5838675991) (lf 5838675991)) (node (lf 68723839311925) (lf 12818645028) (lf 68723839311925) (lf 68723839311925)) (node (lf 135805928259766) (lf 97863514603556) (lf 135805928259766) (lf 135805928259766)) (lf 89620667269148)) (node (node (lf 303139) (lf 94566053675052) (lf 303139) (lf 303139)) (node (lf 59929625468997) (lf 81370839941128) (lf 59929625468997) (lf 59929625468997)) (node (lf 3162371) (lf 9002839868166017318962) (lf 3162371) (lf 3162371)) (lf 10939727948)) (node (node (lf 11142328850567594852366) (lf 98964100268084) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1990885) (lf 1099008059235991560) (lf 1990885) (lf 1990885)) (node (lf 3473729) (lf 129749620588612) (lf 3473729) (lf 3473729)) (lf 94563771711504))) (node (node (node (lf 85771370446980) (lf 100060658843672) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339772813337) (lf 138546787582064) (lf 31339772813337) (lf 31339772813337)) (node (lf 70926084186217) (lf 828743699323617300) (lf 70926084186217) (lf 70926084186217)) (lf 89620666875920)) (node (node (lf 10537361555) (lf 864776895597117468) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 860288695843356722) (lf 1564855) (lf 1564855)) (node (lf 16980598971) (lf 115454224400420) (lf 16980598971) (lf 16980598971)) (lf 981891932828155950)) (node (node (lf 819750800901554310) (lf 819750797209681966) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 133055538421954) (lf 828753594659684360) (lf 133055538421954) (lf 133055538421954)) (node (lf 3326229) (lf 909828284765143096) (lf 3326229) (lf 3326229)) (lf 13087146068)) (node (node (lf 1573036) (lf 864793390553235514) (lf 1573036) (lf 1573036)) (node (lf 7047258149) (lf 1062926485121433612) (lf 7047258149) (lf 7047258149)) (node (lf 3408207) (lf 1098993765584699474) (lf 3408207) (lf 3408207)) (lf 98964099989520))))) (node (node (node (node (node (lf 1106053) (lf 102260219002896) (lf 1106053) (lf 1106053)) (node (lf 92487031319405306755432466) (lf 102262635069498) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852564517) (lf 747674510937079820) (lf 7852564517) (lf 7852564517)) (node (lf 3195219) (lf 1099008059235991644) (lf 3195219) (lf 3195219))) (node (node (lf 1171471) (lf 102260219002904) (lf 1171471) (lf 1171471)) (node (lf 3825655833) (lf 105015306240008) (lf 3825655833) (lf 3825655833)) (node (lf 1657395039200723048) (lf 9002839851673342902292) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 105564055535632)) (node (node (lf 14698111123) (lf 9298023790048298139676) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705601568) (lf 6375899196) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846119099) (lf 111056849027108) (lf 16846119099) (lf 16846119099)) (lf 864790095440904244)) (node (node (lf 3825524773) (lf 95663149383726) (lf 3825524773) (lf 3825524773)) (node (lf 64327672045651) (lf 91266444738568) (lf 64327672045651) (lf 64327672045651)) (node (lf 3490073) (lf 1098979471933276216) (lf 3490073) (lf 3490073)) (lf 119859854393430))) (node (node (node (lf 872488965) (lf 8053751824) (lf 872488965) (lf 872488965)) (node (lf 31339638579237) (lf 105560633098304) (lf 31339638579237) (lf 31339638579237)) (node (lf 7315742763) (lf 76970377838604) (lf 7315742763) (lf 7315742763)) (lf 3318163)) (node (node (lf 5570453523) (lf 5637783576) (lf 5570453523) (lf 5570453523)) (node (lf 12416630964) (lf 828739303625916428) (lf 12416630964) (lf 12416630964)) (node (lf 16309182643) (lf 81370840530964) (lf 16309182643) (lf 16309182643)) (lf 138549404860432)) (node (node (lf 85837127663781805736230924) (lf 1134992876326813724) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 97926681115943859833552900) (lf 129749620613190) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139105067245805) (lf 91266444918822) (lf 139105067245805) (lf 139105067245805)) (lf 107214866645050)) (node (node (lf 102815948431499) (lf 7084387492795500675124) (lf 102815948431499) (lf 102815948431499)) (node (lf 137453652033738) (lf 101161244229640) (lf 137453652033738) (lf 137453652033738)) (node (lf 3326245) (lf 111055641018428) (lf 3326245) (lf 3326245)) (lf 94560952975376))) (node (node (node (lf 91269532598407) (lf 1134992876326060056) (lf 91269532598407) (lf 91269532598407)) (node (lf 64325524299813) (lf 5772050508) (lf 64325524299813) (lf 64325524299813)) (node (lf 68727060930661) (lf 9002956940865608237068) (lf 68727060930661) (lf 68727060930661)) (lf 3277173)) (node (node (lf 83418980840616371454885892) (lf 6641602571436743295004) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738222026797) (lf 1062930883168428052) (lf 35738222026797) (lf 35738222026797)) (node (lf 134706416615604) (lf 93463052107812) (lf 134706416615604) (lf 134706416615604)) (lf 119857706909720)) (node (node (lf 1269911) (lf 9297996777246626889772) (lf 1269911) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 909804095508938760) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 2056431) (lf 93464662868010) (lf 2056431) (lf 2056431)) (lf 1135014321366990912)) (node (node (lf 59927477723173) (lf 98961684283444) (lf 59927477723173) (lf 59927477723173)) (node (lf 12839352759550854397980) (lf 134148203773960) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3424567) (lf 129749620686908) (lf 3424567) (lf 3424567)) (lf 837755296490422288))) (node (node (node (lf 7453250302387237781643) (lf 1135002771930857496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669491) (lf 7516880974) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135037413930598572) (lf 1098959680723779604) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506557)) (node (node (lf 31337759285257) (lf 9297969746852769595420) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570810925) (lf 860285396503117862) (lf 68723570810925) (lf 68723570810925)) (node (lf 13872528070710259417144) (lf 101161244229668) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 89620667564060)) (node (node (lf 1400995) (lf 94566053740588) (lf 1400995) (lf 1400995)) (node (lf 12249124504285601103884) (lf 97859890610184) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 3178765) (lf 1098976173398392882) (lf 3178765) (lf 3178765)) (lf 13086933070)) (node (node (lf 11745419407) (lf 864791192066850870) (lf 11745419407) (lf 11745419407)) (node (lf 1892547) (lf 9002677717688710758412) (lf 1892547) (lf 1892547)) (node (lf 3227973) (lf 115455700910150) (lf 3227973) (lf 3227973)) (lf 95662746484752)))) (node (node (node (node (lf 1597573) (lf 981890277923356688) (lf 1597573) (lf 1597573)) (node (lf 102816485367955) (lf 1135009369001164858) (lf 102816485367955) (lf 102816485367955)) (node (lf 7047274567) (lf 7748398199865981878284) (lf 7047274567) (lf 7047274567)) (lf 3424599)) (node (node (lf 5301985295) (lf 105558753935384) (lf 5301985295) (lf 5301985295)) (node (lf 35737953542169) (lf 4228349960) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852679219) (lf 909808493555908628) (lf 7852679219) (lf 7852679219)) (lf 10939383824)) (node (node (lf 8043618171440365453450) (lf 85769960652828) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 12818645052) (lf 565315) (lf 565315)) (node (lf 68727732019261) (lf 1098993765584617508) (lf 68727732019261) (lf 68727732019261)) (lf 98966986162228)) (node (node (lf 7046897703) (lf 95665028448302) (lf 7046897703) (lf 7046897703)) (node (lf 64327135158293) (lf 93462515236872) (lf 64327135158293) (lf 64327135158293)) (node (lf 3473693) (lf 101162049634360) (lf 3473693) (lf 3473693)) (lf 13087211606))) (node (node (node (lf 2483134469) (lf 8053981200) (lf 2483134469) (lf 2483134469)) (node (lf 33538661834773) (lf 105561170018368) (lf 33538661834773) (lf 33538661834773)) (node (lf 16040960235) (lf 76972793757708) (lf 16040960235) (lf 16040960235)) (lf 3342691)) (node (node (lf 14161191059) (lf 8053702680) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487979) (lf 945832893937762316) (lf 33539064487979) (lf 33539064487979)) (node (lf 68727597867093) (lf 765703198936973348) (lf 68727597867093) (lf 68727597867093)) (lf 95668450738200)) (node (node (lf 10537353364) (lf 810742496027377708) (lf 10537353364) (lf 10537353364)) (node (lf 12027664488512300269574) (lf 115455701016658) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16980590828) (lf 91265639677990) (lf 16980590828) (lf 16980590828)) (lf 102265521045562)) (node (node (lf 8633913991695816810658) (lf 864790089602433076) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 1126020317460381850) (lf 4563894280) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244331) (lf 129749620391996) (lf 3244331) (lf 3244331)) (lf 102258473893904))) (node (node (node (lf 2885787659) (lf 94563637493784) (lf 2885787659) (lf 2885787659)) (node (lf 134702591025331) (lf 138546787287116) (lf 134702591025331) (lf 134702591025331)) (node (lf 68726792233005) (lf 1062926485121990668) (lf 68726792233005) (lf 68726792233005)) (lf 3408249)) (node (node (lf 85771907383428) (lf 774704903452196892) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064504349) (lf 12818284580) (lf 33539064504349) (lf 33539064504349)) (node (lf 8121147507) (lf 93465468026916) (lf 8121147507) (lf 8121147507)) (lf 138549404860440)) (node (node (lf 104463940632718) (lf 864785694508711980) (lf 104463940632718) (lf 104463940632718)) (node (lf 1053962173196812426) (lf 81366276538376) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 137455464202430) (lf 93465468239914) (lf 137455464202430) (lf 137455464202430)) (lf 13086916684)) (node (node (lf 11611234445) (lf 1135006070466002996) (lf 11611234445) (lf 11611234445)) (node (lf 778319) (lf 1062964968028782600) (lf 778319) (lf 778319)) (node (lf 3244349) (lf 111057654333508) (lf 3244349) (lf 3244349)) (lf 85769423388688))) (node (node (node (lf 42334217707533) (lf 98961281417240) (lf 42334217707533) (lf 42334217707533)) (node (lf 135801968418983) (lf 7516897364) (lf 135801968418983) (lf 135801968418983)) (node (lf 7584211023) (lf 9002758786880050085908) (lf 7584211023) (lf 7584211023)) (lf 3408255)) (node (node (lf 10330428896601853558792) (lf 7084387479601361141788) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 95509714830349899516968988) (lf 91265841004582) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8389615723) (lf 4563894308) (lf 8389615723) (lf 8389615723)) (lf 94566053601324)) (node (node (lf 88255274414894044026257412) (lf 981879284283686956) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 50033618231379) (lf 111055640756232) (lf 50033618231379) (lf 50033618231379)) (node (lf 3440913) (lf 945853784457363506) (lf 3440913) (lf 3440913)) (lf 13087211598)) (node (node (lf 8781505959233624260750) (lf 100063611813942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1990851) (lf 828739301008506892) (lf 1990851) (lf 1990851)) (node (lf 3162439) (lf 111057654480970) (lf 3162439) (lf 3162439)) (lf 95665565057040)))) (node (node (node (node (lf 1597575) (lf 5637767184) (lf 1597575) (lf 1597575)) (node (lf 133602945163411) (lf 105558888251456) (lf 133602945163411) (lf 133602945163411)) (node (lf 135255904018598) (lf 9002776796880513089548) (lf 135255904018598) (lf 135255904018598)) (lf 3391835)) (node (node (lf 10035172900632860393480) (lf 1135012667535654936) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279119897) (lf 6376095752) (lf 66524279119897) (lf 66524279119897)) (node (lf 16577896691) (lf 1062930883168206868) (lf 16577896691) (lf 16577896691)) (lf 10939449360)) (node (node (lf 51129237020685) (lf 85767679016988) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663171) (lf 111057050353732) (lf 1663171) (lf 1663171)) (node (lf 68727329235005) (lf 129749620686884) (lf 68727329235005) (lf 68727329235005)) (lf 100066497495094)) (node (node (lf 7046733833) (lf 95665565368366) (lf 7046733833) (lf 7046733833)) (node (lf 64327135043605) (lf 1062942977795899400) (lf 64327135043605) (lf 64327135043605)) (node (lf 3440927) (lf 8707773031077955321912) (lf 3440927) (lf 3440927)) (lf 119857707155546))) (node (node (node (lf 4630814725) (lf 783712100156669976) (lf 4630814725) (lf 4630814725)) (node (lf 64324987412501) (lf 981890279936835648) (lf 64324987412501) (lf 64324987412501)) (node (lf 16040943819) (lf 76971988516876) (lf 16040943819) (lf 16040943819)) (lf 3285391)) (node (node (lf 14161240211) (lf 8053751832) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109979) (lf 81370236092436) (lf 138001260109979) (lf 138001260109979)) (node (lf 112434676557187077582258228) (lf 91264028819492) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 102265520603160)) (node (node (lf 270359) (lf 8043591158634331406380) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 129749620686943) (lf 1663051) (lf 1663051)) (node (lf 1056879) (lf 9002956955159259398182) (lf 1056879) (lf 1056879)) (lf 105564055633984)) (node (node (lf 1417261) (lf 864790092555223092) (lf 1417261) (lf 1417261)) (node (lf 68725718605901) (lf 6979813384) (lf 68725718605901) (lf 68725718605901)) (node (lf 3359023) (lf 1062960569982206012) (lf 3359023) (lf 3359023)) (lf 5637341200))) (node (node (node (lf 10403029131) (lf 1135001672419213336) (lf 10403029131) (lf 10403029131)) (node (lf 134152768102578) (lf 119854284357708) (lf 134152768102578) (lf 134152768102578)) (node (lf 110016824868412175078228012) (lf 801722100888141844) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3506553)) (node (node (lf 98966516703364) (lf 6641611578635998052380) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723570860061) (lf 111057050353700) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986667575) (lf 97860561813540) (lf 7986667575) (lf 7986667575)) (lf 878301993364799516)) (node (node (lf 2214797329) (lf 94563771973676) (lf 2214797329) (lf 2214797329)) (node (lf 59929625469003) (lf 81368424022024) (lf 59929625469003) (lf 59929625469003)) (node (lf 8658034801) (lf 1062942977796407338) (lf 8658034801) (lf 8658034801)) (lf 119859854393420)) (node (node (lf 129753983303820) (lf 98964100251700) (lf 129753983303820) (lf 129753983303820)) (node (lf 106994141370981130044981282) (lf 134148203970568) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375425) (lf 115455700910148) (lf 3375425) (lf 3375425)) (lf 819749693805658128))) (node (node (node (lf 95118293049483) (lf 98964099989528) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653868811560468630) (lf 8053981268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16040911023) (lf 801722101559345172) (lf 16040911023) (lf 16040911023)) (lf 3539327)) (node (node (lf 3959660571) (lf 837755300651417628) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 1062954526560845862) (lf 516143) (lf 516143)) (node (lf 16980599027) (lf 129749620326436) (lf 16980599027) (lf 16980599027)) (lf 95668451049518)) (node (node (lf 100617059360903) (lf 6715425586424339398702) (lf 100617059360903) (lf 100617059360903)) (node (lf 102157552558725185994768402) (lf 134148203511816) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3178773) (lf 1098976173398655026) (lf 3178773) (lf 3178773)) (lf 119859854393428)) (node (node (lf 1425580) (lf 864793388137316410) (lf 1425580) (lf 1425580)) (node (lf 7315726437) (lf 945832893064970252) (lf 7315726437) (lf 7315726437)) (node (lf 3162443) (lf 9003074068540780544074) (lf 3162443) (lf 3162443)) (lf 98961684070416)))) (node (node (node (node (lf 1335443) (lf 8053686288) (lf 1335443) (lf 1335443)) (node (lf 8929061900174174208146) (lf 1135012667535753280) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66528037642341) (lf 7453313345080875483148) (lf 66528037642341) (lf 66528037642341)) (lf 3539291)) (node (node (lf 1224996691971784712) (lf 119852807847960) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8120639513) (lf 666609717040283660) (lf 8120639513) (lf 8120639513)) (node (lf 16577880275) (lf 9002920916466635718676) (lf 16577880275) (lf 16577880275)) (lf 10939662352)) (node (node (lf 85837127537679366701088780) (lf 1134992876326518812) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940565911115702338) (lf 6980100164) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 114852675792889672658288700) (lf 765703203097755686) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 100066497855542)) (node (node (lf 32438747504683) (lf 6863008549512073887796) (lf 32438747504683) (lf 32438747504683)) (node (lf 67626206978123) (lf 1098976173398310920) (lf 67626206978123) (lf 67626206978123)) (node (lf 3178789) (lf 1062950674377703480) (lf 3178789) (lf 3178789)) (lf 138549404860528))) (node (node (node (lf 4764803079) (lf 85767007469592) (lf 4764803079) (lf 4764803079)) (node (lf 31339638464533) (lf 1135012667536113728) (lf 31339638464533) (lf 31339638464533)) (node (lf 15772246187) (lf 909804096717406220) (lf 15772246187) (lf 15772246187)) (lf 3457393)) (node (node (lf 46731190542357) (lf 1135026961187029016) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126004372998078618) (lf 81370236370964) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139104664461493) (lf 1062940778772611108) (lf 139104664461493) (lf 139104664461493)) (lf 13086867480)) (node (node (lf 516123) (lf 819749697698054188) (lf 516123) (lf 516123)) (node (lf 50032947060747) (lf 747674506507681800) (lf 50032947060747) (lf 50032947060747)) (node (lf 1007711) (lf 1098969576328986662) (lf 1007711) (lf 1007711)) (lf 981891934036115520)) (node (node (lf 33538124898317) (lf 98961818484788) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995575837) (lf 115454224400392) (lf 51132995575837) (lf 51132995575837)) (node (lf 3162419) (lf 1098993765584617532) (lf 3162419) (lf 3162419)) (lf 8053260304))) (node (node (node (lf 13624270987) (lf 95663149137944) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407855638) (lf 138546787516492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138554371817700) (lf 945837291111481364) (lf 138554371817700) (lf 138554371817700)) (lf 3391869)) (node (node (lf 5838921751) (lf 810733700068573212) (lf 5838921751) (lf 5838921751)) (node (lf 35738221912093) (lf 6980100132) (lf 35738221912093) (lf 35738221912093)) (node (lf 13872528070710259515496) (lf 1062947375842476068) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107212853313564)) (node (node (lf 319523) (lf 94563637772332) (lf 319523) (lf 319523)) (node (lf 51132458639373) (lf 1062930883167813640) (lf 51132458639373) (lf 51132458639373)) (node (lf 3187075) (lf 97861098766386) (lf 3187075) (lf 3187075)) (lf 13087211596)) (node (node (lf 11142328850567594819598) (lf 981883682867068980) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1876163) (lf 6789068428839538032652) (lf 1876163) (lf 1876163)) (node (lf 3506497) (lf 134148203970628) (lf 3506497) (lf 3506497)) (lf 981879282806915088))) (node (node (node (lf 94567463469188) (lf 100061195714584) (lf 94567463469188) (lf 94567463469188)) (node (lf 66524279136309) (lf 76972189384712) (lf 66524279136309) (lf 66524279136309)) (node (lf 13577380161132323242088) (lf 828743699860488212) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 95668450738192)) (node (node (lf 10537361547) (lf 864776895999770652) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 97862910771250) (lf 1564847) (lf 1564847)) (node (lf 16846315739) (lf 6174572580) (lf 16846315739) (lf 16846315739)) (lf 95668451278894)) (node (node (lf 1035927981531652258) (lf 819750797746552878) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119860928987282) (lf 91263491948552) (lf 119860928987282) (lf 119860928987282)) (node (lf 3375385) (lf 945857082320977976) (lf 3375385) (lf 3375385)) (lf 13087211604)) (node (node (lf 1466419) (lf 864793391090106426) (lf 1466419) (lf 1466419)) (node (lf 7852630117) (lf 1098955282677268492) (lf 7852630117) (lf 7852630117)) (node (lf 3440975) (lf 1098993765584797778) (lf 3440975) (lf 3440975)) (lf 1135006070465789968))))) (node (node (node (node (node (lf 1138821) (lf 105558217064464) (lf 1138821) (lf 1138821)) (node (lf 102816619602099) (lf 1135009369000869946) (lf 102816619602099) (lf 102816619602099)) (node (lf 6778560549) (lf 765688906493804556) (lf 6778560549) (lf 6778560549)) (lf 3277139)) (node (node (lf 1140973575) (lf 1135009369000722456) (lf 1140973575) (lf 1140973575)) (node (lf 8120639543) (lf 97862910623752) (lf 8120639543) (lf 8120639543)) (node (lf 1657395039200706664) (lf 81368424349716) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 107215269134352)) (node (node (lf 12550627467) (lf 85767142080540) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705568800) (lf 111057050353724) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9298289549712696230074) (lf 111057654333476) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 98961147199523)) (node (node (lf 2617548809) (lf 95665028431918) (lf 2617548809) (lf 2617548809)) (node (lf 51132995624981) (lf 1062940778772611080) (lf 51132995624981) (lf 51132995624981)) (node (lf 3375389) (lf 909828284765208632) (lf 3375389) (lf 3375389)) (lf 10939662422))) (node (node (node (lf 1409359877) (lf 138546787287056) (lf 1409359877) (lf 1409359877)) (node (lf 31339638579221) (lf 105561169969216) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449960523) (lf 909804095509331980) (lf 7449960523) (lf 7449960523)) (lf 3514795)) (node (node (lf 10134659219) (lf 5772001304) (lf 10134659219) (lf 10134659219)) (node (lf 12886417590) (lf 76972189843468) (lf 12886417590) (lf 12886417590)) (node (lf 2007157) (lf 1062930883168403476) (lf 2007157) (lf 2007157)) (lf 138551552344080)) (node (node (lf 86322065875085) (lf 6715425585324827770924) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687948871) (lf 111057050501194) (lf 56630687948871) (lf 56630687948871)) (node (lf 139105000128748) (lf 1062940778772791334) (lf 139105000128748) (lf 139105000128748)) (lf 102265520832570)) (node (node (lf 129205167038635) (lf 837768491838160948) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410617757850) (lf 101162049536008) (lf 120410617757850) (lf 120410617757850)) (node (lf 3457321) (lf 115454224400444) (lf 3457321) (lf 3457321)) (lf 95660598820880))) (node (node (node (lf 1677795335) (lf 810742494416699416) (lf 1677795335) (lf 1677795335)) (node (lf 64325524299797) (lf 119852807913548) (lf 64325524299797) (lf 64325524299797)) (node (lf 68727060930637) (lf 76972794019852) (lf 68727060930637) (lf 68727060930637)) (lf 3309941)) (node (node (lf 99516339626131) (lf 7084324429206577840156) (lf 99516339626131) (lf 99516339626131)) (node (lf 35738222026781) (lf 105014500835364) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135041812513980596) (lf 909820588183601188) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 119859854393368)) (node (node (lf 1269903) (lf 864785691555921964) (lf 1269903) (lf 1269903)) (node (lf 128657491845314) (lf 76971988058120) (lf 128657491845314) (lf 128657491845314)) (node (lf 2056383) (lf 93465468174378) (lf 2056383) (lf 2056383)) (lf 10939383884)) (node (node (lf 59926403915789) (lf 98961818501172) (lf 59926403915789) (lf 59926403915789)) (node (lf 12839492372788973043740) (lf 111056849027080) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3506487) (lf 1099008059235991612) (lf 3506487) (lf 3506487)) (lf 864776894657298448))) (node (node (node (lf 1155085) (lf 819754091852234776) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 138546787287118) (lf 101717107859607) (lf 101717107859607)) (node (lf 138554371768492) (lf 747678906567671828) (lf 138554371768492) (lf 138554371768492)) (lf 3539325)) (node (node (lf 84626873552489231146975240) (lf 819740899725983772) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723570810909) (lf 860288695038050342) (lf 68723570810909) (lf 68723570810909)) (node (lf 13872528070710125199416) (lf 101162049536036) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 89620667629596)) (node (node (lf 1466531) (lf 1135001672419541036) (lf 1466531) (lf 1466531)) (node (lf 61028197556295) (lf 101158828146696) (lf 61028197556295) (lf 61028197556295)) (node (lf 3326221) (lf 97862709444658) (lf 3326221) (lf 3326221)) (lf 119859854393422)) (node (node (lf 16040452263) (lf 100060793241654) (lf 16040452263) (lf 16040452263)) (node (lf 1990891) (lf 747674506507878412) (lf 1990891) (lf 1990891)) (node (lf 3260741) (lf 6980075590) (lf 3260741) (lf 3260741)) (lf 95663149137936)))) (node (node (node (node (lf 1138823) (lf 105560632983568) (lf 1138823) (lf 1138823)) (node (lf 133603213615283) (lf 1135009369001230394) (lf 133603213615283) (lf 133603213615283)) (node (lf 6912794663) (lf 765688908641288204) (lf 6912794663) (lf 6912794663)) (lf 3490135)) (node (node (lf 11745222795) (lf 981890277923356696) (lf 11745222795) (lf 11745222795)) (node (lf 66524816023605) (lf 6375899144) (lf 66524816023605) (lf 66524816023605)) (node (lf 7986896947) (lf 945837291111743508) (lf 7986896947) (lf 7986896947)) (lf 13086867472)) (node (node (lf 1286173) (lf 1134992876326453276) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 6980100156) (lf 581699) (lf 581699)) (node (lf 70926889492573) (lf 6980075556) (lf 70926889492573) (lf 70926889492573)) (lf 1135006073083625524)) (node (node (lf 7046750217) (lf 95665565319214) (lf 7046750217) (lf 7046750217)) (node (lf 64327672045637) (lf 93463052107784) (lf 64327672045637) (lf 64327672045637)) (node (lf 3490077) (lf 1062950674377506872) (lf 3490077) (lf 3490077)) (lf 138551552344150))) (node (node (node (lf 4630618117) (lf 138546787516432) (lf 4630618117) (lf 4630618117)) (node (lf 64325524299827) (lf 1135012667535818816) (lf 64325524299827) (lf 64325524299827)) (node (lf 16846266603) (lf 1062926485121630220) (lf 16846266603) (lf 16846266603)) (lf 3178861)) (node (node (lf 12013723795) (lf 138546787237912) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 76972190040076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68727597867061) (lf 801731996492808228) (lf 68727597867061) (lf 68727597867061)) (lf 98966985670680)) (node (node (lf 10537353356) (lf 810742496161595436) (lf 10537353356) (lf 10537353356)) (node (lf 12027736546106338197510) (lf 6980100188) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980541676) (lf 91266444984358) (lf 16980541676) (lf 16980541676)) (lf 107214866874426)) (node (node (lf 8633859947400709554314) (lf 864790089736650804) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51133398294605) (lf 4698112008) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326251) (lf 134148203774012) (lf 3326251) (lf 3326251)) (lf 105557411430416))) (node (node (node (lf 5033271307) (lf 981879282806915096) (lf 5033271307) (lf 5033271307)) (node (lf 134702322573461) (lf 7516897356) (lf 134702322573461) (lf 134702322573461)) (node (lf 110016824881924623630630956) (lf 9003074034455920082956) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3424633)) (node (node (lf 98966516703378) (lf 774704905331245084) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723570860085) (lf 12818350116) (lf 68723570860085) (lf 68723570860085)) (node (lf 8121147479) (lf 1062942977795899428) (lf 8121147479) (lf 8121147479)) (lf 783715955829489692)) (node (node (lf 2214830105) (lf 9298023798844391161900) (lf 2214830105) (lf 2214830105)) (node (lf 51132458688581) (lf 747678904554258440) (lf 51132458688581) (lf 51132458688581)) (node (lf 8658067577) (lf 1062942977796112426) (lf 8658067577) (lf 8658067577)) (lf 10939449420)) (node (node (lf 15906218155) (lf 98961818550324) (lf 15906218155) (lf 15906218155)) (node (lf 876645) (lf 1098993765584617480) (lf 876645) (lf 876645)) (node (lf 3277117) (lf 1062960569982206020) (lf 3277117) (lf 3277117)) (lf 85769960259600))) (node (node (node (lf 42334217805837) (lf 98961684070424) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 138546787303508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7584210991) (lf 6789167512429386874900) (lf 7584210991) (lf 7584210991)) (lf 3441023)) (node (node (lf 10330428900450345598984) (lf 837755297698627612) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 532543) (lf 945860936248999974) (lf 532543) (lf 532543)) (node (lf 8389615707) (lf 111055640952868) (lf 8389615707) (lf 8389615707)) (lf 810743601377476654)) (node (node (lf 1368103) (lf 94566053969964) (lf 1368103) (lf 1368103)) (node (lf 63227757764691) (lf 6174310408) (lf 63227757764691) (lf 63227757764691)) (node (lf 3457297) (lf 8707809056576439468082) (lf 3457297) (lf 3457297)) (lf 138549404860494)) (node (node (lf 12953444525) (lf 1135007169977614390) (lf 12953444525) (lf 12953444525)) (node (lf 1990819) (lf 76969840771084) (lf 1990819) (lf 1990819)) (node (lf 3211591) (lf 1062960569982353482) (lf 3211591) (lf 3211591)) (lf 1135002771930857488)))) (node (node (node (node (lf 1204363) (lf 5771984912) (lf 1204363) (lf 1204363)) (node (lf 6863008549520194945170) (lf 981890277923455040) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66528037642343) (lf 801717703512834060) (lf 66528037642343) (lf 66528037642343)) (lf 3440987)) (node (node (lf 10035172900632860393480) (lf 5235114008) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4362543129) (lf 6980100104) (lf 4362543129) (lf 4362543129)) (node (lf 16846332147) (lf 1098959680724041748) (lf 16846332147) (lf 16846332147)) (lf 13086933008)) (node (node (lf 51131384569877) (lf 981870486714220572) (lf 51131384569877) (lf 51131384569877)) (node (lf 1728707) (lf 115455096930372) (lf 1728707) (lf 1728707)) (node (lf 68726792364093) (lf 134148204068900) (lf 68726792364093) (lf 68726792364093)) (lf 107214598209590)) (node (node (lf 7046897673) (lf 95665565597742) (lf 7046897673) (lf 7046897673)) (node (lf 12618104422856248672278) (lf 97860561813512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3473695) (lf 945857082992246840) (lf 3473695) (lf 3473695)) (lf 119859854639194))) (node (node (node (lf 10000375941) (lf 810733698323546136) (lf 10000375941) (lf 10000375941)) (node (lf 33538930286629) (lf 9298140903429819285568) (lf 33538930286629) (lf 33538930286629)) (node (lf 16040943787) (lf 76972793823244) (lf 16040943787) (lf 16040943787)) (lf 3375473)) (node (node (lf 14161436819) (lf 138546787287064) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 860278798225293332) (lf 138001260044443) (lf 138001260044443)) (node (lf 112434676543674628493180980) (lf 909818389160312868) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 107215269134360)) (node (node (lf 270351) (lf 810742498443296812) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 134148204068959) (lf 50033081294923) (lf 50033081294923)) (node (lf 1056831) (lf 91266445180966) (lf 1056831) (lf 1056831)) (lf 107215269232704)) (node (node (lf 33538124898341) (lf 9298023803242437673012) (lf 33538124898341) (lf 33538124898341)) (node (lf 51133398229021) (lf 129749620326408) (lf 51133398229021) (lf 51133398229021)) (node (lf 3457327) (lf 1098989367538040892) (lf 3457327) (lf 3457327)) (lf 5771558928))) (node (node (node (lf 11476770955) (lf 810743593928343576) (lf 11476770955) (lf 11476770955)) (node (lf 134152566751380) (lf 119854821228620) (lf 134152566751380) (lf 134152566751380)) (node (lf 110016824881924623227781164) (lf 828743699055018004) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3539321)) (node (node (lf 1237015) (lf 783712102706954268) (lf 1237015) (lf 1237015)) (node (lf 35738221977645) (lf 115455096930340) (lf 35738221977645) (lf 35738221977645)) (node (lf 16577880247) (lf 97861098684452) (lf 16577880247) (lf 16577880247)) (lf 837759151358033948)) (node (node (lf 4362346521) (lf 981879282807177260) (lf 4362346521) (lf 4362346521)) (node (lf 51132458688525) (lf 945837291111350280) (lf 51132458688525) (lf 51132458688525)) (node (lf 8658034753) (lf 828760191998033970) (lf 8658034753) (lf 8658034753)) (lf 10939662412)) (node (node (lf 1433647) (lf 1135006070466052148) (lf 1433647) (lf 1433647)) (node (lf 1892581) (lf 129749620686856) (lf 1892581) (lf 1892581)) (node (lf 3408193) (lf 1098993765584617540) (lf 3408193) (lf 3408193)) (lf 94563100622864))) (node (node (node (lf 95118293049477) (lf 1135006070465789976) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515577) (lf 138546787516500) (lf 1515577) (lf 1515577)) (node (lf 131407344877742) (lf 801722104512135188) (lf 131407344877742) (lf 131407344877742)) (lf 13086515216)) (node (node (lf 6107144219) (lf 9297996768450533867548) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 1098983323579875366) (lf 1581247) (lf 1581247)) (node (lf 16980599019) (lf 134148203708452) (lf 16980599019) (lf 16980599019)) (lf 107214061338670)) (node (node (lf 127005875364007) (lf 810743596075876398) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020455122562727954) (lf 765703198936973320) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 3195157) (lf 1098976173398753330) (lf 3195157) (lf 3195157)) (lf 7516880931)) (node (node (lf 12886327468) (lf 864793388271534138) (lf 12886327468) (lf 12886327468)) (node (lf 7852597349) (lf 76971988254732) (lf 7852597349) (lf 7852597349)) (node (lf 3490125) (lf 115455700992082) (lf 3490125) (lf 3490125)) (lf 98961818288144)))) (node (node (node (node (lf 1597587) (lf 138546787221520) (lf 1597587) (lf 1597587)) (node (lf 8929061901273685835922) (lf 105558754050112) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8121032805) (lf 828739303424589836) (lf 8121032805) (lf 8121032805)) (lf 3244381)) (node (node (lf 1224996691971768328) (lf 7516815384) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 106115288719541) (lf 76972189581324) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577880243) (lf 945837291782946836) (lf 16577880243) (lf 16577880243)) (lf 13087146000)) (node (node (lf 85837127663781805736280084) (lf 85769423863836) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11953868503918561476612) (lf 129749620613188) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 114852675792889672121417788) (lf 801732000116785190) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1135007172595253302)) (node (node (lf 90068884478223274941366282) (lf 7084369478396991160372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133398212635) (lf 101159096745992) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227941) (lf 1098979471933538360) (lf 3227941) (lf 3227941)) (lf 138551552344176))) (node (node (node (lf 4765048839) (lf 85767544340504) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864357) (lf 5637783628) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224444023324234301610) (lf 8707773006888699510796) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3482023)) (node (node (lf 46732801155093) (lf 8053981208) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998013082) (lf 909808494965243924) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 138554908754148) (lf 1098969576328445988) (lf 138554908754148) (lf 138554908754148)) (lf 13086916632)) (node (node (lf 778267) (lf 819749698234925100) (lf 778267) (lf 778267)) (node (lf 99740291233317385855918146) (lf 828739301008310280) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 974959) (lf 828755793951522858) (lf 974959) (lf 974959)) (lf 105564055928896)) (node (node (lf 59927477723179) (lf 98963563315252) (lf 59927477723179) (lf 59927477723179)) (node (lf 68725718556701) (lf 6174572552) (lf 68725718556701) (lf 68725718556701)) (node (lf 3227955) (lf 6980075580) (lf 3227955) (lf 3227955)) (lf 138546786795536))) (node (node (node (lf 11476885643) (lf 981880382318559256) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407757334) (lf 138546787582028) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135037413930598572) (lf 81370034765844) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3416479)) (node (node (lf 12282159251) (lf 810733700471226396) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311917) (lf 129749620613156) (lf 68723839311917) (lf 68723839311917)) (node (lf 113643749955258445950943288) (lf 1098976173398310948) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 89620667285532)) (node (node (lf 352291) (lf 981879282807193644) (lf 352291) (lf 352291)) (node (lf 59928551661581) (lf 1098959680723648520) (lf 59928551661581) (lf 59928551661581)) (node (lf 3219847) (lf 909824986230259762) (lf 3219847) (lf 3219847)) (lf 138549404860492)) (node (node (lf 11745452199) (lf 98964100481076) (lf 11745452199) (lf 11745452199)) (node (lf 1876131) (lf 666609715228344332) (lf 1876131) (lf 1876131)) (node (lf 3522881) (lf 129749620686916) (lf 3522881) (lf 3522881)) (lf 94566053412880))) (node (node (node (lf 94568470126730) (lf 100063611633688) (lf 94568470126730) (lf 94568470126730)) (node (lf 4362543159) (lf 81370235961352) (lf 4362543159) (lf 4362543159)) (node (lf 13577380161132323242088) (lf 7748461254658811691028) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 98966985670672)) (node (node (lf 12550643867) (lf 8043645193033766928412) (lf 12550643867) (lf 12550643867)) (node (lf 1581121) (lf 97862910967858) (lf 1581121) (lf 1581121)) (node (lf 16846315707) (lf 6979878948) (lf 16846315707) (lf 16846315707)) (lf 95668451344430)) (node (node (lf 1035923583015338118) (lf 9297978763947629002798) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 133055068520594) (lf 91264028819464) (lf 133055068520594) (lf 133055068520594)) (node (lf 3408153) (lf 101161244262456) (lf 3408153) (lf 3408153)) (lf 138549404860500)) (node (node (lf 92484965266054652776169490) (lf 9298023806540972556346) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7315693637) (lf 6272640659568023879692) (lf 7315693637) (lf 7315693637)) (node (lf 3490127) (lf 9003074072938827055186) (lf 3490127) (lf 3490127)) (lf 100060658843664))))))
set_option maxRecDepth 524288 in
private def p19132 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x185632f86148b63197c2d846298cd618a22b1c66b0ac5184e33586128c1319ac30445f98cd617e22e5c66b0b95170e33585c28c6b18d432246218c6a18822e7c6350b9d187e324861e8b9b19242e643d58cb20f522adc6590ab5180e32c86028a8319c42a0466d8cea1502334c66d0a8118b633985408c5719bc2a046298cd215021eac62907a9166e31683d48b3318ac1ea41438b32050a2cbc597028516562cd81428b2716540a145638b26050a001c5630005156e2ad80029c9b056c1fe8e4c855f0bc415742b185e20ac21d0c3c907410e5e1e5839687330f2c1cc436b879a0daa1a0c31106810d161888344867f0c4419f437786260dda745c2f91d1d317e17c8c5e9d0b0c5c7454e6b88563a12734c3151cd1398e18a8e6a9caf0c5472b4e51862a398a715c2f91c5507b617e81ec835705940d541af82ca06ba0d6c16503590d2618a8348868f0c541a3426f85f609ba139c2fb04e509d617d827486f70c5c1bd42c185f20b0215dc2f905750ae617c82b88303058c0c0417d82c605f20c1c163030506c60b281b0842f059c10b421b82ce086a1bec31706f905ee0b1817a84e30bec138421f82ce087a10cc167043108760b3821c836705940d9434b862a0d2a1a6c31506990e0618b83809c2b0c5470a447582ca11d22c0c1671ca109f6328858082370544034827d0276046a74fc03306453a76062857b0645183e313860e8b8b19442e24e9b83460ae2636c0ff025131a619186478bd2191a084cc6918d9035608480d49d33059c27d84f5043d3a5e048808f00410c8e18683229d2b0f9400a817e9a5713e4295437f862e0dfa634ce9518d20e546954e95871a0e246334e93871a374a2c8c5e10b213a4607c84f306da0e82747c4fb0575317662e8cfb18b60e1c67e464f8ca2193a43cc29d050e0a6443c4b59976a2d240898b5a96733a3c5ac811702322ce25accb5902262d1a747cb53168204545d94d3586a20d7c62049e5995237741c58dfa81870c3401980c30af60c8a1bfc4a506fd21fe4f2887e98db31b469a838b1a613a366458dbd071636ba1bfc0b706fd209645a804b1049115e01b81cd08ad0af617c82bc8b5f174c2d749e5852e0a144f2487f90fe09fc4494e8b815a0e02744c41308221532101c1610405388618b80ad06fd317e27d82bc98bb388462e838318bd38861c8838b1a1530fe50d890d058e281261cc31706fd16d671085b4986b02240ee42bf85f20afa619c2f909f60afa433c0ff025d11d621e8063036111ce23a847307e10c7e186831e85030a044338c3506a23122433c28110ce0d3c61c49a387f20c8a433c355050330fc61e835b186509e613c88670502267c14d89a285030a0414489b490cf09e443a8867050621a2743c35706a6376a742c15f00a20682741c3ff064917a631285e88af3028c0188249071a38d42bc80c28af717ac2e9857a97ab2f2c5ea8389177d3a061ad835d169539fe1f083e30a0d39f6060811e9cf7151c2a2854302ee09d40a581ec9cf315442778447076a147c2418e778cba197c31c4e758aa60c0a704c0751c1201040104e4f87fa00a47274e45880210940af804d1c8a067c739ce1d0b3939c6028819e8b7b19642de4e6f9cde10142008de29cdf34041fe8d0284bb0bcc12e4e6d80560c8210ac021099208541384e6b80b20d22734c10101fa0d22733c66b0b69162632f85889ca713447294e659c4217e2041c4f709ea0fc203fc07f000e020a0bfc16302fd398e02c834a86130bdc1844e618276026a72fc4f90a59397607b83a29cb711bc2424e5988de05c40ee4e5780b20d3272ac43108c1394e179817108de07740a0825e9ca3129405b821a9c9f056c726c245038a05b2725c6310b3d3926304866b0af9391e2ae85e29c8b056c01681c702d9390e21184509c83144c1e74e3f8642115471ec5e50c6319243184e39848a144c25b45ab9c7216aa71dc03700f515862b08645096d17d62fa8e398cb2178a71bc38d0146031271ac405049205b22bcc5a10c6a15e2719c0db099e03bc2728e318b0a189c32a4e2d85e60364268825f09ca170c335864a81ab13e41d440cf81aa0024067445780ae01e2229c3151c590f3e22b83cf08a538be211835508a938b621e8063069538ae28182ba9c530fc423b84970a99389e02b81df035d389605480a70299332e0df8cca9c13049c03a814d014e058c03d8021024e38222f8c6250be1388e2a084850cd2388633586368bdb19642fa455d8aba17b270fc0ab01a1331e2128423198d387632c85aa9c37088406946078ac2181a317c0ad019917be00b80cc8abf157c2f745bf8bea196431745ad8aa212122b7c5bf0c9216b2233c63f0add118e23383d908c5132607080df0041130e27c810107510c16177830484fb01a404a427b89920f6c261427984f209ec14a827d10f109ee13c89e504f6224a13cc28f04f20a3443f4e19828a04ba70bce171b160d4c6c94e1786ae0d746c34e1581fa04041a64e1386be3692708c147025d38361c783831b31356e6ad8c2f06ba37026adc35f06b630aa114cd5b0452383260bcc1717de08cc6184229845233dc1128d649ab7356c11d8223046e337a707c36d0ea108a6114823f19a938367068d5b9ab608bc1228cd29ab733ac1158d5a9c1b33846ab82331b09382e0208e0980860532703c03701a5) (ReplayFast.packedGroup 6 0x6d42bc82971e6906b656382fb05ee3ce4150819d85f60bf413f897505f226745638927033a2b8c0d681ab0866015c57a81c715410a8613f8ae905f60be44ce82ad15c6073c0e68af5154226841af8aea84ff0bec17b82a104fd2b9e17e82f703e109fe79b82f704fe2b9a79ec2fd05ee07e213fc27f050a21a279dc2fb05ee0a8279cc2251e693cde7998ae5158e08ac5744f3585422b9a799c2f905f60864780849b156e2bdc1248ac69e6311bc2414f2f85b61962796c2f109e218a2764c55902b23b22795c36d066e3ca61d78dea893f128c24f451f89e2147a49cc08d12713c9e085850507513aae7558306855f13c41574f2589aa037412f4f2381b6133c1cb466787820b543334f2188da120a78fc53b08f93c7614480d909a2097a748c4211d213c6e26784e0816b0a043378dcb06be37ba058c0b50162053278cc44b088e25ca78bc2f901fe053278ac0ff057d3bee06e8efa9e27088478082289e2303fc62f4f0f8936131273ec0f7076639f24dac1510aa201ac4da4ef38c523bca729c1510ae2163c729487581fe21d2786c1a3057d3c2e06e84d50286171c12e4f099dee026a783c59304fa039a76dc1551db53c16277851e9e07150c26b8e2107513c0605582168b9317243364eff862e0c541d34efd81fe04b277dc4d504b93be676f80ee9deb15440a884491ddf01a471f466781ea13c433381209dbf09f42c94ed78b2214722a3c5470a5939c628181a7057d39b613e85d9060d349e5db8d27030e33d2619c3d907ce13124f1c63d0901277e0f2827293bb0554025809c93b70c14090858f0bb9272e045809a93833b4c19149b5888e3bba43ac1a318650ac607a82b08ff711bc72c85b5090517f607d80fd00410ac616a82b08ad7040409745358ff63b5c3fd8e6d13ba15ac4ef855113c615644da830904ee14d44e087fb13963b7c1b4887513b617f40258e709dc3126471049dd8ff639b44e089df0ad61fec4e5846d1dc2019c09781011cd2277419b8ef506c20d7c6e5426b829a09ac0f64ef588da0cdc77a4ef788ce165a77ac4831cca0da2770ce3f0136111c2b48ee113c517ee30a85fa9d87036c7614ef38c6e120a76bc15510e93b0e0778ed701393afe07f8c329d4b150c2964ea389ee06cc0ea4e7589f614b24eac55305923b224d4c0ad01a125e619b893988e20da224fc49f0a99076e23881da91c7140c15f456b91c6270475189df0ff6238c4e0806b1cea278c2b58939136a15640a8897908ce176c75f830692f3054475249398ff6238c4e0806b02a207bc49c807f12f226a475289cb0ad211b404585f91d8525e61688c2a8ad725e44ef87fb11c6270473a89e302a201ac044809b0ad211bc2b585890bf221d44e589d51d8602f44d480f5023939d64ef87fb11c6270403581510aa2111c77789791de607bc4da82e11cea3aea779c9c113be111c28487fb11c601ac49c807f08c63bc61748c2e9ddf02242378e3e9d770b8475d4eed82ea09cc775c54903d90ac627882b09dd310cc0d64ee78aa63b96182851f1dc719142eb4ee18bf20da476fc335066e277476ec4f91d713b6e76c809e9d8713ec7614ec58ab23b12761c369066a0cdc76189dc9db303bc76bc27d0ad93b5609d8ec89da716942f54ed19cce15a21d1c4f3066e0e8a767c4c904e50dae046836a9d9b38e404d43ad8a0a0eb2765c0dd07313aa62368ea89d930c14755809a9d8f11bc7624e759d8a175c29d8e749d8b3abc32184829d63111c2a883c101ee13bc19b851f1d620e8a2c3c6130b0d3b0e08583aa8ccf147c2c8c5910ccd3b0607c83a29d7f0a5c43a4ebd81b603ba75dc55306093ae608083aa9d6f11b41b44eb581ee0ee4759c4ef07453ac62e98664890f02f408f4481890e14d42404eaf82a63ab62ac83049d5715c42ee4ea981160da2753c63d09093a96736809a8c87177c3214ea3877a2752750c06f0896072a74dc5850bb93a4623684849d1f17e42b44e87813a38e424246078c0e179a741c4ef074139d6322851e9ce3036c7044e6d8116272a730c5e90b3116be2d7859a9cbb036c075400380061662729ce61024139160a1862c9c7f026c2418e398ae6190a71ac4ef0c4938b6045809c9c4f02dc252821c9c1309f40774c35806e382210ac2fb0429268e1868e3e90ff0a1c7294879851238b233ac4051c7119ce17c8e9a8ce30f24748466f86b23a1a335c02b1345197e17a8c348cbb21e443f465985de39d22bcc15b0af119461868e828c93071c722463f861a39b2313c42b1ce118961e48e5c8c3700c471a45e182ca389a0ffc16103fd0c1e177830683b70bd40ed41a182be06820cfc15f033d0cae187832a86630c3c198425f85e6097a0eec2f503b9076617a81d886870c441a1416d82b605b2102c161040908060b0820086070bbc181430185de0c02190c30d06410c76186831c864b0c34192432d861e0cb2197c30f065d0cce187833286e70c4c1b9437986260de21bac31306e90e8e1e483a286d30f341b445958bc216522efc5e10bbd17262f085c88b7717842dd45a98bc216a22b9c5e10ae5050e31381428b1f189c2c745f78c4e17da2ffc6270bfd174e313861a8ae3189c2b845858c4e16122d2c5d30b49159e2e985668b83174c2e040038c4a000a31ec63f0c7916de31f85b68b4f18fc2d3460d8ca21832322c65f0cb9)) (q (ReplayFast.packedGroup 6 0x133c06d8ac709c9285e1dc8a169f9b153c0a780bd095a3f32389c6b705121c4a7e7c171170911de1f183e708ed19a61e683a309e619a27e6c0d909a23ed27e5c28d0a693b7e06d8ede823f0efc08f416182c20c4a7d7cfaf01d53f260b1816704dd3f1e79684f105aa196c28e46698c2a19a2107c20f05793f162a784ad09c13dfe6da8f7f1b593d6e1468f5a918f0b9c4634f5b82ae3d6a7e1c0bf09623ed27adc0bb05b23d6a299c0370199139e105827081e302fc2108555096203c2271c4e70a66138a7e0c10107013efe0b881089f7b297c25889c291ab02fc05e88d48b2312b4257886e823f14742c8811e9f7712cc29a4fb9895a113a7d1c54f095a3e8a2e4c50b0b913ede05e81229f6b2b1c2704093802e00440494fb381ba0e5a7d8cfb31f6223827d9c0bb017a274a7d8c0bf12313ebe2c286551f153c9617984d50b923c927d6c20704ad3eae1b683969f5339240774f8781b20a247188f8a9ee715547c34363866e0d8a1d2c0d91ee504161d583a5020a30e21ccc4cf07313e9e01a83249f4b38940714fa38776148a76fcedf01d53e86059814c9c6338c40774f9f8a2e144c6cf4333881e0cca32cc3510ca1167e08581030701113e0778e3109c104d6227859e8267054c1708658824b18542eb4123824604cc09240f189ce19542c280ed81e204d40764f9d853a22427cdc043030134266808bfb06a634227ccca49089229327cbc10b05813e267c48d091a020d3c688430386062bbc2724f95895e3c6a7acc4af1eb1202e05f880a9f270d641b44f9192ca0a6c4a44027804e2daa7c7c0ab04353e364988967095e25927c5c4d109c93e267c48cfd06aa33e27c4c35106b634127a6cf4d09c93e1e23e84e51f0b193c31d4f838c7a11f2613cc2706a230927c0cf8119f20d645f84f8186be0d445f94f7f86a630ba7bec05700f9156e2ad80c492e712cc25889729beb378c6fa8353189d3dee32584e09dd3003c0d74c3587b60f5c1308ee90022087a2e0c16318690c4e18985c095ef124c57b4f0b87963c2a10ac3ed0429268e1ff89a28be30d442f84ec78ab23b1a7b6c0b31ed93d262038f489ef30fe474f4af187fe2bc24bcc08d12f10e8e07c83a29cb30bd472c4f77880e3dda026c1c100993abe16e8eae965300d45944ebb82a63aea335c30d0cd5189e0af86268bc307342f04f77806a0c820cfc3f90c7d01360268425033d3dd624d824d09893dce268825c9ee3068c15f4f6f849604b27b6c1491ed7127c10e4f6982ae03aa361c6c10d860fc27b3c15302b2055c3d14db19ece0d6c1a88db09ecf36a41aa8da49ecb0db41d98c9e9e9300d47a44f6380ae06c27b0c1d100f939ce304864a8c37056c30d8e730c4d3d7e1258e1e9ebb02ac01b80d09e730e0c1a78f389eb703ac74d83028b83029424985c09eb312c453b4f578bd6159c4d54f55886606c27a9c57d01dd3d46055821c9e9f0fec016816c9c5f101c7174f4d8c9e18aa7a5c29d1c6515862b085e69e930c947698e2e83b702340ed4f478ab211b40ac8ea79d4e0c1a7a2c55906013a9e75385da9e873b8c28e4f41815a0df276ac431068d276e1e0806b02a215441708ed513b50afe282810b057d220617082d511013b962a984ef1dc917c621183ff0be102c60588c389e7f09140e1816c9e7713e41d24f398736291a79bc43308c13cd6218834a9e670f840bf4f0f887a0d32780c1c5186101c6027835900e13ba613081809c970d7c1904e3f8a8612f42944e2f806a05b22e6c5cd0b3d2ca6016802916852c6e0d2810705712bde052822b040a2bdc0b64b0d849e3c3a580c01701012be600b807c8407080c57bc5bd0b392bd60a989da86ef0294249837695e30d44211845495df177c32b45c1840a17042cd4aeb8aae138432b85df060d2b6e2ab8306928b0b844a24acf87b20f9c25f49d582b227524fcc1d300f915d616a89f88ab7156c2ba4a8983a61182542c00f00f917c61928e3d08a111960e984648b33111c71f4217893230e20f9c5f10b3106760ce81f307f60fe456741f39636101c56d419d833a085c5428a8903e52ba62e2859283e72c6c01a82fb05fa0bdc0bd817d1416003c1f08b0103e60be417e81b315f206d40b68b0d0b3a0ab470e8e6b06962ca2572c3e108b92a2654282fb05ee064c0ca82a715112b8e20484bf07ce1172566c0ab043d2b2606d8f1b158f38c40754aa188623942542c2fb05ee19741538aca844b0f9c2604217844a088410b8ac9150a3cec5654a8584462b32112c221150a08ac1128aa0956f001400880d095433cec5814a85842e2c040ca8a8494170be417d82fd02f6004410f83e302f9085e17c82fb05fa086410b83e30022060a4d5c04d00e1268621e806303650d0e21583428b4710040b68e4b1c5d06760ce8aea8af3003c03d419d95e206741ad835d15ea2a8417e82f703a607da0cecac7006a101c0ce822115d215e40b685a30bd20c82195c40d0655267e028842b068901ce0278072933b002400b807a92eb0b1c1708a0a924f02dc252821e91b310c422e444f8c62113a2bccac7036a07140db85788b0316ec33641ab85f20bf40d5457995ea2b8c17c82fd1dd10a8616389aa84ff013403941ad91b6236416488e48357015c0d5419d85f20bec17b827f158e06b457282190b023c04799849b15de2adc4cf819d15ee) (q (ReplayFast.packedGroup 6 0x41161f483dd08b940660b2901893eb0b544fa5043884a115278fcf1f0a353d76080812c9cfb3c4407f88671eba04b22c3c3b31cfa161c3384b0580ba0d2a55ccb09160a0e4455c50418812117281fc277061140f614f8308a077042c28282bc890f0b842434ed795de137a280c3df07de12fa243c3bf1dae121a1d6c10b075913f627e850107e1181e20186068bdf001c2f74a6b87920f2c535503983a62a7a1a0c02f068217d4190503787c2118281ac011019940ce7278b049c83072472049f980b200dc4fc4341879a0f241a04201891a08cc1005031871e40be1e4902e8c0f0e24191860707920f2c2458372a05f14441e1433f879a0f24211833e86570f341e5832a8683013c1a0502d87920f2c0518374865b00f4196434588460d12215c15f08553d2e0aa804b1e953c3e0318f0e95f3002457c502b8016006403e41419c16060a04bc141012d40a624f8218994f329c64a834f19353eee2568fba893b128424e854c9a170e1467d4c4b8712342a622ca4d137612bc5254c419882312c61d8f391889409e0a781510f61125e24b84950a99409627783b10a310c1616f83049ddf054477750238ab23aaa810c0c701923a5a724c0bd01d639241cb433388b20cca270c15909c1407e26784e49d57056402584e19d5602721c6c0db099e155c18385d904fa18343278f691e460e34270439981b60e6274dce9b0e2516d621085550112396c2da8e58a03b14fc242501b82d2072a7eec3d907ce3f726fec383071e37f27eec4f71fb940660b181ec9dd73bac13a501782b20c126f9cdf31c060e6c6fe458187620db46fd4471879a0bd4238858103b9404e755809aa01b37641c38dd483ef07b40fb5007861207ea666cccd037e33ca7fac2991fe93ffe17f81f89fef0aa41384f37839e3cda1b4c13b06d13fae16489229eaf0e544e04ed3880e404a6a4c441200d34ee0aa8fea89cf135c27343a585120e921b5c47106d51fee17a87fa84d70bf41354cbd852e0a6445a4c15997a305450d4cbd85320a744444cad9eae0c8260ac2971141301e5f48d489407286450182c712151e263c4879306da1dea5f4cbe9180d30364a38fff11912fa60e481bf038a2fa2603cc0d17de06ec6034c0d838e34ea5facc2d0372351a30fc61f0bc92f466048c0d17a206f45fa838917f930360e181b7181a0e2460a4be797ce06f46564c11838606dc5ff81891821302665e81b703863022691cd2319da06246d54d319bc206246984c6798b6319c0c48c929807300c5f88189186d34b66968cfd0312376269bc4211ee534860a98cc896b32ce45ac8119032a32e25accb7d16b230140898c61030e31aa5c1cb83196f32dc0ca81871a6d1046208817c8b5f3484389442b885616bc3134cc999921c4a756c2071d1534ee0e081c919852e9e5d38d3b1a2a061c5eb4ba7974e2dcc0c48b86974f06545d34d218c863fda683ccc91d5933462d2816c9993190c7fc434380a20d0a65eccc5037a2fc25ffc1c3036e2ffa65dc00b20192f466688cc50712332206ac0d51e692f3e1c78383179d2e0e5c18b6f03122f42602cbf9030e301259ecb3d03122d2265ccbf9031e2f9a65bcd0f031e32e24e0ce2f080e00d44e04cb182ea0a9a0c5c18b054d31fe683818f196d2e9e65e818f1a292dee63e8c85071231fa061c0a30716030a5b0ce2f1da63dda0c6c2590317098412b4185831606145b88b61031a2d9a0c2cb7b032606145c24b7b96f62e9a0c5ccb1032e062c0c88cba99633484658818f19cd34860ca81871a4140565e0818916fd404e1ff83f91a2940461fd8401080e377a6ccc41102fd2dee0c48b7a96af2d5c1ca838b1b312d5e6c8838d1b112d568088b5516ae0e245af5011a0220e541c58bcea0232f141c68bbc960300245804cb599fe32d40c78b6aa01f2e4c0c48b769a4b122c25b4b7d9a4a2ed45b4818916f934966928cf3031e32ca692c187032a34927fac4211fe9403600e81672017033412b44a5894a063c0ca8cac894b33340c38d1c816f129405b500980622d52803c3ff1cdd40161788668a007055c14d8712a00330b40e38cf29a9330bc6a481b919e93ffe16382dd12853fd62ab8ff5060d3ff616889f49ff7327c1c48c908e27156418346b38d660a6c3894ff98ab2120a7fbc55908fd373e0d18f148f8b13bc07b83b9074119be33782c905c223d2337c925058e283a140c7c5102502d614080b50cde0d841ae8dce9feb2bbc2714e3181b638c478d4487877e121a7f9c4cf1c891f163e287c705aa200a7f8c4470a3d3fbe16682cf1209285e50b8a1c9fdb0f041db83bd14e51f1616482e10f893cbe257854f02b20a3c7978aef1e353fae0ab814f0f8d355e63d8d5704623382199c45b07e102de05b8380807f00fc1994fe98016006403d4579800a15e27f3c5551f853f96063812880ab053c17980548d671c4c14186b29637081c58d4fe38976082c12a4fe18a8a14b27efc2c911dd3f7626285269fb7111c7024fd986a63252181c55706053f5e2238a1a9e1728ec48082d513f510de16182d905b623da02ac0f51e15014e02a805302990c6e21b81ae8633017c0a6400386360c640014fc7899e3f1a62fc20718be05141384fd5886a3942040c0370bde02027e6c2891f993f4e18b8f270f313e167c284e29fa3183c2ee4fc381b6133c14a8fc2958f) (ReplayFast.packedGroup 6 0x14b423784e908421a9c711469b8eea1d0436387850d3605546f747678f261d04220877d0ece1b1c34d846d02aa0a6c664477d8e8a000c2b986fb061211bc13b8d368ee72ffc5f3476d86da3eca3aec4cf0ee51d1626787848e831df41f683dd0eda1d743c687450f2e1a1c25f87408e8b0c5418b8f2a8e831d743cd877d062e1e8482283bb088e37e46ed83891c091cf60e981308e73133c3c743698bfe174c19b83691d651a9e1e583c90f091a8e18a904e8d3f13ec295469785c21fea345c01b001a01ea102c493040919de2108e228adf05540258ed088bf0cdc71a4451803e00340664205814a0ab4102856f1cd510de07f82b886f30f2c1e48378854310dc150437188da1d221b7c3ff0382114471e863e8677055c14b871286730bfc0fd432992f222d2193c555011611b42108e86861709a40c0407999720654602400380f21a8c34f84210d1e19dc34986970d16000c1dd83af0d4e1a1c34d400388be0c9c194830b062a0c5c6f68df71bb20ce419d836f06e2000a22fc3171bce37241c18de480f315cc22f80788c4b2e9c5c1851716f9117e18481ef08be006c006862500fa04c2312c3e9003e0f7400680d104a21184297445f83de006c00686250e72117c03e886688bf003400d801f07da087c22f807d025d117e1ee83e908be2a241f68315062e1cf425f8257024e02d46f9473d87ba043c35f83ed003e003426380d1062e042662e8109030e2d5239cc3ed003e006c1f4800d053e034477f812d028e03fc0d8821d1dd5189654482fd07da007c00a83e907ca00340f3818104d20a7c068812d01fe141c2a640798ae6006c006862503de01e239bc55508423d2a343c315062e3cea312c62503de1a1a35bc04b16711a1e1ee83e908c1189618a80b50dba007c00a801b001a1aec02580cd167117ee75b85fb0c49047e06084b3023d18066dd8dbf070636aa2b9c7390d0e15cc76d87410e8a154418a90450e6e111c5e18bc91e420d4c32085710131147e16a851e8ae70c5418b85731e761cf22b9c6871db61d0439c808b1e123adc3008573013a055435b4f09803e005400d800d066e415a77fc14502593b6e343804b0d6d354e6fb838b1949332e6a98ccb1a21354e0db81c51aa537be14d838c9513040477f473b87760ebc3cc46bf8dc2164e2c986bf02aa1a4a2c9c693151203cc07f872505e204043ba83c91db604c43bd8f331e1211046f78f310172050c2c9864104fa3fe439d830904ee03ac35f4f3388da1d8a784c315016a1d3276dca890d263b6c39d8f091e633cc435f4f0981e6056407f872505e237bc08087750792019c7844edb951237bc03381010eea0f2407f872505e203cc76d8f0902aa05a276dcf3102d137be0458762951304bc03386bf1e622a2439d830904ee1a4c0258eda95131d3477f8775151241143c08315076a1dec2238def1dd30cdc3b14a898d7e04b405c812f1e663ba4544852e9dd3055c7744a8987ba0fa45444f338ab21dea798c0db0ee53c2e7b783089dd3129c3be829b15921dca769c0fb018e04b2766c4a106f534267c08d08886f0b840d642a1835a10dc1504cdf99be091445a4cdf99be31941178c5499bf08b41238cde885f0b2428f442d885a10bc2a64ecb9f622104060887291e73c2c76588f305c22832765c2c71fd53b2626a80db1f523b2a6b2d0111da634041fa8cfe811f0bf40478061029931e617389fe98d331a425b4c75855a347a446c169111910ce06d8fa90731074621981d11ec52bd628c8e7708fd2ba618481f892f308cc122824918e922d645a82310486359245acc8b045631e2458c0d915d20e92452c2e7095e148a112c3d9044906b60d684371fde23b22f0c49f043d16662a88598880b0f6c22e4137880a3cfa04fc1df1e66178204cc099026e027a442c5550bb2176c327863d10fb4074272459585e603642ca44458956111428c47fb8aa603dc1dc8af489ff022c7644169916a22cc3da84ff109a05a441f806902a222642258421090219042b8809b0116229227fc8b30aaa10843da8169107e05440f7885d011222640358ecd1cb5083e27f820e863315447f841cb82fa05ec1f08ee882d322d41848169063221344598421039622dc224829f10fa09dc2a784810c76193c7c54169863221340e588b710de0b942c8827b02d233da18cc1ef113221740e588b70f6a22cc0448551088e1fec798887d0c76193c45a8421061209dc14f859109c5072e3da9059116222cc0e5885d08de22d445285550842226424282cb9cca25e20e5c899063221bc0f7884d00da112c0e58e7d1109072e0b482cb039616c431c8481084222d282cc1011dba397c09689f993f204ba18cc30904ee0a7c43e88b509a20c640f7884d1166155421084e50ca618f4240844b11310c6645a8309053e21f442e87b50b6a22ca02dc05b06313b460b8808908de197c5bdced101392d5e5ab8b7a9f7b0a4414e8534988b31147dd8fbca0af1cdc39a80208d771aec35c8020a0ab10840cc5053a0a63f2c4505053851e0a6c435505186da3c8a736c0ed02ae39b2827d04501694136218834c9f4b055c1c64c139f4a05325fdcbfb036e304a6f9c3dd07da1d743a687590ec21d5421084ad097e37ca825c16503a93e7614c8f9c947322fc14b8a38a093112c2268a769e333c644b7844d14f5411e1f583df08b9)))) (q (q (ReplayFast.packedGroup 6 0x594005834b0e8e0f34236808b03d21d3c1c690191dd6151406b81451d720b0435d87530e4205543ad82f109e603e42aa8ff2871b059c0b1874f003a004c00c81650016051c0a582750996150c75c82c10eb61aec3a987210aaa036c0aa82f109e603e472241e98d12058c0b2871503d207b4344801d00260064005874b0e9e1d6c35d828902aa0e3439a81ef205638420f4c7150e8e022c1e683eb00320d2c17e801d0026002c2a281e91d721d2c35d87530e9e038c06d815509aa0db40a6839701e616543084523866e17ea290c0bb0a3b012c076450d9b8633c41198d60898f0fbc1ef84c6885f059c0b28436874b0e940fc43ed80962e7a1d2c6ad0dfa19f41848277074a055402586f90dfe133c06d8555089d0f965c982ad17350e960b384a7074a08a412a86ee874b09dc1f484a702ce0fb43778257053e02e437886ad01b21bfc1f286f302ca19f402580e70afa170c1d28f1d055a2d8c0c48b9281cf055402580e687db0fa4122822f0cfa059c356804b16c90fa60b18b7c87cb059c0b284370d9e0ae415d86ad02c605142a182750de20e8438086ff1f9a1bd21eecd2919ee061c5dc43a182ce059474543678a4614c42904317a03e39cc1cc431580b238ea189c3910716365a180c5531e860c02165c2d5136d0a0e14182db05b22472141c9d705c2237a0c1c5591d4d034e2ac8e6c819b055c74d8f6880f7100c191401f89aa1db200dc46f05963fe200ac5450a55003627d8f1101fe14ac586812c8007000c069874d1c1e0c52001c00301a601ec00d800d0e4613ec00a86dd10ce3afc7b0852c802b034c3a683150766043c00f80150036003418b86bb019a02f464f40038b260c5400183e90e8212b42a7842f079a0fb41ee84bf01a60ec42779025050637a4599865b06ce1a9c314400380060fa41d883148007000c0c184ef0629060e1f683dd097e0fa43a084ad16660a0c2178de906ce153c1e6851d0cb618a426780d30ea1000e28683e90e8212b41d0801507ca177c001857303060c241f683dd097e0a0c21183e907da0f7425f807b003e003418b8ddd1bd237ec4f28d3907fe0344125815d081e08841898d748bbf0e841f48741095a0fb41ee84bf05fe1acc1538d9e8743177c81e857305de0fa4069874107420c522efc31707d21d0425683ed07ba12fc00f800d01a227922c9c0d30ec10c56069807b062a0c5c39183ad0ea904e61b6839702723a0a217c0d30e910fa6069874c85070c546f840d385061dac1418317062a01ec39783ad0f260cdc3c480d305060c5c18a807b0e5e0eb479487928507034c3a083ed07ba0a0c25f904507d210bc06983e90c5a01ec3998fd306da1e3a1f4c5df077619a4374428381a60f741f486170c3a3cdc23081d305060ebc3458592850713ec29580d31d7e1a1c37183bd07ba13ec74586710ae61d041f68315098a3dd4756871905061a3e70b8c1e8d170f7430b84fb0c3a3cdc74580d3075e0db42958b0d0e8a0cdc3b2467186123dd4295461d9cea185e34380d300f61cac1d7861d0c2e18b618a83171bd6374c1a88df88c2f034c03d86870c2e1caa30ec0d3075e01ec1ee83e908c2074c2c9861786da1ca22c9c315062e37ac6e98353188516066d483891b7111962a1852a885f12b47ed43719bb230dc1ab8dcc81a7164c06987810dc21dec03d872509f61d041f683dd0a5a14ac2208f37098a3a2c7568f750e2e3ccc184857305063482069c6bf0a12185a03dc61d01a601ec1b884470ef50dc6069861d00f60dc437d87410a9e1b845448775076a0f2427882f108ca3b0430985d30cb618b421780030dee11bc3bd44658dc22a24774877488a337d469a8dd106b230ea03dc0d30c3a0eec3a084ad07da0f7403d84bf003e003418b8451151203344f24451862e034c30e83bb0e8212b41f683dd00f612fc1f483151be237741a983511882119470240d38e8218741f683dd00f612fc18b80d315121d343aa84ad0b021d42069c0d300f618743a083710dc212b42b982c907da0f7425f831708a23a32069c01f001a03341b882ff00061b4437083ed07ba01ec25f801507ca0c5c06986d503063efa069c3710d560fb41ee807b097e1b840698741062e0a7c14e8b5681a718743a083710dc212b41f683dd00f612fc00f800d062e034c36982cf1d1919a6544873a8c3b0dc403d86e90f022a243b0873b00f60dc43748a890f321d043b887610e721e7c17885550cd10dc603d85df06e1185e30b86a28bbf177c1e083bd0f01177e3b083bf0e990dc630e875906e2177a30ec61700f61a8a30bc10f0d15177e03d87410ec21d343a8854f095a0f2c7e343a39b6236d46d6834f1b8101ee343807b0d3613cc17887410e9a0e861e4801f002a006c00687590d8e183c35d90510ea101ee34d83a10746006c006810f00f60edc18b87630d1e01ac3b2836d18850e8e34d83a1076e0cdc087801f0036003418a807b187a033403587450d250e8634d83a1075e1afa1d0c6bf0742000c74a8b8287431a6c07c84f30746177c3a083ed07ba0fa41f283a087471a6c30e83a30ce21d921d0c3a106da1e2480186c287430c5418b83a11bd6185c19b860d0eca3c8c35e4745862a0c5c6e58deb0716326237dc75d0e811b1e2aa83710c5a1a9e26787508cd311b4334469b85e21d9c3a087930aaa1d1434d80030df6) (q (ReplayFast.packedGroup 6 0x315a345c2e911291a2620a80828617104c18545739b4a36a464385731b4d1a1e0c083f1071a05320c5c18b05511a1640e8815095a207a341cd85049231ea340c24119ed19fe029807c8cfb016403e467b8cf619f43d480c10f4519f605e80bf0f8519ee3da87f501761f2a217c245045635c21d5c42f07550ade15b81b2821b13e408641038206008233cc06106990ca615f80b6846b0ca411a8c5886cf12b41df83668a17153c29c850b09bd19de2038fa68ce304440f6443d83be10f2334c4031d3d196e00b80d08c5b18b432d8ca3071e323a32dc383070a325a316cffb195118761248f5687530d2c1a484390751185e5e38bbb06ba2d12207c40f07a9131e24584c68c230f8c26245fd802e06c22fdc1bb2085130626083d31345177e12585c984c20a922e3c1df039a07d22e0c48d098116fe00290348b6f133c2aa86768b2b414c50d8889052a26b22b9c39b070e291a2b0c3e707b611822a0c005150914a60e68f7c8a030e0424c84f50a5513f63b98d1b180206e465944f3910220e4164883a827319942e986610c1a04e2264c0ab049e0342263c407006a0e2463444c188060e3c1ad85110ac21942252c4ef07720c02239d0430b7e267a15ec06b1ca5042e08585051e4e0dfc15e443d80c610f40d7423599ee08d466a445f82ea3baa22ec003034e38fc1a041f383e60cba1b4c4f90a510cce1da846d06d1000e0018332885f000c27e43f1800617f21f7c00320410fae0018ece87d3000c23943e580061702041c00301050f7e0018e28871b000c2644021800600821a0c00307e104ce17081331dc60d9a156c3b508da111c2a884ef06d2199428c42a1894a403c5b1425f8292153210ac3b508bd059617f82a082870d4c1a040cb87de032a09bc02d026d044600181d700263a5a07cc3cb1e4903c614e80f08197135c10a409585863fba00ec0fb1fc9002e1f4800b02ce05941c68e8b0d061cb40b38165071a3a2c39387310e6e1ad2005c38d00160f7c184827720b2004c17a801d0d3a1e4404483c901f21e1c36480db02aa012c77c401d87be0e340059059003a1a64279800b071a416434c83c9002611bc184827705ea1a5435084cf0aaa10847a6401d80160e3482c8095003a0fac2aa801308de0bd436286c1084213cc2678e22812b02540aa86ca812b002c1c690590026022417a8795079203e43c586cb01b63bdc4ee400b87d2059c0b2838d1d16002c36b867b0dca1aa400e86e68017059c0b2838d1d16004c0b1800b0d061a741ef83e9059a19fc81e86810d4205c42108c751a39002e1f483df012a002c166870d0d5e14d400ec04b07c9002e1c6816702ca3a2c04a830904ee054400e800b0e061cb439380cb0d6a1cc426780db19be02ec2aa84a71f690256184827702a2004c044816702ca0e3474582f502c640f415687110e621ad426881710096036412f8a830b8e15c40a1811101290ab681e81510026059c0b180f5085e1c743658171009613041568b78885f40f421786b100961c6c1f2c42107c910be22e82ad085d1306009816302ca05c40258b76885f004c0b18165085e05c45bb445d8026059c0b1845d02e21b242108d1e88bb004c04482f502ce22c40258a86885f058c0b284a487d70f2c1e48782871b0e341efc01303ae07e213fc02f04fd0e3600981d703ea0e3435283df07d605943ce845d03aa019c217804b0d9910be3bf801301120fbc00e800b013215a47338e590e3e40f461c84c701a22d521c6c3e9085e0e3481e850100260bd40b184c10d3a19e4350868108de1544210817109a23c7469e8af30b91130600982f502c6022402586c90d961ac42378551084205c42688e591a7a2bcc2db850b0a810e3621783ef07be13042b9804b0d5e059c00e800b071915ce0b381650cfe0b3c1738683086e19ea217c01302ce058c2b9842f0d3a1a842108b71170a2e6c0b8822b0d0240f433f45738026059c0b186c90d9610845b88b85173605c411586b1207a1aba217c00b07de059c00e83df02aa10bc260838d0e1a14d42a884211e961c2a217d03d085e140465d442f8026059c0b18165085e15cc1f285950e3605c45bc82ad16ed165600984211da21c721f2c16702ca0f922b9c01302c61cb4398871108423f3a242c4210909138604584e0874b056438942c193c6194a00cc2990842060a009c3a5002600640f7816707be0fac0b282c10882074c22e8e8b0ae616542ef85fb0cf61b9436c815908da332414c86e68bf701ac34e86850d0611b41638ec48bbf1a3403586de8b2b058c2c9c079167a2cea2b9c16702c6059470c8e111dd60a9c0c242c1803207bc82580671fd210bc2b982c10d3a1da439f872d0f3a022c4ea457387de0f7c0b181651fc207b42978147098a04b412881848583059c16085730a0209522b9c16304ee15cc2238ba68ae71a943b787430d9a022c81144cb829607b2160c167003a002c1f482c1098e0e360688cde85831c1438782c90e05035e27883b5066e3b0200cc3eb07be11848158019069602d2009c689074a004c7f4875701ae15543ad40d78db6035c3af874708da022c0b282c10dd62fa477742c1874a1d1c236815102ca07bc1d087350e420b1c683844103a9035e3a3846d011605942848ef5208e035a0f4c2971d55035e0ea86ea80271d5c3448167003a004c00c83eb02c6) (ReplayFast.packedGroup 6 0x86a194c329124d21264c2881513d2292c2da8a489073246c48c88e711ae16d43e547fb93ae25dc46f89d30fea26d44dd47a199e2316408a8bee8e2f02dc38b83808f3f10846ea479d9676065c5fc479b8a6a21b414d89ae8f3305f437b84fb021b05bc0ce817d02f61aa437b800f002204322fece8117860d845a142b388760acc2fe85e0858b0b147fe88f88f2b1e5458146cb81563daa345c68b0d9620ea345c2dd0d151e5e17c8f2704311e56565822b15f51e4e7cf8da30a2a3672365c2df10891b2636a86ca886b10d472b469986be2efa34ac69918fa1a5464241ab83561b247b1471d8e3a2cfa378c14b0de11e4602e814c8f031e043c8835d06be36723c8cc2306b6307a3c7cfbd10d60a4c450478d9ab630946d683611b511e0e7c8884c8e3f1e343c1835b0e3d1e366c78d9d069e365226ec64b09b91e2e1688a0e8ed70ba416988f48daf00ac01a8b668d831b043b586d68f13355c58190288f0f36345d0819519c51e1603b807507d51e0e6c583551b0d1e066c78d8b06c2306a3bfc90914260b1c500477d997a223414e8a2c8ef712741bd47278ef60a5c393477b8f5e0a643de477584aa2b3412c46bf818e0f92279c4f30d7e225416388868e9719bc3a545878fae2554464895712a624b44a181510b0d1dce143887a8ee32cfc610819517d91dbe6738b611b1907fe05081fe850b0a144f6476d83be072c81e81f08397077c0e5426f8d2609ba3b5c1bf038a3302360c6c119d11da6057821e8973012c0aa8326896b12e41e884b48ecf10242b084c48ecb3d44114431b80ae078c18d46838d0633823b1c0af04391d8615f8e568d4f23cc35384210e971d2c4fe82d51479040e58d810305711c86141872113611d7e5258a13102a226452285571e9512fe25f84bb15c51d7622981d48e8737647a48d0e8d63281c50e82c7121d15d635887430aea28ba353c8f3084219ba25fc40907d212fc22c86a68d6325d43a1461b8c3633fa2d3d0550842169c32986b0837b2fa40de40c1818202fc41e475b998a081467c423599be08d230dcde11b9a353430d8c928e9719bc48146a78a4a1a9a36cc14502511a8e2aa8f4a887f152421f46a180663a72057c0af1f411a7671280d08c5b1a8431683930d451a3e70b868f0e960d3c60e469b8d361a741ac835f1919086621a8346816702cc05786d904311d6621a834c8eaf38b471c8f208eab1564270443988ee125a21ac43508711d4e11290408ea30a6c7e5474f85d20b744db474d87ae2b923a5ce17183514ee29d8ee68d4f0bec3534749a0763c3a3a3cf9d14711d16787903b13411d0e478891d059223f2230c409085a11823a0ce7f0ded1cfe525842114911cee1eb90368e73297c50d82e112191cd64858a5d05c22862202c3e708091cce210881c8e6330fc2108a028e571cac121822b18ed1cae6b1823119111ba6374872b19fa0d5c5f8472b869e0d4c5fb46e997e633e41ae8d0482730ec409c436f86be0dba16cc14f0e550b5e16b82d881db0a5407645fb880217ea251c4a30dd11bde0b786f68e5f104c2a6472d8aa22bd2243c553090d047e173811e86df10941b7472b81b63922394c5551d2111162aa84448857153c4524311862210aa2c3c2cd0b0d1c9e14e88108e4b090c1228c848e4709141178cd884e309c47e4838c8d470e1c3518dd68e4328bc17388fc87d73f241f5471f86a2364a38ecba106be2ea230bc3570c2d0b2e16589a4812b025463c471b80be06ca350c9e50d423a4c316470b92761c2c49542d985b2231c4a7406180c20d2238cce0b02fd1c5e24c82568e071c0c42445078202141a38ac153060d1c4616a89408e1f0a2c14c85348e1b0b1c4a2470b85c22312382c0c701920082381c85505c220ca283c14904be03fc28342d985b60b64469470196d22d845d646e78dce1bfe37e8cf303222ed237ec193032e2da237dc6fb129a0a5c42946fb85320a744244135826a05b237cc16f02fa1bde0ce8e888deb33c45d981951b7d1bce0e181b7181d1bc60a2806507191bbe16b88db05be2392375c3f118250b1616282dd11dd1ba615a80b3043d1b9e5cf8ce1032a3602372cd45185606e467844c7984a30c461484c717dd1b8e0c48bf48dc3005c79a4471811a11c236fcba51b36065467246dd85363e9236dcfbd0db60a2c14988928db714d414e829910d11b6617c814c837733340e28ccd0376351a365cb730d962e5236bcd3f19c206ec6c146d58daa2d8c0df8b688dab06ec0e28b8c8da7088413d46d1871a0a9a367cc7f16d906f66038bfb037a070c66746cd87ae0f8c25f46cb836e2eda360cd43036e360a35ec6bd0d8223b416989048d9310ec2a646c7967e2d9c0e38ba88d8b309c1ac8e128d872df45d381c5039201e459d46c1858a0b7c47b46bf89e6211235ec2dd05d20b444ff46bb808a0fc235ac497093e095a16bc2d705c60b9448246b380be06c2358c55509c91abe46a88350182215a203c403080e352468c443f8a8610fc34946ad8a0a3e5a283c42d0a0d038e00780e28d573ec476588b28d53382c0bd46a78d261532352cb011c0d1a8e1c8862c8d4318b41ca89e48d3b3f6464d469b97be2f8c1a88be08d331a641c883931b211a666c583951b3d1a561c78c808d27136426b8340887310e42a640e3802e038a076c0bf01d91a366718ce50722))) (q (ReplayFast.packedGroup 6 0x1bae06486ea811f3cd4071808e8dc304bc433871a8d7f1a9c25fc739040112560158033169910e603a807700410f8e29284bb0e810f7e0b7819d0d7d0eae21c84c4873338847a083e307550ad60a3812880bb017479a426584c6099415a825f02990b062aa84210582137a165cbd9030e34f20d6c19503122e220b2c189169d025616581ad02ca0252165c165059606b2057c0af0bc10b3e1678b7c820b044c63040d581aa3b52008c01108120414262827b092a0f8c22c840900160aa417b81ef07bd04160e9801104a208840da84bf054e04c457182ff03de1e642848525097604141cc8b7c820b0dec61c86e102090e6609883990b2620e41768c5d0b9e16847a78e2f1782061c69747418dee000a25fc00b053e12fc0fc473599b632bc0c78b648cb71ea43f88fa50fed001e003865a8c2f3b5479a856b0bdd177e1f781f88b5f1fd44d8897713a6056447744f38016116c041852a894333b46ae82331b5d02a6005845b01510ad60a682b50ec50a0e1c68274850301e429540a98a561514344407989f23b32008c28103de074c03c8131025e02a407e88670ad60a0c00880d1000a1284202904d0b5e235c0b486a30b02275c27984ef13a116be098856b080a3a140c644a18e8205fa008c131025e05247088e1900160a7c06480110d750ca6250898485070a040f782ff03a601e4098812f015203f42b5810f001606d4284845b0a561404826854309d2151404184150bbe0ca414181690d4613cc2c0c50d0dd2231460b88db0c2d13ce440853485070a0c286890f0e720654250c8b512410ca617f8221053e0a0c42486e906e227042d085cf05da1bd419484c685070a0c1b885a10b9e0bb426388fd0b010dc63748b291c5e05b41fd83708503074c03c8131025e384470c800b05010d360ca890e850708043a5890e85030aa415380c907e201140ba81f8831b2e0c4878739032a2322086c60109e6243a03cc28100f2073c0e9818d03de043433c834d05050e665ac8b8285070a0c0b480cf054a09941308b7d0ff61a8c3cb82cf91261ba2141c2a504c22df414188df11e20b3c48e434d85ee1a7c295854509ea3dac0498762821b0bdc14f824b021a004441c8303967232dc5ac8b7c831b0aa4181828100f2092c0c682a686070a0422d852b0016020c2a28543054e098420a428180f2074c14081ef0606033c11a88df0fea2ce4025816886070a7c12b88390b7e05ec5be8283970604642c9410d8016116c34f852b0a8615140868082850301e40e9844104ee240c14080cf046a26c44e988df05062ce43d08153032a16bc29f83030a690a060e782811c560ae415f82570bde0884481807903a606d413b834d0732128439f86e91fda06543aa44a18ebe0dc44e086e88733040c1cc81950dd21cfa1ccc8e70e850a0648180790aea095c2f7822100f2074c0da828086af1274710432986ae3692140cf3505021cfc37489c1032a2eb2140cdb31b5630b41a9875e840b3f441cc410397962e645d98b91040a2f1a03cc1cf020601e439a829f065101e608181ef05ee074c0da828100f2033c31684051872024c058407985fe0bdc110829f04ae00442f784a100f11ce66fe873890af359c6a58dd3040a372a03ccf351706243c464885700f2236e0ca835d06e10a0608181ef0016116c34f852b0a86151427a808309f20434067837b0c59043614f810d0829040e0e7810305021cd633c88da8503092c1948209041630e431641038552244408182810e691d2e3a58739032a24866858d028e972d8445a47399baa0e146f0473591aa095c22082771e82243c3a587390e6a155421084810c76193c80f84e30a2a294a46ac3bb077a0ebc4904281839e0afc081891104ee250448782810e971804279c19511a90a063a588f309e61a9c0258555110a34ec18382808207040c153420197aa26140ca8944820725d412b85bf0442244400581cf036a096c7a08581128a1a9c1558103004626141fd816d12f216742de82011ace0e246b649859a26312c67e49799aea2bdc6fd4975839e0afc48889410b021a9c4a2ce031bb20e246fb45818b02370a4a0c4a104ad24ae6788b611b51244629584f9120602dc316824b019d243e5e78bbd070a2f12481c52b08b6002c04181cf054e39ec0fc48fd86ae0d746d248f783da07e2321c6430e2523d621086428b3f05dc0fc44a1880a388215cc2bf016e0aec15c84a10b3d23be2378cc891db108424048e79bb2311c1a98dec91a7108472d40d38096034a283c101074d104e50588d2831b3eb40c6857516f900460be86a902f6104420988d307c6141c002801120150ca612583290c59215e5c18857118e0e3c65a48db819e18b233cc679016d235e09888671ea119e615f8e268a1b19e428648d5916a33b2469c17d0d52128c37b48c9916a342c463442f845610bc12283831ad1231e5ba8d17031e32fa462c22b048a35dc0ca8b9c916b0e3c1c18d0c845f2dd41178b64916301ac04c459988da1662321c64309011d5647e89190f961d5448848a598c2091c68b4893848609145f28c6706a63272443c86b0fe626f44df81550842155471946a394961cfc52488150d462912440c977139e274c53582f508de16da42bcb611a5a34c46918c03026e145408c87238b42173c17646798e46344c1158d74843710c433c40b38166) (q (ReplayFast.packedGroup 6 0x99613280b28b6f35ec6be8d7f1e7235e22d7c4b9144513ce78b84f28b03160441945a782ae133c14d8aea8b031f04467858111a1164e2a884471e41160625c88ca827b133c277836d1e46182c30686150c5604f474145778116055414d90030a7333242ee85710bfe3e4c04d41a1884a0682295c1b5200d09a63aa875e82fb09a40be411d82a201ac08e443b81b2053c2aa8fae835f10ec0d7451d876a3fb448b450da0923e6227ecf1914be112452d44f38ec609d2239c711129d0e6e1cd8472856f14e426f425f832606445e0405f80be097c21d82b689b7052413d83ab0a5a0f6427d871a899731ac699838b1a5d131e7dd89731275101e2038e6e8947362c1898c80894307245b443d787ae184222dc1b7038a353a117c22f045609145ce42d785ae116c3854451894211441228d0889431b147bf436186c230dc626835b188d0d861b08ddf06ba38021b0c36106be37621fec4a11a2a0ff468b44a187f60fdc1fa8d18893707245fc41cb837a072c36144878ed61e2c49242a1974e0a840df8b7c88fb157c2bb446586a21b3a22ec35b06a2326222dc74f0ddd10be39d84db08c1101601b867e874f0ea41d343e3811e118a1edc08f15ce07ec0018409011e1cec2b08461098a0a7c26d43a193a612e44e243999ece20ea1c0c3871b110dee2a7851886e305f42088e7f0e5d0d365a98c89032a3162047c011011d058e2aa85511249023e001808f15c6058c0c2408f811e0dc420484c506121b6c0fc847d06990dc618486db0a6a023c20481d3036a1d4c262849901aa13ca1a6c49b0f2a125a193c76501510ad678980a883d7002c15a416382c60f8a020c04103d50c162a9830485f7074c03f42cf82c61a1a162c3cb0b6d07ce18781f285670e8422e426382ae121a10fc39907b63882105c20b0d2609cc1f484ca843b0a7428e420180aa046408b8bdc831b2dbc5ba838f16d503ee1f8812e816f04b4032c0fb1f81015663d8d7f022a306200ece0d1b2100361628c0c8007007402a80b70006118c39d80650b7e40f40c085611a563a142f7807f0c2e0884284869f1eaa0804006818d050108062c98b7d1706063408c88cc80cb002c001846300aa02dc17f82f7003a08842848561021e0c2481e8d2b049607d47428f1107de3b54375800f0a823d540328281010b0ca4100834d0e71019600683710b42173c17680850de90036374800d00ca021647e84c680cb070c60481b7069e302a02ac003016e07d40eb801d207a118c17b8d2b1daa019413b82210e761584005837b002a1a7c295862d010605a4140825703fa02bc25182b3186a0214785821d00aa1ba40aa821f09fa3044371421f92c625944e0861b12ba0654193421d95f201fc75f821e80cb096400ec065003a033a05bc00303f50196001856108c634ac00e806500fe0dec31688df0fea1adc4374065800602a411a8463054a098c17d8d2b00ca007405482a9046a0a941308d2b016e01fc31682cf0501086e034892c839f01b43e1406584361e44826401d80060074032810d806e2be406840658006007457c856108c607ec1848277054a34ac1c0810d046a14d477f84650c5a09d40b78064821b1a7c10e401d800604c4231856103f60c2482c8277054a219c70c846511ae04bc0038e8504ea086c7aa816f003a14d40e784051376043410044058dd20034032810d97a20432032c1690fea274c03289ce839f24cc3e98847126e0196267804b0b4d0076286858105020ca4217879709423ce41c78dbc801b1bcc37240038022074c0328003011e095412c801d0612002c0e785df03f20bf4202845b001a00542f0440584b203243a684050eea3c5478b85451f3619c2032c1d30006023c032825887cb384470c86bb025d0196064801d0612002c0e785df03f2185c37880651dda0082047c011011d08ee0b7819d07c9023e0e9808f0476000c0da856b0a6a04bc10d84f38d1e26fc210876e84d713cc36f408f8006023c20285af04523d4407f8f8f039e3c542a1854515d209ac0a589de84770c2436d40a98152025411d868118b108ee11d823918c902a6341872519d6091c62b408f8022000c574887506121b6c2d78d2b08ca3b540548f130a6a196c04781d30d1d023e29a808f10d516be39e800289e71e1c1ae877088fb079c0c24095847a08dc11f8c8a800713cc001847d0db6033c00881b5039e02546708d7918f618746c24095812a1c8415c8b5688fb000c00884050e9a096412a8e2108fa081c37386bf0ae911f612c85bf0302061222cc55508f9000e279800285031a8c0b4408f8096221a001c08f0502004422d845900161a4c0e78fe3000607e41f48177099609ca140c0cf0022073c0e986db050208d433c8b570b5e035434745af9492292c44c8a13121229142aa80db1eb50a0636d80cf0022116c22c800b011e1a4c2208281015216ba047c08f0022096412a80ab1d3214aa140c28116ad023e2798279019e00440e981f9002a14ac04784f909f63b34347862d13761dfc3c444f380220c22054c4f302ee02a23cbcd5f1b6e08cc677475f942e23e23aac75f0eaa241202ac8050f9620843da80551001019607e80648ebf0edc1e08a368eab0ed447f474b876629621cccf4102020e620f5c1eb02f5113e26880d9089d196e32d87f48e87133c7b942b587de0ad23a0c1551591) (ReplayFast.packedGroup 6 0x3cf435a44b79e7a1aa2250cf3d1c150b3e79e82ce80a73cf4029449d9e7a15320a6cf3d0299088e1c8822288ef30e479e84770939016e79e805b03650e8629a83a10fe911ce35e8472893f0564236808b0a720e9224bc2bf1cbe15ac239c5810e1a11ca246c2e301760d32245c153111109c625d84bd0681084608780cf0182311413d82a28183043c1088899018221aa108c0bb017a26ea004c009042209c211cc35b1e91088e1c782a28393088c0e48cf7038e371a0e4c1c303923462111cbfd1e02313a091c237044608e462a409782a2048c2c5858d04fa119c04b80e8890b0adc28d4475852a3e52230ca13145e111c515445d876e148a1ccc76103a908061008d3b073106fe2ac8714836f06fc0e281b718e506fe63181bf18a5116e0ef8798886320dc02587c2885f1d2423a40c586b60312216c3591c85103e0a98ada87ef1ccc40d43f187ee14541c783f0880b0c3c20743f1896e191c33543e584ce1aa21d7c6370757399c2e1887e87372cec2508b72871331340e18d14863311bc0ee42fd8aaa121215bc531056d020e1a08083085a14b217dc6350ce90be64ce8532858b0b141a883551bb10b166e6835b1bd9082e79e840482cf059c10540fb801603ea148c2910a410b0e34587028403053c0a881530f5d01561008055183e044c64040118022118a151cc6505462d7a139c1d304e50a8e0ca8caa84e7118c01182fa84db0944067802304f5099624c80b0803b099400e8d9e84cb09946cb83891b15099670683851b1107462128517134506e63c98d851afe14446c141ab8142031608b8391006603142bd832483073d8c359812882fb127c132402d805a06e44d5417987760c620a4c5430dee05f20a3c3371d523994394400d8292051c163800d1111051e441800d801a023c0a38149187e129c0a781791fea280a0bccc1502921dfc05e84a7187e053c5018555159228520a3c1470a5e1ac20a4c7c911f2280c61f814902b220f414d87310305052629f85590e620a642728aef0749051e0a38fdf11f1051e17089f482830e54334412b8b56013207ec48b091a35ba057c7851c3209ca053c1cd11ed01e60e883a2804703f40538509021e002c0a482fd00f2130c0a0812b016a04b4297852d1d4a3f841d1814701fe13dc0d58221097a020c20a817902ee0fc4057802300ee1acc6b28f8904a60744153816d05fe1c8a0d5c0fd0a5a13dc053812d01fe0e8c7f08ea51dfe0bdc7b68f89048606ac0f786b303a20eba0d5cff7035507de3f8880b0f5d06ae15182790e3d01e607e80790a59050607e8d65058a39f405384c302560524284878f02820aa40c281fb03ce077c0da812d0b6e3db413681f7058505061628e7d014e130c095814901fa07bc14081311d4a3f840d5814101fa3f8473e80a7025a3db475281310356359428483af109602fc16142c582920bf400580fd014e14bc25e8efd026204b42968ea51fc2020c0a3841502ee05e405783f100ee06ac12982a7050205040cec7d7109625644aa873712b5050662e86c9032a05020a4c0fd029214bc25d80a7016e3a947f08f5d025606746b2812d00be0884284810f03f20bfc184828103ea093462e81b5058600c45b0816d0e4615ca0cec0fd1d4a3f84053812d00be142417b83a30442043c6b28f8903a200c40b685a10b9e3ffc176414981fa029c284810f1cfa05240b7819d03ea06d472f8fe102561dec096852f0a5a136c7b683ab09d20fcc57482a905fe0b0c16283a31f12090c17680310b9a05b2162c28105f2220c44f88a111362164178846f05890be605f85350fe626e425c89be85870bdc1618c5d0e7e3182161c2f705860d3217bcca708ba32441aa8c8c85870b0c5b0822b0e5606545a842c3992232546468c8f073631c2136ca1314020b0c4dd41f78d1a0c4c018824310ae361c2d18d8e829303f47528ae901fa029c0fc82f70a5a3bfc09684f5028e05220e8cf8908b6332c0db81c5069e35420a4c4f3054905060dd8601036e355207ec0a70262023c00a8561025a03fc0e88149028e0f6c001842f06121d9c230825304da07da053c0a701fa10c470a89f881fb029c82c85470a5a3a9421a84f71c2a04ba079c61f0649029e07980fd03a603cc07e8075024e00dc17c80a71fc2151c297852d1d4a0f5c24b84fb1ea209c40c2823b0282079471240fd85f203cc0538867025e03f41f2852f186607540d981df03090f9604780f285f303cc04780f305f204bc07e800b019203ec43380a70a5e14b425e84f7010607540d9817903090be6079800b07be074c7f0852f0a5a3a9425e868884eb002c1f240a7814e0944008852e814f0be409780370022151c2978ea507ae034470f80a71c4a0a9413a81e50e310be60a2814901fa049c07f80111fc214bc75286cb1866075415281b303be09d2079c0f3028a1524086812e81e715242938767200e152400382f90a4e30cc0d88edd021a02d408682f904ee02e409781bd01e6212c4a189570fae25444aa82f1079205540458ede8a4f149c80342f985f2101443345498b7e401a00ac5490a9600542308fe08b7f0944293c3db0a5d04ae731806102550ebe4988937125e39f449689330a6a11b449484cf0aaa0ebc49a84c30202149c10b8af902550ebe1d790048aef11b42bb4527820213e476e8527154204aa01cc0c90071))))) (q (q (q (ReplayFast.packedGroup 6 0xdde2408e391161073e1aa81cf0b010dd613d8fbb05450dce26684eb0952153c0528f7a8627128c1898380825339a47ae8e6302510dc601a8494804f00cc018802686d3222445184a511390d063c08e630e3d0b5e2ab855314f5083e1628e00807f088401f80a883a7090c12282a283a312dc08083708353022404e8e8f127101560d48bdd19020154098835506ba31f20d4cc7d190206a46419007036a0d6c0e68c5718f631bc01a81d08353074c80340b181623d4a015c02f005600d459d410788e60b5c083820f068206a44714295852a289a1abc0db1f55046e2bf85830b12119c08d4355907a2434483890b09721f221a9c55106a6193c24284df0cc614fc7c143538aa218ec3308f1e869f023c0ea434b811e0cb219fc8f50e250cb60fd832b87b60c22192c44111d9087e1ab8fd5043d0c8e1ef82f8863f155c298426388ca32d2127cb4b167607145a041438a22145c6d74029805240220a0c56500e504f671e85fa8027075c00983e88003000409e413f80023bca09bc0011c4504560008f0681e7000479640d58002165a058c0010ac502ae000866c814b0004314407b9a220e44631405d9f120bdc12183a2807f05f411a400180022c8c01f819515a500fe5488001800200fc5498001007e2b5c0ca8b2c807f16ac01f822100ba01ec07985f30b4a2b745878e2f038a09cc59a403f814a00fc24c84c480bb029401f8499098a00fc055805d150209440c98a8a81570654055807b00ce2b641ad834f15be02c456a405d94fe01741c88a94815703541fc80ab06550356079855d0bc63ddc56e40a587e6029407980ab8aba178c7bb863f1501029601f8409015603540528b2a81ab0d3c59840ab86a20d6c59380a587b2394403d4001800202ac0528aba815702ac81686050abe000406a40ab8002029455d83871631029600080ab014a18142af80d5865a2a3a055c0b915fa02ac03d803f157600dc068824f15f9000600083830716045406a80a4822b2a545978115032a2ad208ac07b007e00dc2648afe800300042f1855d01e500061e483cb01aa0dd41b9800107a20c8a06ac6050abe03ca03dc26300f616ac01783c9026e0d7409f811501aa2af209fc07b0b560d7406a8143158601ec2d5835d005e0f2408ac115027d04de54a8ad902822cbc06a8ac100f604dc58442638b56098c1c88b21165e0cac2f985a501aa01ec56c81371571098e06a85ab00f62b041ae8abd1586050e2d583f900f600bc2c58320827f0f1431085e7063d035606a83cd079629042d5807b06a60d7459340d581aa050c2b5813e82870f341e48f0f037a07544af413f81aa050c01f82510612397c01f84a70a7a0f3409f83cb14c2244c51088a704c629a20a1c0cf007e008c11280070695035601f8ee101a904de0e182431e9d03ce195813680f72a9c03d8ab301e60d6c55740a5892602941bc40f394fa2ac40cf85e30aba0cb4554407b80f62a7401f80f3155e0e0c7708aac81e703cc03d8a9d1dc200fa079c03f081201ec54e83c9155a050c07985e30c060ddc5868aa28287050c55580d581aa00fc20488d882870d3c55740f38cee2a7a058c03f081240e472a407b95622abc5548aa7072201762c58f78807f01ec02e8549072a02c40798aa7163e2c641c9838515762c5c568803f0b3a40ca01fc55d0bda00fc58a8355067d00fe05680370cfa0c5411d8b13007e2bb2079c0b1072a01742a4838f16622b6407981418b3a15741968b2081e7393c58440b1872a01742a483690056050c0a0854d016203cc1e18b2b069e0c921e1c03700ba15241e4867d062a06d40878b110a2a09141e3857b1c5d02c61b483950056050c0a0854d006e01742a48b3101622c9c33e81b5161209144e043258a92100c19285e70c4201741e480f307861454588414186d20e5401585490a96050402e8549164203cc592454d80ba152456c80f315bd152e02e8549158203cc56243698a92017458f8b190a220f341e48a6306d2299a1caca8f0a920e541c78a94872b2a54540805d0a9200d454c80f3880603ca0a0c32d1c8e05020a1c549080601ec02e8ab3155e03ce1ad80f3205d02c62a585f50cb100fe1e683cb007d01ee02e80b1163e01ec59a40b181622c74017854d1646178c2ae8137865a2a5a058c5a300f71524017805d00f62c942c6838f166101ee017835f0a9a178c2f3855d0c420cac8188b2080bb152413985ab00ba01ec0178607165a2b5c0ca8a9280f72ab4303802b14f90176139805d07b62a94558819714f90176047807b0ac20174058407b8a9216ac2018143005e2c1c1ca807b0bd6169409b8ad4872b023c2a485ab0ac20e547108abe8b572c742d1ca8f032a2b422c6c07b0b17391c195457b8b4a188a282c5051d7115262a48ae08ae700bc2a6c3ff1c950cb61e683cb0659152e1a8833e8a932cdc0ca8a9a8a8f17a47bb4285850a0a743b94285850a228229cc5451faa3ae2298c159202513e64c9885d13161f9c25c89948433127427c82188a4f154433345239ca20bda290c9d31eb229d220ac5571dae103a041cea5082a020a27dc023019d04165fc810519e5047e2a8811e87cb3cf41f240839e7a020a279cf3d0ed1099679e826489cb3cf434e417d9e7a05f21b8cf3d06e10d5e79e8356886b3cf421a44db9e7a1d62058cf3d0161086679e82188987) (ReplayFast.packedGroup 6 0x4ce0d38132835f015c0e6831b035e12720dbc28f115905ce14a879a801b0d3434d800c81d703ac3b8416b83461ab20b0cee106fe095209ac02902d9045608a8135054609145a641358486091c5ba4115869a0f741248b6881e7100409a40dd836e0d32058c31300a9009e0138c5a81470a7c1c3408786661904790407d8162021c4e9807d14ea0a4c05182bd06d102c604389d314ea0a4c0b5807d123229c407b882302a222cc355804b016207bc27c82f50112045406d8a6c816305cc043c0b114da037453a828709a20bcc0ed8a770a9e0884411807d123205443bb88b300963b247a580871d7a103420f8a090afa170c30486131df60e5c0fe8161207613b453880a5084e3ad2058c9f111660a5c163408781ea0bc414e804b0a9e054426780db1d7a3d2c2198e31016215f420d841f0952021c04585cb01e607cc21482b083b722cc14b8a2b03b627c406c8a75053a208c025807d123205441408ed91161076e14f81da82e7007c03e891913a60b8c06786ab0699028e03e852104f6033c35582a280fb22cc051882302aa012c03e896303de13e4044809d0ada09f418482771d7a29b20b5c3291455028e14b8a2a80fb008c05189d310460a040368a770a1a0b9480d85b30ae2208c03e88b2814706d4011846310460a040368a770a1a028c61782d310ce2822051c50d1046028c5b9804b1165028e0b581b515f2143411081f50502043c41187770ef20c2481e88b3002227c40258f5d16ba1b2453887171e1e077c5e68bc9170e028c19e81730ab50da606786ab00a90ca6459829786522464411829702b2008c53b8553060e17742b8836886530a04411806b06510da64118a65009605647164329852e0ca423385db081e29d2194c07d1045076e19481db207a07ea194cfff058f40f451541db83b607bc51541db83b6282445982971046008c48c88b3058e0fb2193c1d503e90c9600886a485bb098420942d98a120dd2140c281102a284c034804b02ae292419d85dd0ae238b451f4291849a09ea109cb7d038a2e9a102cefd0022219a08dc157040a2b6a007ceaf0bb618f42eb85b10bba15c416e844b1d4222c40ca8480800b0014007817507d502ee02582e3052202ec08d41b387ce084c0d942cb84420c9a14cc1950651069e7f681a681d71e740c981911691007e4b7885112c625a436e894b099e007c05e814f01b60a6416c80eb06da16144b686551f8a25c418482bd87b6397a14cc29d10a1007e4b7896910a20a6481f8581021a1604011897112da007c2568962803f160415e903d127a008c4b8854f12d23c6c32a860f003e258a15ec02312e2153c4b48851099e24dc23a86550c1e0d5c4b1429992961b744b1428387820af210dc289089d073e0e783690435090616588c6843f3c64192420b82a201ac12041278d5e13e2092c29908420064183853f1dad043618480e3820215ac008812c81a33aec0928eb4812717f41c2407d80960262008c03700221394068807d055207bc049407d821a004600880370016094410f8283207a049c03e80e30415049e011812700ea0f7c1d38625010a29344138a7714ce29e40a38a72850707ec0088251006e14a4005821f08163d7c093807507be0ea4153843f050500460118010870b2d1c34c8bd285af1b340c040d3852e034a132c385200105160a283e482bb0574202402b8a0600aa01ac55905ad00a601a80288013005c00440a7814e07ea000c3b10001052e0a5826487170e2c6528c93070632821c5d00d0722354a1c3c4f304ad086e10d87f286d3073c1bc806f0fa50c9627e895a85fb111c1dd82b38a76341a0edcc5f1d5a136426b82b2834f235428e891c82670d540d3874b149901a6034827706123054034c2fd06aa01a4108813311420bf41aa80691146227c44b87b108da022c77a884b207a07bc43d85b510b104ce17e835500d2226445188a1095a0efc44f88891d760b8409985d506020da42248e6709e2212c44182bf1ee2066c42c81db112d0bf644f839505fa222419281590f610c9617e8889113e006445042fd80d2228c44c82fd095a228217ec89700d20bf442c81ef10961ec444f88a30aa2112479086410bfe3aa419a86390c8a226435c9025113a141c2b5821f1eb90bf63d8889f08de01a445185511142108417e85b50c7621ec327903d0f1e407c44d420781fe081c33941bf87160d52034c1bf094e227c450842100d23054444802306aa122c20a853f003106fe29780691112227c60a802306aa06fc2ed863d064a2282060c355019e0302034c89f00d210844504069914201a41c981ef10b20c2413b83870c76193c43588990962138a1c3c89f02431554469406980460d2c184829f10f60d5472f889d113203dc1d9839b06aa409c44f87b1069613442aa830904ee129c26f86550c96163c1d5885903de212c03f8069070e04821cdc34b0a5d0e562368896872721ac425802306aa0b8c087838b819e0e2a009c0131b3103060608054849f256c4aa8953128e1b7442541c3849e0e6c0e381c3176d09062238526847f090411f8c62857705640aa8890834f0efc1dc8a468057069c15d402580562ca45b5802517e10e2e060834c86e70dcc1ea43898aae15544a5423d898e3e32113c34d1aae08f41138cd4870f0e241c2c1c509350e060988b3906a90de6035806d0b01)) (q (ReplayFast.packedGroup 6 0x8fc09b81bf06aa08ec034423f868e02d42c3421994a2293c10c88168477123416889a6847314d41668a04814f023c72f408d820204bc7ae83df0a72023405342338f9a11243e84231908a1124420422f8f7e11243dd422d808a02440fc421d850201f45338461093e209a0e3ccd719f61d6c676415d82ba22520c6c63f031a0c720e2c1c5174d025604a823f1a31071628981ad918e06b412040a38986028a0c4c263058a06540c48b8106a22dfa0dbced3014905ee2bc817a829700c40ca8032827b0f7c0c2403b80761e6c0db888a815b07ec7b881f880cb0cac029c1b503f500be1248054805b2e84016834b175100b60178b67005a0612017cba506b62d9c36b80310a2e00bc09e8b8b0b8e0612017c05316ce00c40e28037174a0d6c1c1802f17460614056823b1c362d82029cb6700a60714018405396ce2e8402a8ba50722071c11c402f974200bc0c28ba507220e0c02a8ba3006e020424c814b1352014c03241c7848600c2017cba117560e3c5d2402d88821c7459f821d02de2e8401783ff0642178c2f58e1d0ace00b45c581df15d100b60e3804d005a09fc044831902a22dea10ec4410e3a2cfc3638ba116ce00c410e83cf1c8214245d586d316c108765d085470c65019603284a1013d08662aa8421053a08742c185850c7a195443e42038972279a0eec4210aaa3e1a0ecc22f006107060ca8d2e837712fc1b08280827301a460a88071422022c02581551d862852000c54f099e0d5c0008139204a182423c84dc834321a44d789b30fe212e429a419f811611720cdc08b0b31065e3d287df017a065c14f87d5003e10840af41978f4a1f7c0a787d3003e15547e187da81a30edc068414582a2051201cc0770071046e14d811a8233046466e41738a4a3a8a0b3c1cd0dc1057e144843a813b059c04e40018a9e00020aec4471121056e62e80b103260e2a0a4c06900961f5a095c9c119ed004e73b88ec80170f6c011857900fe0734009812b06161274005812d853e07bc0bd400b89ee002a095c3db020f12ec041c4bd0051004e0118579097612f400980299fc2020a013c3710052009a005c24d001607e207cc195030e132a073c8270e6e29ba005c00b025902ce00582708157002c08340a5801610e2041c00b0105027e0058704813b002c137409980161b42046c00b07dd01c6005838c8043002c010403b8f360a340b94031975a2da40468b410dce2df41ed8bb700e21b9c1ed8bb700762df40468b41006600c45c681df05ba2e5c1198231177209b41a6408d976602641a68bad04e602345db409985f20044373408d86b6027a018c3f5084a057c20c803101322eb2018c479151a00c4248847b091e02ac2dd81c116d206240468bac80631224033844103362e5c3738b7d00620c9c130822103ca02ca04cc30d1cc215ca046c35f07ea11e42b982950cbe04aa01dc6e700762df202fc3db00820c9a01dc3db176e00ec5d6870106b62eca01dc3db038606bc36a40318066108429a86e700661bf45be8b6907f606241ed8bb708f211ec20c84210076052436481d707b62edc0a4805f16822e342128a8d013a0a9c12d8261172e02640188491091e0292018c311176202341a680310142080c0b640998ad2175404c8f45102102760ad81ef053e1f7c376893f10a6026406c856d0ad209f42e2809d01ce166c0188cd080770f6c5db8b6902922e3421286c902b607e45d782dd172e14d414f817b0df200ec27480f90b3a38bc5d640f9861e15741ea8331065e123c07c847112f90526020853480bf019c2208b8d064e075c324404183be05240fc829f0082104402f415381260e0209bc219016904b615482a71cf609c2076c0ed09f102be08080af1e0604b2057c12f025a3b4c11d80ae823f065c3c040d182a61a5c06882e106b23b9207bc3bf1f6d00761bf801c813b036426980a509220972039c44306e501c6038835f00ce070c0b7895903aa066c0ef8987103602240ec85b90ae202740aa806880e30d7c01983f5033e0dbc2f28631032a330c0ef845319de10b4027c1b503e900ce01980670dfe36041ed8dc504ca33cc6d5835f0ae62d842f185eb0bca2df42f685670c6204dc0278db3045a1bfc6c083db1b8a00cc6d5835f176a012c034404f86be00bc1ff804f068a01cc038842d15e213bc0a880f7023d04de37f8d8107b637140198dab06be0a02019cc2d0dfe36046d583db1b8a00cc1ad8dbe806736fc37f8d81006602341a68dab013f0e44140408d80220c52019cdab013e00ca028c01108ad00ce02880330699014637f8d8100220be2019cdbf1a8e1bfc6c083db1b8a0b146d98b0b00660e4432885e30bca17b43188343133e0e7c1ce81bb1c3a01441ff84230be22bc40d0862708da143c04685ad026e190431b85ff1cce172c1b581dd055e123c0ae422d8fae07540ef82dd0e8906be0ef8149035d027e0e68541013e2df209ec13d0ca1089e34a821701610536128832481e7393407985a107a60bea0a2c06b1395017e0a2805f0299048e113812300aa090c1168cd2823309cc5f583e3052e008c1aa8cd90232335214bc29704e62faa14bccd706ba3362079c1c50a2603ca14ac02f19590a3e1408069017a0d52143cfd7147909162238068839706d40e541fd8ab20e244a641db815a11da0cbc361032e024a0d3c0110611) (q (ReplayFast.packedGroup 6 0x1ee400287a301a21eba00dc0150f7e08bc3dd8551000a1e8c17480190f720ee478286630c7a23b43de4019802a00143d18069003201fc3d2822f08c601bc3dd87bd0842313200cc7bb002a1efc00c87a7000a1e8c00d800900861ebc170803c80871eec3de903d02420ebc3d5401b802a1efc00c801b0f4d00f61228ec680371eec3de8121084212bc1498f848033006400a87be80331eec0348447000a1e8c3da87b308da3dc43d682d502f2198c3de863d08421162002c015000a09ec3da80090f7e1ef425787bb07c601a422383bb1c09001600c80690f7600543df8447000a1eec81e81ef0f7a1eac3d3842108de0eac31b8458803301a43dd87a5089600543df81fb207a0c243de87ab04ee134416084ad0f6900163da87bb048a1edc00287ad09e2006c3dd85510f7a12b428d86610c9e1c9c01e400583f6006c3d780431ee21ee41d880ff1e1a13a4284801900120d2c25980050601010e00d87bb0f4e11bc03480431cf21ee2021c0ff1ce2059c15f401b8f5e0b243d682df0f4a0b6c00485090f7601a422380190f4e010c03480ff1ce21eec58287b3003614143dc40438f76142416d800905be1e9416487ad00321e9c2378069088e0bbc2a88f17008601dc03a80710f6e042c3d584d50f7213bc09f404385921eb478b87bb08de0b7c3d28069088e0b6c00482ef0aa215ac3dc84ef008603843db80630f55010e636809f034a0d3a00cc0ff0ce63c3410381a3041a151400c8f1703da010c7cd80a50e9a075200cc091014a07aa004c009074221ba004c535001200540248073003223944e189cd00b705142b886410e51006603980490032068400a827b0a6a016c0248083088e3eec00a83e300e609ec0e7807f189d020e039801504220d52039c0490a6a002403984b90e6e271a039c019034204340248535002a21dc2c8806910da0ab4438405d802a0f8c7028de304460e0c0ed8dfe809300244398155002a27847dd85350a9e3ef40258e3113b1006600c805d0676012200cc5dd0ae2002400c801500e623944e18145139901ce2ed863d00ba006403983550b262372039c05d0012276c0248019051e034a02ec0490032002400a89e111c20b8402e85dd0b1e26fc03580f700f9017600a89e1003223841708553202e0022024c01510ee21cc00c8009106e276c034403d899e3f1201dc159060e1764327860d04fa036c75e901f0b4e046c79180cd007a012420b832f08fa38da00cc015003221dc04189cc803300ec0048159003227244dc82fd1389006629a800902b2017423680188077005403989c9139a26e422380091392056417f853500760cfa039c01500e621dc041c9c3002a278400485770a6901ce16f85530012022c087815905de14d402e846d01060e9424f8f4709c20c7c66485dd0e0e1c24034841d082e01242ff807302823ada041c0090a6a056417f87510b2a16440cd82ad00ce15ac438405d8aa6002404581e910e5002600485350ff200543fe8089034201740d0870f0a6a1fe42108009002a1ff404185110c850226210830904ee00cc28b85151f0a23b2004c0090a6a1fe42108032801314d43fc8421001214d43f987f9002a1ff4223830904ee120431d86390c9e1914285837b095a1fd2004c7f9002a1ff40d080090fa6112416f82b300bb055c02e408383421fe400a87fd0aa20492004c7f9002a1ff404787f504f63eec70284470fe5001613b8dcf034609e42a18009000a02940ea406389aa04fa02ec1590f51016e06782d9061207bc13b8127084211bc02d8447051d016e0018fbb17b61164218863b077e193c15b872c805306245d34017850200543428155009600a4256903d002d00a600a8685207a27b406c828500960554077858308ce38b45214023a07a0a141408069002a008c02d881f14ba1554014405b8a9e00a41fb87ff1032206c27188790c9a05c432287e303de409422487d680530554025821b040627aa011c28100d2005452f89ed103a296c52b80d902aa012c2a88023204a087c0f78ed11311008e034881d02aa3824330401794be29740ee89ee801f01f442687b5107e003c4464015813a0054041852d002e00a429784f5098a02cc01180a7004e397c75284350af2019c1f983d704ee06d4284805b00ba0bdc1d18f890a6a05b4355867b024e16842aa80890b9e14c4176811702fe2e0a02dc09d1cea005c05380291cbe008c4ce85010a5e02cc13b84a706aa0a04813828f00d206fc11c821915923d942aa8a54802f0274297852d005202cc05384f71cea397c041801502e6075400b80630a0202d41408c5d00b6054c152826701f100a604e852f014e14b427a8015097a002c0ea8041005102ce053809d0a5e094427d40a7861207e4041c015014e020c04ec08f0029020e04180230a5e14b427b80c1097a02cc09b8149133a0be41298e9902ee02720a4c13703aa005209bc52f018212f429684f503be00a2060c1371e1e020c18480150046073405a8c15018104de75280830612005401181d5086a1b6c38f80c081070f6c297801503de020c0ea800b0551020e00a81ef07b614b427a852f03be020c154401580460054196852f1fc23a9425e84bb03f60c2403f826d02a604dc0de876d005104de011807f026e052200ac015069639d200ac1fb06120f6c7ee8ea51cbe13ec00a802300fe) (ReplayFast.packedGroup 6 0x11c0108011003a0222009c003004600544ce8533002609dc0c582a9054e095c7d6837f021201f42ba82811a4e111c10e40218026062c15482a70132095c1048111008a0082014c1fb0047006c0f7806300a6008c03f8f5d15f20df431640018fb61f7c00087dc804707bc031830907b60054253827b0d9a2b3c14f807f1eba395c0118541030200a2035c7e100962152029c01f02d225944b087370fb1013e03e878312ca25844a4884d12ce1f640fe8f2f09fe00ea023c02f05160024023865d009e03240fc80fb02ea09d2027c0530df600bc1458009008e0324063865d00ea0f7c05280710459011e017828b0012014c37d877d0cba09dc02384e7016e056a023c0df01c2029436c403d8c923532017c02f027100062568000805f00f40178015008e203c5128a33057622443a3804b005a0a9c15483371476203c0fd8e2d035215a44c08613040e035c4fd4047805e0054023804f00e62252027c015005e011c22388ed0c82013c40483331019013e00a802f008e013c2d7888e809f00540178047088e23b431c8645028e13bc1da837b095a287a023ca3d050e28d45138551010d00f6017801504d201e401e804f147a28d44088047144d013e210804f088e23b432086390b1e15c42e985f70c8a10ac040806b00b605441bb809b06ca288c025813b09de1f1408e8445018502064048215101901e640789011476289451982150c32119c0a2403d9202241447d803d11fd01ce51d8813097228a202ac361032a024a027c81300b628a2017c02f002a013c4078891120228ec025806b078201f405e8097015a23ca027c02f04020054027805510262414518804b01b622c42b6856908ce15c413e85f90c8201cc23080db017a03a2039c015102607ec0fc8a2901163c847548537066a035407a89ff02d60dfc1d64055809e00bc10081fb03f2015440487c70782111c2a8846d090618e4322851f1ee2200a02ac4470aa2012c02a875711f50156035820b03363dc44fb404f805e080400a8005112a20ec035819b111500be0fd801507c6038c085804f005a01cc004827b00f201540fb802f0096057203ccab7000e09ac00480770596032c15a4073820215ac7ae807502c20e9a027c6db015e1972023c4ef033d00f601e8592803706d40fd804f00e6025400d82e900f211242a78421053a0d4c01884ab095a12a4025804710421a4418b874308da11a423581f280f3153c0a7807d017a12b414e80311592012c414401b812a005403281b500f220bc025803105a2006c5064079812a01cc00a8555029e108414e80e7017a01e4563882b0176012c004829f005901e614e84210aaa053c0af8ac713e501ce0da800f002a019402c8073105a20c417484491a4d01ce00b804b002a01940da8072809f005c03281b5002a40fc02787cf1086012c039c0310036121a027c03f002a019402c8073009e08c45d3407380ca01641198ba6809f00540258155009e247c49184cf01b6153c7dc404f82aa012c00a816308421cdc0788f87001240f4474403f923620fc3e5807d0e6e245200dc0490385005e00b8065036a06f400d801700ca06f400a81b5009e2b3c01f8081030500fe01f804f04a20c22027c01700ca06f40da81f503c6013c00b803f00b2015e0648274809f0204039403f802e01940de804f03c200240f1830902fa005413d81c9036a31142178450802f005c004804f036a0124031801500f207840f180570362089401f407980ca01641504017802e013c0da804900c600540f081e300ae06c45678072802f06d40318065001e02740948079002d02760da806300ca04340948079004502560da800e81130954114800881030124636402f812a33a40178da280b301640408065037902060da81df03e9016629581b503f6016414f8081002a150416b4059836a0204295814d001206bc1ed80dd00b2003c05f80790501020e1298123001102060da81fb03ea018c02481e703ca01ce009806f807e028c0044059836a0cb421e806f037a016403f85410616038c26d406f836a07ec21e81b5065a06f436080630d920374072800e80db108410f40498092018e0d3808080933bf403f4043895a086a00dc1e103e9004e05482590011003e0348005001e007c036801508c623042268013108201fc7784013801e22fc00f801511821134002806d0026043445c83b509de05a4256837b0cca17dc1b188aa8027003c45f801f002a230422680050576224418282df0bae19147d1807c801f003c4298043002601fc0028379002a118c4218ef10035003e0218339001d010e223844b002a2152007c00f002a118c002801306f201fc0b48043108a0ef4624404382d20054231800500260de403f83bb1891003e00980051076005444a82c3050619941b3800e802707ec0218013002a043445e8005028e22ba00cc01504f5004e08680430032112c02483b509de05a4256801306f5012602185550032112c4548f210c7618e40b484210c9e19141dd84ad1f460dec81f850a808700640fd801b021a22ec45685510896021a01ec3330c81006e00a88c28033214c00a8855088e23b431c864503f615440868089109e13bc28c84ad1099001600a87bf007a00143d1801b0f4a0064173800903de010c3d34019802a1efc03487bb00321ee400287a31d621eca01ec0690032)))) (q (q (ReplayFast.packedGroup 5 0x1e7a01dcb43178601345c740299bbe00f461b40158fa223ac2b78922800b00ec002899710c6012c0aa80151336154401484470eae263a01dc7ed000b00a402180050096216c021803b000a012c0fc805b028e20d4086885e800b010c01d85550842001414e80150fde111c022847f0c76193c80f87e8808b11b43f240438086002402287eb10c205544c68e2d0ada09f407640458086002402284af0526005401683db04f600a42238bda808b00544cc87ef10ca12e44c8404383f20c2414f8015008e011421087eb10c226644bd84f902aa010a022c1f9061200a413b8015008e013c27c84ad008a138c4308653088e278a027c015008e011443240478aaa153c4cc404583f20c2414f8015008e1fbc022897e808f00a414e84f9095a0eec27186570b5206640b78b82808b05547c3403f98c231ac0c38b5a80771fac025886080531f8c4c38069131212e44c1401d803a144428b812b0285007649585131a263d246ee4007838a2df2000c0cf0006003c00880070002023c193826d001215ac1528f0f1e82114400e81b311ad007614081d9053206ea007c00315d10006067900704ee006c00480b9002a0064001823d03e2043400a801f000225844aa896b088e0172000c015001e007c00089670fb225942a8874080030054007801f0002055402e8fe7043d004e0e988a4801b097c3c34001803e1f8400080048007005400d8003002607bc1f1802f006a00740348281182a055c18385d904fa003405c803e803b1d7405a4013802a0f8c00f8013033a014c1b0809300da01ac1dd81951a21004e00a824f016a1e342298497068e01841a483e107b204bc055400d802a0f8c001801b0262054c006800f0b0207ec184804b032d00360018131002a0f8c0f781d508a6068c00680b5051d000e00a8023005200bc01a8003159e41046b281cd04f6088400d8013040226742998217003a0e2c62e81350b3a16f40c9830701621764153829104fa096c01d8069051e00fe72e821880772b3c728827b0442148c1d186a7055602b40ff81331ae6215c1a88d6a804300bc47986a7110a19ba00ec99d042e14cc01f877d05020054567904104f6088472885230e3e3e241d181170522270442b40138052073400a8003159e410413d802300ea01dc023808d036e0244009828106820a9c04c829108bd004e0118029002a000c13d81b71da6004c128813c802702440238eff044e32c402240038026043c001802300ce005400d801d00fa00ec03a8077008e0084008802d0372209407388b680770a0403e81fd009e003c4a4878312ca25844b387d90aee0b6c01d401d8026008c0fd807500ee) (q (ReplayFast.packedGroup 4 0x108442987df00962d340898b3a800f0d2c0068021000e013c01880470065003601480090042061400681f503f61db40eb80630059003600480290042061419180210076003408f8b608053008400380828043008401e803b005607ec004829f03ea075c003802f04ae00a42a0800b05ad00a60148008805f07ec0fa81d700c600a602a8028804300f40da802100572e9c01f8b6106b62e0a010c03d001201040ea80070042004401c843704ae002c0298075008500860a5803d001201040ea81b504ee001c2bc8045025a002c0178201006a008481d802b07320ae4099885702062d840ca820e80a707bc14f81d0808707e402182a703ca167c16740458012001c17c8256808732c40fc403d8442052c00c8044805308845948d65007605b45b0859d007e38740208028805b03ac021803d0059011e0c88046809f064c0ca802c806300c411b802c809b0d6c190404784563562022c007118900d601a83068087064c0c88b930c922f5a01ec0eb032a36843248d408077019402c8212805300ec0ca8028800f000c0038001007900fe80a8187038100f657482dd000e00245be8243007e06540b2400795d20f6c110824d049607d40da81f905fe0a7c16e8407026a16842e78635004e2df45d38007035a0bac15589270c5a270407984b51a4a) (ReplayFast.packedGroup 3 0x3404631811900f600a2001c00302f500160048251003e0a7c006800503aa116c083401d800e00241fe801b0056092c0128037062a01443178f89010a071c0c685e50c6200bc00e8cc708a900be0038b731a2a346467a8d1101fa0fc2012c007001200940168ba7170606b465a85c10e6900b6001805e8057001c00f852f0012095c0138005002a2e9c3128b83035a32d41ad84c0802b0b740f781e503ce012403740058012007c14f800d03de001402f862506060054422400d800e160400687a08043001c0108cfe8053028408b86a08043001c630803319b6343c05080c4803f000c0fc400d800e072c00f8581020a))) (q (ReplayFast.packedGroup 2 0x18945c182ed0ba217a400580111aca32d4013804c8017015c0984005803e000c004802d000a008c0fa400580220014102829f03de002c0e84005802a095a001c00700120074128824d1aca0034010800316fa2e0c65a873506b606ac5a6818f18a1000e004801f003a006c002829f000500360038cf51a22) (q (ReplayFast.packedGroup 1 0x88400c800304420004002800716fa004c08a81ad031e091c62840058006088400085c9003208d2001c007003e000c00b810f00120bfc0028ba716fa) (ReplayFast.packedGroup 0 0x783db0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19132 : (runProg 6 (evenMask 217) (s19132,get4 s19132 0) p19132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h44 h76 h82 h84 h88 h94 h100 h102 h104 h106 h108 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u100 Z2061 100) 104) 112)
  have u120 := (R u112 (R u104 (R u100 Z2073 100) 104) 112)
  have u72 := (R u112 (R u104 (R u100 Z2074 100) 104) 112)
  have u107 := (R u112 (R u108 (R u100 Z2273 100) 108) 112)
  have u124 := (R u112 (R u108 (R u100 Z2285 100) 108) 112)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s19132 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4831 u72 72) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1257,(R (R Z5673 u102 102) u106 106),Z1257,Z1257⟩,⟨(R u49 Z2548 49),(R Z6921 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3688,(R (R Z7849 u110 110) u116 116),Z3688,Z3688⟩⟩,⟨⟨(R Z298 u102 102),(R Z4991 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1400,(R (R Z5963 u68 68) u82 82),Z1400,Z1400⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7114 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u79 Z648 79),(R Z5145 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1628 u24 24),(R Z6438 u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 Z3164 127),(R (R Z7255 u82 82) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4366⟩,⟨⟨(R Z967 u84 84),(R Z5461 u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2134 u106 106),(R Z6771 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3434,(R (R Z7640 u94 94) u116 116),Z3434,Z3434⟩,(R Z4672 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4883 u72 72) u106 106) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1288,(R (R Z5726 u103 103) u107 107),Z1288,Z1288⟩,⟨(R u20 Z2665 20),(R Z6979 u116 116),(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3746⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5027 u76 76) u102 102) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1441 u76 76) u84 84),Z6038,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2955 113),(R Z7160 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4042 u72 72) u124 124)⟩,⟨⟨Z695,Z5186,Z695,Z695⟩,⟨(R Z1735 u36 36),(R (R Z6587 u99 99) u110 110),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z3202,(R Z7340 u116 116),Z3202,Z3202⟩,(R Z4478 u102 102)⟩,⟨⟨Z1048,(R Z5512 u102 102),Z1048,Z1048⟩,⟨Z2318,(R (R Z6819 u68 68) u98 98),Z2318,Z2318⟩,⟨Z3493,(R Z7685 u116 116),Z3493,Z3493⟩,(R Z4732 u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4918 u76 76) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1304,(R (R (R Z5790 u102 102) u103 103) u107 107),Z1304,Z1304⟩,⟨Z2753,Z7015,Z2753,Z2753⟩,Z3831⟩,⟨⟨Z478,(R (R Z5055 u76 76) u120 120),Z478,Z478⟩,⟨Z1499,(R Z6155 u110 110),Z1499,Z1499⟩,⟨(R Z3013 u124 124),(R Z7190 u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩,(R (R Z4098 u76 76) u107 107)⟩,⟨⟨(R u15 Z735 15),Z5352,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1893,(R (R Z6720 u68 68) u94 94),Z1893,Z1893⟩,⟨(R u63 Z3247 63),(R Z7431 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4544 u120 120)⟩,⟨⟨Z1086,(R (R Z5557 u102 102) u124 124),Z1086,Z1086⟩,⟨Z2368,(R (R (R Z6845 u68 68) u98 98) u116 116),Z2368,Z2368⟩,⟨Z3561,(R (R Z7728 u94 94) u110 110),Z3561,Z3561⟩,(R Z4752 u72 72)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4963 u76 76) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1369,(R (R (R Z5817 u103 103) u106 106) u107 107),Z1369,Z1369⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z7050 u82 82) u116 116),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩,Z3876⟩,⟨⟨(R u79 Z555 79),(R Z5112 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,(R Z6231 u82 82),Z1516,Z1516⟩,⟨(R Z3094 u44 44),(R (R Z7227 u82 82) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4164 u106 106)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5397 u106 106) u107 107),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1944,(R (R Z6748 u68 68) u82 82),Z1944,Z1944⟩,⟨Z3324,(R (R Z7584 u94 94) u110 110),Z3324,Z3324⟩,(R Z4620 u102 102)⟩,⟨⟨(R u88 Z1158 88),(R Z5585 u120 120),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u113 Z2530 113),Z6893,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3620,(R (R Z7767 u98 98) u116 116),Z3620,Z3620⟩,(R Z4798 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4851 u72 72) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1264,(R (R Z5690 u106 106) u120 120),Z1264,Z1264⟩,⟨(R u113 Z2572 113),(R Z6936 u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3716⟩,⟨⟨(R u15 Z308 15),(R (R Z5003 u76 76) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1404,(R Z5982 u68 68),Z1404,Z1404⟩,⟨Z2912,(R (R Z7125 u94 94) u116 116),Z2912,Z2912⟩,(R (R Z4014 u72 72) u102 102)⟩,⟨⟨(R u79 Z659 79),(R (R Z5158 u102 102) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z6519 u94 94) u110 110),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z3177,(R Z7270 u82 82),Z3177,Z3177⟩,(R Z4387 u102 102)⟩,⟨⟨(R u20 Z974 20),(R (R Z5479 u102 102) u124 124),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z2144,(R Z6778 u68 68),Z2144,Z2144⟩,⟨Z3452,(R Z7646 u98 98),Z3452,Z3452⟩,(R (R Z4684 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4891 u72 72) u107 107) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1292,(R Z5731 u103 103),Z1292,Z1292⟩,⟨(R u49 Z2713 49),(R Z6986 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3765⟩,⟨⟨(R u65 Z437 65),(R (R Z5031 u76 76) u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z6067 u99 99),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2966,(R Z7169 u110 110),Z2966,Z2966⟩,(R Z4050 u76 76)⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z5328,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1783,(R Z6618 u116 116),Z1783,Z1783⟩,⟨(R (R Z3225 u94 94) u128 128),(R Z7352 u94 94),(R (R Z3225 u94 94) u128 128),(R (R Z3225 u94 94) u128 128)⟩,(R Z4492 u107 107)⟩,⟨⟨Z1069,(R Z5530 u124 124),Z1069,Z1069⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6827 u68 68),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3515,(R (R (R Z7693 u94 94) u98 98) u110 110),Z3515,Z3515⟩,(R (R Z4737 u72 72) u76 76)⟩⟩,⟨⟨⟨Z152,(R Z4941 u76 76),Z152,Z152⟩,⟨Z1308,(R (R (R Z5799 u102 102) u106 106) u120 120),Z1308,Z1308⟩,⟨Z2768,(R Z7032 u110 110),Z2768,Z2768⟩,Z3854⟩,⟨⟨Z502,(R Z5079 u102 102),Z502,Z502⟩,⟨Z1504,(R Z6182 u82 82),Z1504,Z1504⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7196 u82 82),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩,(R (R Z4110 u76 76) u120 120)⟩,⟨⟨(R u79 Z749 79),(R Z5366 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1919 u102 102) u103 103),(R (R Z6728 u68 68) u116 116),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u127 Z3257 127),(R Z7442 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R Z4592 u102 102) u103 103)⟩,⟨⟨Z1096,(R (R Z5563 u103 103) u120 120),Z1096,Z1096⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6861 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3579,(R (R (R Z7738 u98 98) u99 99) u116 116),Z3579,Z3579⟩,(R (R Z4759 u72 72) u102 102)⟩⟩,⟨⟨⟨Z261,(R Z4968 u76 76),Z261,Z261⟩,⟨Z1376,(R (R Z5827 u103 103) u107 107),Z1376,Z1376⟩,⟨(R u63 Z2808 63),Z7062,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3880⟩,⟨⟨(R Z587 u44 44),(R Z5121 u107 107),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1520,(R Z6250 u94 94),Z1520,Z1520⟩,⟨Z3124,(R Z7236 u82 82),Z3124,Z3124⟩,Z4188⟩,⟨⟨(R u20 Z875 20),(R (R Z5405 u107 107) u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z2001 u40 40),(R (R (R Z6753 u68 68) u82 82) u94 94),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3392,(R Z7596 u98 98),Z3392,Z3392⟩,(R (R Z4638 u103 103) u120 120)⟩,⟨⟨(R u88 Z1165 88),(R (R Z5618 u102 102) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u113 Z2535 113),(R Z6902 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3639,(R (R Z7793 u99 99) u110 110),Z3639,Z3639⟩,(R (R Z4807 u72 72) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4857 u72 72) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1273,(R (R Z5717 u102 102) u103 103),Z1273,Z1273⟩,⟨(R u113 Z2633 113),(R Z6943 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3724⟩,⟨⟨(R u79 Z343 79),(R (R Z5009 u76 76) u120 120),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u20 Z1408 20),(R (R Z5995 u68 68) u99 99),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 Z2930 49),(R (R Z7133 u98 98) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R (R Z4021 u72 72) u106 106)⟩,⟨⟨Z679,(R (R Z5165 u103 103) u106 106),Z679,Z679⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6527 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z3194,(R (R Z7288 u82 82) u110 110),Z3194,Z3194⟩,Z4422⟩,⟨⟨(R u20 Z984 20),(R Z5487 u103 103),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2154,(R (R Z6789 u68 68) u110 110),Z2154,Z2154⟩,⟨Z3458,(R Z7651 u98 98),Z3458,Z3458⟩,(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4903 u72 72) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1296,(R Z5742 u107 107),Z1296,Z1296⟩,⟨(R u113 Z2732 113),(R Z6991 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3813⟩,⟨⟨(R u65 Z447 65),(R (R Z5037 u76 76) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1471,(R Z6091 u116 116),Z1471,Z1471⟩,⟨Z2981,(R Z7176 u82 82),Z2981,Z2981⟩,(R Z4070 u76 76)⟩,⟨⟨(R (R (R Z723 u80 80) u94 94) u110 110),(R Z5333 u106 106),(R (R (R Z723 u80 80) u94 94) u110 110),(R (R (R Z723 u80 80) u94 94) u110 110)⟩,⟨(R Z1789 u36 36),(R Z6695 u110 110),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z3232 63),(R Z7361 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4506 u124 124)⟩,⟨⟨Z1074,(R Z5535 u106 106),Z1074,Z1074⟩,⟨Z2354,(R (R Z6831 u68 68) u94 94),Z2354,Z2354⟩,⟨Z3528,(R (R Z7708 u94 94) u110 110),Z3528,Z3528⟩,(R (R (R Z4742 u72 72) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4949 u76 76) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1330,(R (R (R Z5805 u102 102) u107 107) u124 124),Z1330,Z1330⟩,⟨Z2776,(R Z7037 u82 82),Z2776,Z2776⟩,Z3861⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5086 u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1508,(R (R Z6195 u82 82) u98 98),Z1508,Z1508⟩,⟨(R u63 Z3025 63),(R Z7201 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4132⟩,⟨⟨(R u15 Z760 15),(R (R Z5382 u102 102) u103 103),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1930,(R Z6735 u68 68),Z1930,Z1930⟩,⟨(R u63 Z3266 63),Z7466,(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R (R Z4600 u102 102) u107 107)⟩,⟨⟨Z1112,(R Z5567 u106 106),Z1112,Z1112⟩,⟨(R u49 Z2511 49),(R (R (R Z6878 u68 68) u110 110) u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3603,(R Z7747 u98 98),Z3603,Z3603⟩,(R Z4767 u72 72)⟩⟩,⟨⟨⟨Z270,(R Z4974 u76 76),Z270,Z270⟩,⟨Z1390,(R (R Z5844 u106 106) u120 120),Z1390,Z1390⟩,⟨(R u63 Z2826 63),(R Z7072 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3884⟩,⟨⟨(R Z591 u44 44),(R Z5131 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6278 u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z3128 63),(R (R (R Z7244 u82 82) u94 94) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4318⟩,⟨⟨(R u20 Z922 20),(R Z5416 u120 120),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2087,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2087,Z2087⟩,⟨Z3397,Z7622,Z3397,Z3397⟩,(R Z4648 u103 103)⟩,⟨⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R (R Z5635 u106 106) u120 120),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,⟨(R u113 Z2540 113),(R (R Z6907 u82 82) u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3649,(R Z7814 u110 110),Z3649,Z3649⟩,(R Z4815 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4871 u72 72) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1283,(R (R Z5722 u102 102) u120 120),Z1283,Z1283⟩,⟨(R u20 Z2654 20),(R Z6971 u94 94),(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3738⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R (R Z5022 u76 76) u102 102) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u20 Z1412 20),(R Z6023 u68 68),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2946 113),(R Z7148 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4030 u72 72)⟩,⟨⟨Z691,(R (R Z5175 u106 106) u120 120),Z691,Z691⟩,⟨Z1729,(R (R Z6555 u98 98) u110 110),Z1729,Z1729⟩,⟨Z3198,(R Z7292 u82 82),Z3198,Z3198⟩,Z4452⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R Z5507 u120 120),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2214 u44 44),(R (R Z6814 u68 68) u110 110),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3465,Z7677,Z3465,Z3465⟩,Z4708⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),(R Z4909 u76 76),(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨Z1300,(R (R Z5750 u120 120) u124 124),Z1300,Z1300⟩,⟨(R u113 Z2743 113),(R Z6999 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3827⟩,⟨⟨Z459,(R (R Z5048 u76 76) u120 120),Z459,Z459⟩,⟨(R Z1494 u94 94),(R Z6127 u94 94),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2991,(R (R Z7184 u82 82) u110 110),Z2991,Z2991⟩,(R (R Z4086 u76 76) u102 102)⟩,⟨⟨(R u15 Z731 15),(R Z5338 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1874,(R Z6713 u68 68),Z1874,Z1874⟩,⟨(R u63 Z3237 63),(R Z7394 u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4524 u103 103)⟩,⟨⟨Z1082,(R (R Z5551 u102 102) u103 103),Z1082,Z1082⟩,⟨Z2358,(R (R Z6838 u68 68) u94 94),Z2358,Z2358⟩,⟨Z3542,(R (R Z7719 u94 94) u110 110),Z3542,Z3542⟩,(R (R Z4746 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4957 u76 76) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5810 u102 102),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2788,(R (R Z7042 u82 82) u94 94),Z2788,Z2788⟩,Z3866⟩,⟨⟨(R u15 Z518 15),Z5103,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1512,(R (R Z6219 u82 82) u110 110),Z1512,Z1512⟩,⟨(R u127 Z3062 127),(R (R Z7223 u82 82) u110 110),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4146⟩,⟨⟨(R u15 Z766 15),(R (R Z5387 u102 102) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1934,(R (R Z6744 u68 68) u110 110),Z1934,Z1934⟩,⟨(R u63 Z3273 63),(R Z7575 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R (R Z4612 u102 102) u120 120)⟩,⟨⟨(R Z1150 u24 24),(R (R Z5574 u107 107) u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u113 Z2526 113),(R (R Z6882 u68 68) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3616,(R (R (R Z7763 u98 98) u110 110) u116 116),Z3616,Z3616⟩,(R (R Z4792 u72 72) u106 106)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R Z4980 u76 76),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1395,(R (R Z5852 u106 106) u124 124),Z1395,Z1395⟩,⟨Z2860,Z7106,Z2860,Z2860⟩,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R u15 Z634 15),(R Z5139 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6338 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z3153 127),(R (R Z7249 u82 82) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4346 u107 107)⟩,⟨⟨Z962,(R Z5429 u124 124),Z962,Z962⟩,⟨Z2109,(R Z6766 u68 68),Z2109,Z2109⟩,⟨Z3417,(R (R Z7633 u94 94) u98 98),Z3417,Z3417⟩,(R (R Z4663 u106 106) u120 120)⟩,⟨⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R Z5656 u106 106),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,⟨(R u49 Z2544 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3680,(R Z7838 u110 110),Z3680,Z3680⟩,(R (R Z4823 u72 72) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4838 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1259,(R (R Z5677 u102 102) u120 120),Z1259,Z1259⟩,⟨(R u49 Z2549 49),(R Z6922 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3697,(R (R Z7850 u110 110) u116 116),Z3697,Z3697⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R (R Z4993 u76 76) u102 102),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1401,(R Z5967 u68 68),Z1401,Z1401⟩,⟨(R (R Z2883 u24 24) u40 40),Z7116,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u79 Z656 79),(R Z5146 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1629,(R Z6450 u94 94),Z1629,Z1629⟩,⟨(R u127 Z3165 127),(R (R Z7256 u82 82) u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4374⟩,⟨⟨Z969,(R (R Z5473 u102 102) u103 103),Z969,Z969⟩,⟨Z2141,(R (R Z6775 u68 68) u110 110),Z2141,Z2141⟩,⟨Z3436,(R Z7641 u94 94),Z3436,Z3436⟩,(R Z4674 u107 107)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4886 u72 72) u106 106) u120 120),Z35,Z35⟩,⟨Z1289,(R Z5727 u103 103),Z1289,Z1289⟩,⟨(R u49 Z2706 49),Z6980,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3749⟩,⟨⟨(R u1 Z415 1),(R (R Z5028 u76 76) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1443 u76 76) u124 124),Z6051,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u113 Z2956 113),Z7162,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4044 u72 72) u124 124)⟩,⟨⟨Z696,(R Z5191 u120 120),Z696,Z696⟩,⟨(R Z1736 u36 36),(R (R Z6591 u99 99) u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z3203,(R (R Z7343 u94 94) u98 98),Z3203,Z3203⟩,(R Z4480 u102 102)⟩,⟨⟨Z1051,(R Z5519 u124 124),Z1051,Z1051⟩,⟨Z2319,(R Z6823 u68 68),Z2319,Z2319⟩,⟨Z3495,Z7687,Z3495,Z3495⟩,(R (R Z4733 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4919 u76 76) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1305,(R (R (R Z5794 u102 102) u103 103) u124 124),Z1305,Z1305⟩,⟨Z2755,(R Z7023 u110 110),Z2755,Z2755⟩,Z3832⟩,⟨⟨Z483,(R (R Z5056 u76 76) u124 124),Z483,Z483⟩,⟨Z1501,(R Z6159 u116 116),Z1501,Z1501⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z7191 u82 82) u94 94),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩,(R (R Z4100 u76 76) u107 107)⟩,⟨⟨(R u15 Z741 15),(R Z5354 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1894,(R (R Z6721 u68 68) u98 98),Z1894,Z1894⟩,⟨(R u127 Z3253 127),Z7432,(R u127 Z3253 127),(R u127 Z3253 127)⟩,Z4550⟩,⟨⟨Z1093,(R Z5558 u102 102),Z1093,Z1093⟩,⟨(R Z2369 u48 48),(R (R Z6846 u68 68) u98 98),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3572,(R (R Z7729 u94 94) u110 110),Z3572,Z3572⟩,(R Z4754 u72 72)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4964 u76 76) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1370,(R (R Z5818 u103 103) u106 106),Z1370,Z1370⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z7051 u82 82),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩,Z3877⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z5113 u124 124),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨Z1517,Z6234,Z1517,Z1517⟩,⟨(R Z3095 u44 44),(R (R Z7228 u82 82) u98 98),(R Z3095 u44 44),(R Z3095 u44 44)⟩,Z4172⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5400 u106 106) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1948 u40 40),(R (R Z6749 u68 68) u82 82),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z3325,(R (R Z7585 u94 94) u116 116),Z3325,Z3325⟩,(R (R Z4624 u103 103) u106 106)⟩,⟨⟨(R u88 Z1159 88),(R Z5586 u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u113 Z2531 113),Z6899,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3632,(R Z7768 u98 98),Z3632,Z3632⟩,(R (R Z4804 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4852 u72 72) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1265,(R Z5692 u106 106),Z1265,Z1265⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z6938,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,Z3718⟩,⟨⟨(R u15 Z309 15),(R (R Z5004 u76 76) u103 103),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u20 Z1405 20),(R Z5983 u68 68),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2920 49),(R Z7127 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4016 u72 72) u102 102)⟩,⟨⟨(R u79 Z660 79),(R (R Z5162 u102 102) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1659,(R (R Z6521 u94 94) u116 116),Z1659,Z1659⟩,⟨Z3184,(R (R Z7279 u82 82) u110 110),Z3184,Z3184⟩,(R Z4398 u107 107)⟩,⟨⟨(R u20 Z978 20),(R (R Z5481 u103 103) u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2145,(R Z6781 u68 68),Z2145,Z2145⟩,⟨Z3454,(R (R Z7648 u98 98) u110 110),Z3454,Z3454⟩,(R (R Z4686 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4893 u72 72) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1293,(R (R Z5735 u106 106) u120 120),Z1293,Z1293⟩,⟨(R u49 Z2719 49),(R (R Z6988 u94 94) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3773⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5033 u76 76) u103 103) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,Z6071,Z1447,Z1447⟩,⟨Z2976,(R Z7171 u116 116),Z2976,Z2976⟩,(R Z4052 u76 76)⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z5329,(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R Z1786 u36 36),Z6623,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R (R Z3226 u94 94) u110 110) u128 128),(R Z7356 u98 98),(R (R (R Z3226 u94 94) u110 110) u128 128),(R (R (R Z3226 u94 94) u110 110) u128 128)⟩,Z4496⟩,⟨⟨Z1070,Z5531,Z1070,Z1070⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6828 u68 68),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3517,(R (R (R Z7694 u94 94) u98 98) u116 116),Z3517,Z3517⟩,(R (R Z4738 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4943 u76 76) u102 102),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1317,(R (R (R Z5800 u102 102) u106 106) u124 124),Z1317,Z1317⟩,⟨Z2769,(R Z7033 u110 110),Z2769,Z2769⟩,Z3858⟩,⟨⟨(R Z506 u76 76),(R Z5080 u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1505,(R Z6186 u82 82),Z1505,Z1505⟩,⟨Z3018,(R (R Z7198 u82 82) u110 110),Z3018,Z3018⟩,(R (R Z4114 u76 76) u124 124)⟩,⟨⟨(R u79 Z751 79),(R Z5370 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1920 u102 102) u103 103),(R Z6729 u68 68),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u127 Z3261 127),(R (R Z7449 u98 98) u110 110),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R (R Z4594 u102 102) u106 106)⟩,⟨⟨(R Z1102 u24 24),(R (R Z5564 u103 103) u124 124),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6870 u68 68) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3589,(R (R Z7744 u98 98) u110 110),Z3589,Z3589⟩,(R (R Z4761 u72 72) u106 106)⟩⟩,⟨⟨⟨Z262,(R (R Z4970 u76 76) u102 102),Z262,Z262⟩,⟨Z1381,(R (R Z5838 u106 106) u107 107),Z1381,Z1381⟩,⟨(R u63 Z2811 63),(R Z7065 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3881⟩,⟨⟨(R Z588 u44 44),Z5126,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1522,(R Z6254 u98 98),Z1522,Z1522⟩,⟨(R u63 Z3125 63),(R Z7237 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4278 u102 102)⟩,⟨⟨(R u20 Z876 20),(R Z5407 u107 107),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R Z2002 u40 40),(R (R (R Z6754 u68 68) u82 82) u98 98),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3393,(R Z7608 u110 110),Z3393,Z3393⟩,(R (R Z4640 u103 103) u120 120)⟩,⟨⟨Z1167,(R (R Z5622 u102 102) u120 120),Z1167,Z1167⟩,⟨(R u113 Z2536 113),(R Z6904 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3641,(R Z7804 u110 110),Z3641,Z3641⟩,(R (R Z4810 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4858 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1274,(R (R Z5718 u102 102) u106 106),Z1274,Z1274⟩,⟨(R u113 Z2635 113),Z6944,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3733⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5010 u76 76) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u20 Z1409 20),(R Z6007 u68 68),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 Z2932 49),(R (R Z7134 u98 98) u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4024 u72 72) u106 106)⟩,⟨⟨Z688,(R (R Z5166 u103 103) u107 107),Z688,Z688⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6535 u98 98) u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z3195,(R (R Z7289 u82 82) u110 110),Z3195,Z3195⟩,Z4428⟩,⟨⟨(R u20 Z985 20),(R (R Z5491 u106 106) u120 120),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2155,(R (R Z6790 u68 68) u116 116),Z2155,Z2155⟩,⟨Z3460,(R Z7663 u110 110),Z3460,Z3460⟩,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4905 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1297,(R Z5744 u120 120),Z1297,Z1297⟩,⟨(R u113 Z2733 113),(R Z6993 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3816⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5039 u76 76) u106 106) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,Z6095,Z1491,Z1491⟩,⟨Z2984,(R (R Z7177 u82 82) u94 94),Z2984,Z2984⟩,(R Z4072 u76 76)⟩,⟨⟨(R u15 Z726 15),(R Z5334 u107 107),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1791,(R Z6697 u110 110),Z1791,Z1791⟩,⟨(R u63 Z3233 63),(R Z7385 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4512⟩,⟨⟨Z1075,(R Z5539 u120 120),Z1075,Z1075⟩,⟨Z2355,(R (R (R Z6835 u68 68) u94 94) u110 110),Z2355,Z2355⟩,⟨Z3533,(R (R Z7709 u94 94) u116 116),Z3533,Z3533⟩,(R (R (R Z4743 u72 72) u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4950 u76 76) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5806 u102 102) u107 107),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2777,(R Z7038 u82 82),Z2777,Z2777⟩,Z3862⟩,⟨⟨(R Z510 u106 106),Z5087,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1509,(R (R Z6199 u82 82) u99 99),Z1509,Z1509⟩,⟨(R u63 Z3031 63),(R Z7215 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4136⟩,⟨⟨(R u15 Z761 15),(R (R Z5383 u102 102) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1931,(R (R Z6737 u68 68) u94 94),Z1931,Z1931⟩,⟨(R u63 Z3268 63),(R Z7484 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R Z4602 u102 102)⟩,⟨⟨(R u88 Z1118 88),(R (R Z5569 u106 106) u120 120),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R u49 Z2518 49),(R (R Z6879 u68 68) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3613,(R (R Z7755 u98 98) u110 110),Z3613,Z3613⟩,(R Z4785 u72 72)⟩⟩,⟨⟨⟨Z272,(R (R Z4976 u76 76) u120 120),Z272,Z272⟩,⟨Z1392,(R Z5846 u106 106),Z1392,Z1392⟩,⟨(R u127 Z2847 127),Z7080,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3885⟩,⟨⟨Z618,(R Z5135 u120 120),Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6283 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z3140 63),(R (R (R Z7245 u82 82) u94 94) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4322⟩,⟨⟨(R u20 Z925 20),(R Z5417 u124 124),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z2104,(R (R Z6762 u68 68) u82 82),Z2104,Z2104⟩,⟨Z3399,(R Z7628 u110 110),Z3399,Z3399⟩,(R (R Z4652 u106 106) u107 107)⟩,⟨⟨(R (R u88 (R Z1230 u84 84) 88) u120 120),(R Z5642 u107 107),(R (R u88 (R Z1230 u84 84) 88) u120 120),(R (R u88 (R Z1230 u84 84) 88) u120 120)⟩,⟨Z2541,(R Z6909 u82 82),Z2541,Z2541⟩,⟨Z3651,(R Z7816 u116 116),Z3651,Z3651⟩,(R (R Z4817 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4873 u72 72) u102 102) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1285,(R (R Z5723 u102 102) u124 124),Z1285,Z1285⟩,⟨(R u20 Z2656 20),(R Z6972 u98 98),(R u20 Z2656 20),(R u20 Z2656 20)⟩,Z3739⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z5023 u76 76) u102 102) u107 107),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1413,(R Z6027 u68 68),Z1413,Z1413⟩,⟨(R u113 Z2947 113),Z7150,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4032 u72 72)⟩,⟨⟨Z692,(R (R Z5176 u106 106) u124 124),Z692,Z692⟩,⟨Z1730,(R (R Z6558 u98 98) u116 116),Z1730,Z1730⟩,⟨Z3199,(R Z7296 u94 94),Z3199,Z3199⟩,(R Z4458 u120 120)⟩,⟨⟨Z1023,(R Z5508 u124 124),Z1023,Z1023⟩,⟨Z2300,(R (R Z6815 u68 68) u116 116),Z2300,Z2300⟩,⟨Z3467,(R (R Z7682 u110 110) u116 116),Z3467,Z3467⟩,(R (R Z4724 u120 120) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z4910 u76 76),Z88,Z88⟩,⟨Z1301,(R Z5751 u120 120),Z1301,Z1301⟩,⟨(R u113 Z2744 113),(R Z7000 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3828⟩,⟨⟨Z471,(R (R Z5049 u76 76) u124 124),Z471,Z471⟩,⟨(R Z1495 u94 94),(R Z6131 u98 98),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2998,(R (R Z7185 u82 82) u116 116),Z2998,Z2998⟩,(R (R Z4088 u76 76) u102 102)⟩,⟨⟨(R u15 Z732 15),Z5339,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1875,(R (R Z6714 u68 68) u82 82),Z1875,Z1875⟩,⟨(R u63 Z3238 63),(R Z7395 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4528 u106 106)⟩,⟨⟨Z1083,(R (R Z5552 u102 102) u106 106),Z1083,Z1083⟩,⟨Z2365,(R (R Z6840 u68 68) u98 98),Z2365,Z2365⟩,⟨Z3543,(R (R Z7720 u94 94) u116 116),Z3543,Z3543⟩,(R (R (R Z4748 u72 72) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4958 u76 76) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,(R (R (R Z5814 u102 102) u120 120) u124 124),Z1341,Z1341⟩,⟨Z2797,(R (R Z7043 u82 82) u98 98),Z2797,Z2797⟩,Z3873⟩,⟨⟨(R u15 Z519 15),Z5104,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1513,(R (R Z6222 u82 82) u116 116),Z1513,Z1513⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7224 u82 82) u116 116),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,(R Z4154 u102 102)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5388 u102 102) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1941,(R (R Z6745 u68 68) u116 116),Z1941,Z1941⟩,⟨Z3317,Z7577,Z3317,Z3317⟩,(R (R Z4614 u102 102) u124 124)⟩,⟨⟨(R Z1153 u24 24),(R (R Z5575 u107 107) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2527 113),(R Z6883 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3617,(R (R Z7764 u98 98) u110 110),Z3617,Z3617⟩,(R (R Z4793 u72 72) u107 107)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z4982 u76 76) u102 102),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1397,(R (R Z5872 u120 120) u124 124),Z1397,Z1397⟩,⟨Z2870,(R Z7107 u94 94),Z2870,Z2870⟩,(R Z3978 u72 72)⟩,⟨⟨(R u79 Z645 79),(R Z5140 u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6402,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z3154 127),(R (R Z7251 u82 82) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4352⟩,⟨⟨(R Z964 u84 84),(R Z5440 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2130 u106 106) u107 107),(R Z6767 u68 68),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨Z3420,(R Z7635 u94 94),Z3420,Z3420⟩,(R (R Z4664 u106 106) u120 120)⟩,⟨⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R Z5660 u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,⟨(R u49 Z2545 49),(R Z6915 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3682,(R Z7839 u110 110),Z3682,Z3682⟩,(R (R Z4824 u72 72) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4842 u72 72) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1260,(R (R Z5678 u102 102) u124 124),Z1260,Z1260⟩,⟨(R u49 Z2550 49),(R Z6929 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3699,(R Z7851 u110 110),Z3699,Z3699⟩⟩,⟨⟨Z300,(R (R Z4995 u76 76) u106 106),Z300,Z300⟩,⟨(R u20 Z1402 20),(R Z5978 u68 68),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7117,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,(R Z4006 u72 72)⟩,⟨⟨(R u79 Z657 79),Z5147,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1630 u24 24),(R (R Z6495 u94 94) u98 98),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z3166 127),(R (R Z7268 u82 82) u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4378⟩,⟨⟨(R u20 Z972 20),(R (R Z5474 u102 102) u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2142,(R (R Z6776 u68 68) u116 116),Z2142,Z2142⟩,⟨Z3437,(R Z7642 u94 94),Z3437,Z3437⟩,(R Z4676 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4887 u72 72) u106 106) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1290,(R (R Z5729 u103 103) u120 120),Z1290,Z1290⟩,⟨(R u49 Z2707 49),(R (R Z6982 u94 94) u98 98),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3756⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5029 u76 76) u103 103) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z6055,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2958 113),(R (R Z7167 u110 110) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4046 u72 72)⟩,⟨⟨Z697,(R Z5192 u124 124),Z697,Z697⟩,⟨Z1737,(R Z6595 u99 99),Z1737,Z1737⟩,⟨Z3208,(R (R Z7350 u94 94) u116 116),Z3208,Z3208⟩,(R Z4488 u106 106)⟩,⟨⟨Z1057,Z5521,Z1057,Z1057⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z6825 u68 68) u110 110),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3496,(R (R Z7689 u94 94) u98 98),Z3496,Z3496⟩,(R (R Z4735 u72 72) u76 76)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z4920 u76 76),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1306,(R (R (R Z5796 u102 102) u106 106) u107 107),Z1306,Z1306⟩,⟨Z2764,Z7026,Z2764,Z2764⟩,Z3847⟩,⟨⟨Z484,Z5074,Z484,Z484⟩,⟨Z1502,Z6163,Z1502,Z1502⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z7192 u82 82) u98 98),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩,(R Z4102 u76 76)⟩,⟨⟨(R u79 Z747 79),Z5362,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1896,(R Z6723 u68 68),Z1896,Z1896⟩,⟨(R u127 Z3254 127),(R (R Z7440 u94 94) u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4552⟩,⟨⟨Z1094,(R (R Z5559 u103 103) u106 106),Z1094,Z1094⟩,⟨(R Z2370 u48 48),(R (R Z6847 u68 68) u98 98),(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3575,(R (R Z7730 u94 94) u116 116),Z3575,Z3575⟩,(R Z4756 u72 72)⟩⟩,⟨⟨⟨Z244,(R Z4965 u76 76),Z244,Z244⟩,⟨Z1371,(R (R (R Z5820 u103 103) u106 106) u120 120),Z1371,Z1371⟩,⟨(R Z2804 u102 102),(R Z7052 u82 82),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3878⟩,⟨⟨Z579,Z5114,Z579,Z579⟩,⟨Z1518,Z6242,Z1518,Z1518⟩,⟨(R Z3096 u44 44),(R (R Z7234 u82 82) u110 110),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R Z4178 u120 120)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5401 u106 106) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1950 u40 40),(R (R Z6751 u68 68) u82 82),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z3372,(R Z7587 u94 94),Z3372,Z3372⟩,(R (R Z4628 u103 103) u107 107)⟩,⟨⟨(R u88 Z1161 88),(R Z5606 u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u113 Z2532 113),Z6900,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3635,(R (R Z7784 u99 99) u116 116),Z3635,Z3635⟩,(R (R Z4805 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4854 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1267,(R Z5706 u120 120),Z1267,Z1267⟩,⟨(R u49 Z2597 49),Z6940,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3719⟩,⟨⟨(R u15 Z320 15),(R (R Z5005 u76 76) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1406,(R (R Z5985 u68 68) u94 94),Z1406,Z1406⟩,⟨(R u49 Z2921 49),(R Z7129 u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4018 u72 72) u103 103)⟩,⟨⟨Z669,(R (R Z5163 u102 102) u124 124),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6522 u94 94) u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z3186,(R Z7282 u82 82),Z3186,Z3186⟩,(R Z4410 u120 120)⟩,⟨⟨(R u20 Z979 20),(R (R Z5485 u103 103) u120 120),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2146,(R (R Z6782 u68 68) u94 94),Z2146,Z2146⟩,⟨Z3455,(R (R Z7649 u98 98) u116 116),Z3455,Z3455⟩,(R (R Z4688 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4901 u72 72) u120 120) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1294,(R (R Z5736 u106 106) u124 124),Z1294,Z1294⟩,⟨(R u113 Z2727 113),(R (R Z6989 u94 94) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3774⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5034 u76 76) u103 103) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,Z6079,Z1452,Z1452⟩,⟨Z2977,(R Z7173 u82 82),Z2977,Z2977⟩,(R Z4062 u76 76)⟩,⟨⟨(R (R (R Z720 u80 80) u94 94) u110 110),(R Z5331 u102 102),(R (R (R Z720 u80 80) u94 94) u110 110),(R (R (R Z720 u80 80) u94 94) u110 110)⟩,⟨(R Z1787 u36 36),(R Z6663 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z3227 u94 94) u110 110) u128 128),(R (R Z7358 u98 98) u110 110),(R (R (R Z3227 u94 94) u110 110) u128 128),(R (R (R Z3227 u94 94) u110 110) u128 128)⟩,(R Z4502 u120 120)⟩,⟨⟨Z1071,(R Z5533 u102 102),Z1071,Z1071⟩,⟨(R Z2347 u111 111),(R (R (R Z6829 u68 68) u94 94) u98 98),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3521,(R (R Z7695 u94 94) u98 98),Z3521,Z3521⟩,(R (R Z4739 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4945 u76 76) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1318,(R (R Z5801 u102 102) u106 106),Z1318,Z1318⟩,⟨Z2773,(R Z7034 u116 116),Z2773,Z2773⟩,Z3859⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5081 u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1506,(R (R Z6190 u82 82) u94 94),Z1506,Z1506⟩,⟨(R u63 Z3019 63),(R (R Z7199 u82 82) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4118 u76 76)⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z5371 u124 124),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R Z1922 u102 102),(R (R Z6731 u68 68) u82 82),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R Z7450 u98 98) u116 116),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩,(R (R Z4596 u102 102) u106 106)⟩,⟨⟨(R u88 Z1105 88),(R Z5565 u103 103),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6872 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3601,(R (R Z7745 u98 98) u116 116),Z3601,Z3601⟩,(R (R Z4765 u72 72) u120 120)⟩⟩,⟨⟨⟨Z263,(R (R Z4971 u76 76) u103 103),Z263,Z263⟩,⟨Z1382,(R (R (R Z5840 u106 106) u107 107) u120 120),Z1382,Z1382⟩,⟨(R u63 Z2814 63),Z7067,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3882⟩,⟨⟨(R Z589 u44 44),Z5127,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1526,(R Z6255 u98 98),Z1526,Z1526⟩,⟨(R u63 Z3126 63),(R (R (R Z7238 u82 82) u94 94) u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4307 u124 124)⟩,⟨⟨Z889,(R Z5409 u120 120),Z889,Z889⟩,⟨Z2084,(R (R Z6756 u68 68) u82 82),Z2084,Z2084⟩,⟨Z3394,(R Z7619 u110 110),Z3394,Z3394⟩,(R (R Z4644 u103 103) u124 124)⟩,⟨⟨Z1181,(R (R Z5623 u102 102) u124 124),Z1181,Z1181⟩,⟨(R u113 Z2537 113),(R Z6905 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3642,(R (R Z7812 u110 110) u116 116),Z3642,Z3642⟩,(R (R Z4811 u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4869 u72 72) u102 102) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1277,(R (R Z5719 u102 102) u107 107),Z1277,Z1277⟩,⟨(R (R Z2645 u99 99) u116 116),Z6945,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3735⟩,⟨⟨(R Z374 u24 24),(R Z5011 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1410,(R (R Z6015 u68 68) u110 110),Z1410,Z1410⟩,⟨(R u113 Z2940 113),(R Z7135 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4026 u72 72) u107 107)⟩,⟨⟨Z689,(R (R Z5172 u106 106) u107 107),Z689,Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6539 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z3196,(R (R Z7290 u82 82) u116 116),Z3196,Z3196⟩,(R Z4434 u102 102)⟩,⟨⟨(R u20 Z986 20),(R (R Z5492 u106 106) u124 124),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2156,(R Z6791 u68 68),Z2156,Z2156⟩,⟨Z3463,Z7665,Z3463,Z3463⟩,(R Z4702 u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4906 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1298,(R Z5745 u124 124),Z1298,Z1298⟩,⟨(R u113 Z2738 113),(R (R Z6997 u98 98) u110 110),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3823⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1492,(R Z6103 u82 82),Z1492,Z1492⟩,⟨Z2988,(R (R Z7178 u82 82) u98 98),Z2988,Z2988⟩,(R Z4074 u76 76)⟩,⟨⟨(R u15 Z727 15),Z5335,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R Z6703 u116 116),Z1871,Z1871⟩,⟨(R u63 Z3234 63),Z7387,(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R Z4518 u102 102)⟩,⟨⟨Z1076,(R Z5540 u124 124),Z1076,Z1076⟩,⟨Z2356,(R (R (R Z6836 u68 68) u94 94) u116 116),Z2356,Z2356⟩,⟨Z3536,(R Z7710 u94 94),Z3536,Z3536⟩,(R (R (R Z4744 u72 72) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4951 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5808 u102 102) u120 120),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2778,(R Z7040 u82 82),Z2778,Z2778⟩,Z3863⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5088,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1510,(R Z6203 u82 82),Z1510,Z1510⟩,⟨(R u63 Z3037 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4140⟩,⟨⟨(R u15 Z763 15),(R (R Z5384 u102 102) u107 107),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1932,(R (R Z6738 u68 68) u98 98),Z1932,Z1932⟩,⟨(R u63 Z3269 63),(R Z7486 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R Z4604 u102 102)⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R (R Z5570 u106 106) u124 124),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u49 Z2524 49),(R (R Z6880 u68 68) u110 110),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3614,(R (R Z7756 u98 98) u116 116),Z3614,Z3614⟩,(R Z4786 u72 72)⟩⟩,⟨⟨⟨Z281,(R (R Z4977 u76 76) u124 124),Z281,Z281⟩,⟨Z1393,(R (R (R Z5850 u106 106) u120 120) u124 124),Z1393,Z1393⟩,⟨(R u127 Z2850 127),(R Z7096 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3886⟩,⟨⟨(R u15 Z621 15),(R Z5136 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6286,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z3151 127),(R (R Z7246 u82 82) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4342 u106 106)⟩,⟨⟨Z960,Z5418,Z960,Z960⟩,⟨Z2105,(R (R Z6763 u68 68) u82 82),Z2105,Z2105⟩,⟨Z3412,(R Z7629 u110 110),Z3412,Z3412⟩,(R Z4656 u106 106)⟩,⟨⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R Z5654 u102 102),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,⟨(R u49 Z2542 49),(R Z6911 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3661,Z7817,Z3661,Z3661⟩,(R (R Z4819 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4874 u72 72) u102 102) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1286,(R Z5724 u102 102),Z1286,Z1286⟩,⟨Z2658,Z6974,Z2658,Z2658⟩,Z3741⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5024 u76 76) u102 102),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 Z1414 20),Z6031,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2952 113),Z7151,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨Z693,(R Z5177 u106 106),Z693,Z693⟩,⟨(R Z1733 u36 36),(R (R Z6559 u98 98) u116 116),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z3200,(R Z7304 u116 116),Z3200,Z3200⟩,(R Z4462 u124 124)⟩,⟨⟨Z1025,Z5509,Z1025,Z1025⟩,⟨Z2303,(R Z6817 u68 68),Z2303,Z2303⟩,⟨Z3488,(R Z7683 u110 110),Z3488,Z3488⟩,(R Z4726 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4912 u76 76) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1302,(R Z5752 u124 124),Z1302,Z1302⟩,⟨(R u113 Z2745 113),(R Z7012 u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3829⟩,⟨⟨Z472,(R Z5050 u76 76),Z472,Z472⟩,⟨(R Z1496 u94 94),(R Z6135 u99 99),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z3009,(R Z7186 u82 82),Z3009,Z3009⟩,(R (R Z4092 u76 76) u103 103)⟩,⟨⟨(R u15 Z733 15),(R Z5349 u120 120),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1880,(R Z6715 u68 68),Z1880,Z1880⟩,⟨(R u63 Z3239 63),(R Z7396 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩,Z4536⟩,⟨⟨Z1084,(R (R Z5553 u102 102) u107 107),Z1084,Z1084⟩,⟨Z2366,(R (R Z6842 u68 68) u98 98),Z2366,Z2366⟩,⟨Z3553,(R Z7722 u94 94),Z3553,Z3553⟩,(R (R (R Z4749 u72 72) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4959 u76 76) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1364,(R (R Z5815 u102 102) u120 120),Z1364,Z1364⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7047 u82 82),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,Z3874⟩,⟨⟨(R u15 Z531 15),(R Z5107 u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1514,(R (R Z6223 u82 82) u116 116),Z1514,Z1514⟩,⟨(R Z3092 u44 44),(R Z7225 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4156 u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5390 u103 103) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1942,(R Z6746 u68 68),Z1942,Z1942⟩,⟨Z3318,(R (R Z7578 u94 94) u98 98),Z3318,Z3318⟩,(R (R Z4616 u102 102) u124 124)⟩,⟨⟨(R Z1154 u24 24),(R Z5579 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2528 113),Z6889,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3618,(R (R Z7765 u98 98) u110 110),Z3618,Z3618⟩,(R Z4794 u72 72)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4984 u76 76) u106 106),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1398,(R Z5955 u68 68),Z1398,Z1398⟩,⟨(R Z2880 u40 40),(R Z7108 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩,(R Z3990 u72 72)⟩,⟨⟨(R u79 Z646 79),(R Z5141 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6411 u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z3162 127),(R (R (R Z7253 u82 82) u98 98) u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4358 u120 120)⟩,⟨⟨(R Z965 u84 84),(R Z5441 u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z6768 u68 68) u94 94),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3432,(R Z7637 u94 94),Z3432,Z3432⟩,(R (R Z4668 u106 106) u124 124)⟩,⟨⟨Z1235,(R Z5661 u124 124),Z1235,Z1235⟩,⟨(R u49 Z2546 49),(R Z6916 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3683,(R Z7841 u116 116),Z3683,Z3683⟩,(R Z4825 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4850 u72 72) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1262,(R Z5679 u102 102),Z1262,Z1262⟩,⟨(R u49 Z2551 49),(R Z6935 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3703⟩,⟨⟨(R u15 Z305 15),(R Z5001 u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u20 Z1403 20),(R Z5979 u68 68),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7118 u94 94) u98 98),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,(R Z4008 u72 72)⟩,⟨⟨(R u79 Z658 79),(R (R Z5157 u102 102) u103 103),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1631 u24 24),(R Z6503 u94 94),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z3175,(R (R Z7269 u82 82) u116 116),Z3175,Z3175⟩,(R Z4385 u102 102)⟩,⟨⟨(R u20 Z973 20),(R (R Z5478 u102 102) u120 120),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2143,(R Z6777 u68 68),Z2143,Z2143⟩,⟨Z3451,(R Z7644 u98 98),Z3451,Z3451⟩,(R (R Z4682 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4888 u72 72) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1291,(R (R Z5730 u103 103) u124 124),Z1291,Z1291⟩,⟨(R u49 Z2712 49),(R Z6984 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3763⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5030 u76 76) u103 103) u107 107),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z6063 u98 98),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2965,(R Z7168 u110 110),Z2965,Z2965⟩,(R Z4048 u72 72)⟩,⟨⟨Z702,Z5327,Z702,Z702⟩,⟨Z1782,(R Z6615 u110 110),Z1782,Z1782⟩,⟨(R (R Z3224 u110 110) u128 128),(R Z7351 u94 94),(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩,(R Z4490 u107 107)⟩,⟨⟨Z1058,(R Z5523 u102 102),Z1058,Z1058⟩,⟨(R (R Z2343 u110 110) u111 111),(R (R Z6826 u68 68) u116 116),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨Z3512,(R (R Z7691 u94 94) u98 98),Z3512,Z3512⟩,(R (R Z4736 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4938 u76 76),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1307,(R (R Z5797 u102 102) u106 106),Z1307,Z1307⟩,⟨Z2767,(R (R Z7031 u110 110) u116 116),Z2767,Z2767⟩,Z3848⟩,⟨⟨Z491,Z5077,Z491,Z491⟩,⟨Z1503,(R Z6170 u82 82),Z1503,Z1503⟩,⟨(R Z3016 u106 106),(R Z7194 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4104 u76 76)⟩,⟨⟨(R u79 Z748 79),(R Z5364 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1918 u102 102) u103 103),(R (R Z6727 u68 68) u110 110),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u127 Z3256 127),(R (R Z7441 u94 94) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R (R Z4590 u102 102) u103 103)⟩,⟨⟨Z1095,(R (R Z5560 u103 103) u107 107),Z1095,Z1095⟩,⟨(R Z2371 u48 48),(R (R Z6859 u68 68) u110 110),(R Z2371 u48 48),(R Z2371 u48 48)⟩,⟨Z3578,(R Z7732 u94 94),Z3578,Z3578⟩,(R Z4757 u72 72)⟩⟩,⟨⟨⟨Z247,(R Z4966 u76 76),Z247,Z247⟩,⟨Z1375,(R (R Z5822 u103 103) u106 106),Z1375,Z1375⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z7058 u98 98),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩,Z3879⟩,⟨⟨Z586,(R Z5120 u106 106),Z586,Z586⟩,⟨Z1519,Z6246,Z1519,Z1519⟩,⟨(R Z3097 u44 44),(R (R Z7235 u82 82) u116 116),(R Z3097 u44 44),(R Z3097 u44 44)⟩,(R Z4182 u124 124)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5402 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1989,(R (R Z6752 u68 68) u82 82),Z1989,Z1989⟩,⟨Z3380,(R (R Z7593 u98 98) u110 110),Z3380,Z3380⟩,(R Z4632 u103 103)⟩,⟨⟨(R u88 Z1162 88),(R (R Z5617 u102 102) u103 103),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u113 Z2534 113),(R Z6901 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3637,(R (R (R Z7791 u99 99) u110 110) u116 116),Z3637,Z3637⟩,(R (R Z4806 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4856 u72 72) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1268,(R Z5707 u124 124),Z1268,Z1268⟩,⟨(R u49 Z2610 49),(R Z6942 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3722⟩,⟨⟨(R u79 Z340 79),(R Z5007 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1407,(R (R Z5991 u68 68) u98 98),Z1407,Z1407⟩,⟨(R u49 Z2927 49),(R Z7131 u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R Z4020 u72 72) u103 103)⟩,⟨⟨Z671,(R Z5164 u102 102),Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6523 u94 94) u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z3191,(R (R (R Z7287 u82 82) u110 110) u116 116),Z3191,Z3191⟩,Z4418⟩,⟨⟨(R u20 Z980 20),(R (R Z5486 u103 103) u124 124),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2153,(R (R Z6783 u68 68) u98 98),Z2153,Z2153⟩,⟨Z3456,(R Z7650 u98 98),Z3456,Z3456⟩,(R Z4692 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4902 u72 72) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1295,(R Z5737 u106 106),Z1295,Z1295⟩,⟨(R u113 Z2731 113),(R Z6990 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3810⟩,⟨⟨(R u65 Z446 65),(R (R Z5035 u76 76) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1470,(R Z6087 u110 110),Z1470,Z1470⟩,⟨Z2978,(R Z7175 u82 82),Z2978,Z2978⟩,(R Z4066 u76 76)⟩,⟨⟨(R (R (R Z721 u80 80) u94 94) u110 110),(R Z5332 u103 103),(R (R (R Z721 u80 80) u94 94) u110 110),(R (R (R Z721 u80 80) u94 94) u110 110)⟩,⟨(R Z1788 u36 36),(R (R Z6691 u110 110) u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R Z3229 u94 94) u110 110) u128 128),(R (R Z7359 u98 98) u116 116),(R (R (R Z3229 u94 94) u110 110) u128 128),(R (R (R Z3229 u94 94) u110 110) u128 128)⟩,(R Z4504 u120 120)⟩,⟨⟨Z1072,(R Z5534 u103 103),Z1072,Z1072⟩,⟨Z2353,(R (R (R Z6830 u68 68) u94 94) u99 99),Z2353,Z2353⟩,⟨Z3525,(R (R Z7696 u94 94) u98 98),Z3525,Z3525⟩,(R (R Z4740 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4947 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1324,(R (R (R Z5804 u102 102) u107 107) u120 120),Z1324,Z1324⟩,⟨Z2775,Z7036,Z2775,Z2775⟩,Z3860⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5085 u120 120),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1507,(R (R Z6194 u82 82) u98 98),Z1507,Z1507⟩,⟨(R u63 Z3024 63),(R Z7200 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4130⟩,⟨⟨(R u15 Z759 15),Z5372,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1929,(R Z6732 u68 68),Z1929,Z1929⟩,⟨(R u63 Z3265 63),(R Z7451 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R Z4598 u102 102) u107 107)⟩,⟨⟨(R u88 Z1106 88),(R (R Z5566 u106 106) u107 107),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u49 Z2510 49),(R Z6873 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3602,(R Z7746 u98 98),Z3602,Z3602⟩,(R (R Z4766 u72 72) u124 124)⟩⟩,⟨⟨⟨Z267,(R (R Z4972 u76 76) u106 106),Z267,Z267⟩,⟨Z1389,(R (R Z5842 u106 106) u107 107),Z1389,Z1389⟩,⟨(R u63 Z2815 63),Z7070,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3883⟩,⟨⟨(R Z590 u44 44),(R Z5129 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6270,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z3127 63),(R (R Z7240 u82 82) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4314⟩,⟨⟨Z917,(R (R Z5415 u120 120) u124 124),Z917,Z917⟩,⟨Z2086,(R (R (R Z6760 u68 68) u82 82) u110 110),Z2086,Z2086⟩,⟨Z3395,Z7621,Z3395,Z3395⟩,(R Z4646 u103 103)⟩,⟨⟨(R u88 Z1210 88),(R Z5624 u102 102),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨(R u113 Z2538 113),(R (R Z6906 u82 82) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3644,(R Z7813 u110 110),Z3644,Z3644⟩,(R Z4812 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4870 u72 72) u102 102) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1282,(R Z5720 u102 102),Z1282,Z1282⟩,⟨Z2652,(R Z6960 u94 94),Z2652,Z2652⟩,Z3737⟩,⟨⟨(R Z375 u40 40),(R (R (R Z5021 u76 76) u102 102) u103 103),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u20 Z1411 20),(R (R Z6019 u68 68) u116 116),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2943 113),(R Z7136 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4028 u72 72) u107 107)⟩,⟨⟨Z690,(R Z5173 u106 106),Z690,Z690⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6547 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z3197,(R (R Z7291 u82 82) u116 116),Z3197,Z3197⟩,(R Z4444 u106 106)⟩,⟨⟨(R u20 Z990 20),(R (R Z5506 u120 120) u124 124),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z2212 u44 44),(R (R Z6807 u68 68) u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3464,(R Z7674 u110 110),Z3464,Z3464⟩,(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4907 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1299,Z5746,Z1299,Z1299⟩,⟨(R u113 Z2739 113),(R (R Z6998 u98 98) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3826⟩,⟨⟨(R u65 Z452 65),(R (R Z5041 u76 76) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1493,Z6106,Z1493,Z1493⟩,⟨Z2990,(R Z7180 u82 82),Z2990,Z2990⟩,(R Z4080 u76 76)⟩,⟨⟨(R u15 Z728 15),(R Z5337 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,(R Z6707 u116 116),Z1873,Z1873⟩,⟨(R u63 Z3236 63),(R (R Z7392 u110 110) u116 116),(R u63 Z3236 63),(R u63 Z3236 63)⟩,(R Z4520 u102 102)⟩,⟨⟨Z1081,Z5541,Z1081,Z1081⟩,⟨Z2357,(R (R Z6837 u68 68) u94 94),Z2357,Z2357⟩,⟨Z3540,(R Z7711 u94 94),Z3540,Z3540⟩,(R (R (R Z4745 u72 72) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4952 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5809 u102 102) u124 124),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2779,(R Z7041 u82 82),Z2779,Z2779⟩,Z3864⟩,⟨⟨Z512,(R Z5095 u106 106),Z512,Z512⟩,⟨Z1511,(R Z6211 u82 82),Z1511,Z1511⟩,⟨(R u127 Z3057 127),(R (R Z7217 u82 82) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4142⟩,⟨⟨(R u15 Z764 15),(R Z5385 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1933,(R Z6742 u68 68),Z1933,Z1933⟩,⟨(R u63 Z3271 63),(R Z7567 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R (R Z4610 u102 102) u120 120)⟩,⟨⟨Z1129,(R Z5571 u106 106),Z1129,Z1129⟩,⟨(R u113 Z2525 113),(R (R Z6881 u68 68) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3615,(R Z7758 u98 98),Z3615,Z3615⟩,(R (R Z4790 u72 72) u102 102)⟩⟩,⟨⟨⟨Z290,(R Z4978 u76 76),Z290,Z290⟩,⟨Z1394,(R (R Z5851 u106 106) u120 120),Z1394,Z1394⟩,⟨(R (R Z2855 u103 103) u120 120),(R Z7104 u116 116),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,(R Z3894 u72 72)⟩,⟨⟨(R u15 Z622 15),Z5137,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6290,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z3152 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4344 u106 106)⟩,⟨⟨Z961,(R Z5424 u106 106),Z961,Z961⟩,⟨Z2108,(R Z6764 u68 68),Z2108,Z2108⟩,⟨Z3413,(R Z7631 u116 116),Z3413,Z3413⟩,(R (R Z4661 u106 106) u120 120)⟩,⟨⟨(R (R u88 (R Z1232 u72 72) 88) u120 120),(R Z5655 u103 103),(R (R u88 (R Z1232 u72 72) 88) u120 120),(R (R u88 (R Z1232 u72 72) 88) u120 120)⟩,⟨(R u49 Z2543 49),(R (R Z6913 u82 82) u110 110),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3677,(R (R Z7837 u110 110) u116 116),Z3677,Z3677⟩,(R (R Z4820 u72 72) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4875 u72 72) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1287,(R (R Z5725 u103 103) u106 106),Z1287,Z1287⟩,⟨(R u20 Z2662 20),(R Z6978 u110 110),(R u20 Z2662 20),(R u20 Z2662 20)⟩,Z3745⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z5026 u76 76) u102 102) u120 120),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1421,(R Z6035 u82 82),Z1421,Z1421⟩,⟨(R u113 Z2953 113),(R Z7159 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4040 u72 72) u120 120)⟩,⟨⟨Z694,(R (R Z5180 u107 107) u120 120),Z694,Z694⟩,⟨(R Z1734 u36 36),(R Z6563 u98 98),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z3201,(R Z7329 u116 116),Z3201,Z3201⟩,Z4466⟩,⟨⟨Z1046,Z5510,Z1046,Z1046⟩,⟨Z2304,(R (R Z6818 u68 68) u94 94),Z2304,Z2304⟩,⟨Z3491,(R Z7684 u110 110),Z3491,Z3491⟩,(R Z4728 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4914 u76 76) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1303,(R (R (R Z5789 u102 102) u103 103) u106 106),Z1303,Z1303⟩,⟨Z2750,Z7014,Z2750,Z2750⟩,Z3830⟩,⟨⟨Z475,(R (R (R Z5054 u76 76) u120 120) u124 124),Z475,Z475⟩,⟨(R Z1497 u94 94),Z6139,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7187 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u15 Z734 15),(R Z5350 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1892,(R Z6719 u68 68),Z1892,Z1892⟩,⟨(R u63 Z3241 63),(R Z7423 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R Z4542 u120 120)⟩,⟨⟨Z1085,(R (R Z5556 u102 102) u120 120),Z1085,Z1085⟩,⟨Z2367,(R (R (R Z6844 u68 68) u98 98) u110 110),Z2367,Z2367⟩,⟨Z3557,(R (R (R Z7727 u94 94) u110 110) u116 116),Z3557,Z3557⟩,(R (R Z4750 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4961 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1366,(R (R Z5816 u102 102) u124 124),Z1366,Z1366⟩,⟨(R Z2801 u120 120),(R (R Z7049 u82 82) u110 110),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3875⟩,⟨⟨(R u79 Z550 79),(R Z5108 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1515,(R Z6227 u82 82),Z1515,Z1515⟩,⟨Z3093,(R Z7226 u82 82),Z3093,Z3093⟩,(R Z4158 u103 103)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5392 u103 103),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1943,(R Z6747 u68 68),Z1943,Z1943⟩,⟨Z3320,(R Z7580 u94 94),Z3320,Z3320⟩,(R Z4618 u102 102)⟩,⟨⟨(R u88 Z1156 88),(R (R Z5584 u120 120) u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u113 Z2529 113),(R Z6891 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3619,(R (R Z7766 u98 98) u116 116),Z3619,Z3619⟩,(R (R Z4797 u72 72) u124 124)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u102 102),(R (R Z4989 u76 76) u124 124),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u20 Z1399 20),(R Z5959 u68 68),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2881 u24 24),Z7112,(R Z2881 u24 24),(R Z2881 u24 24)⟩,(R Z3994 u72 72)⟩,⟨⟨(R u79 Z647 79),Z5143,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1606,(R Z6435 u110 110),Z1606,Z1606⟩,⟨(R u127 Z3163 127),(R (R (R Z7254 u82 82) u98 98) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4362 u124 124)⟩,⟨⟨(R Z966 u84 84),Z5442,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z6769 u68 68) u98 98),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3433,(R (R Z7639 u94 94) u110 110),Z3433,Z3433⟩,(R Z4670 u106 106)⟩,⟨⟨Z1256,Z5662,Z1256,Z1256⟩,⟨(R u49 Z2547 49),Z6917,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3686,Z7842,Z3686,Z3686⟩,(R (R Z4829 u72 72) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19132 ok19132)
