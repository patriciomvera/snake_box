import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s27916 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 9002956961756329164850) (lf 57349)) (node (lf 1237135) (lf 1134986279256752144) (lf 1237135) (lf 1237135)) (node (lf 50033081294923) (lf 117654187327560) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943791) (lf 7453115184498247565320) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268778631) (lf 1116999919636250640) (lf 9003074078436385194076) (lf 10268778631)) (node (lf 3154468875) (lf 85768349843484) (lf 3154468875) (lf 3154468875)) (node (lf 51132995510293) (lf 945830694914506760) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130803) (lf 6272631652368769122316) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805715085) (lf 131954482479156) (lf 10805715085) (lf 10805715085)) (node (lf 64324987412501) (lf 1135002771931267118) (lf 64324987412501) (lf 64324987412501)) (node (lf 105181121531399715726983244) (lf 891817740586237988) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 909407) (lf 8117306064141126238228) (lf 909407) (lf 909407))) (node (node (lf 101715094462613) (lf 1080977173353726030) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959857181) (lf 9298023804341949300790) (lf 3959857181) (lf 3959857181)) (node (lf 1892455) (lf 990896933730746424) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 8560172045895129923620) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3309923) (lf 8707773031077955321912) (lf 1597579)) (node (lf 12953329821) (lf 864774695634239512) (lf 12953329821) (lf 12953329821)) (node (lf 59928551710789) (lf 981902372551442508) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974511) (lf 7305649318299359805448) (lf 1974511) (lf 1974511))) (node (node (lf 13624369291) (lf 89620667072540) (lf 13624369291) (lf 13624369291)) (node (lf 892941) (lf 864776896805077020) (lf 892941) (lf 892941)) (node (lf 16711868569) (lf 801717705861644300) (lf 16711868569) (lf 16711868569)) (node (lf 136905775554745) (lf 7231889365801174908940) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12013723795) (lf 102265520750650) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1116994970222805044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1585337444088922204) (lf 801731999512805414) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 8658067577) (lf 7453313349478921994260) (lf 8658067577) (lf 8658067577))) (node (node (lf 6107389979) (lf 1135026965952036954) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 864793388674187322) (lf 532543) (lf 532543)) (node (lf 66528037642313) (lf 1044942872669577284) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326259) (lf 6789167522324991524902) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10000343173) (lf 3342709) (lf 8707773037675025088580) (lf 10000343173)) (node (lf 56628540203047) (lf 864774696171208728) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714439) (lf 131948912312404) (lf 16040714439) (lf 16040714439)) (node (lf 16577896691) (lf 7231952413996934955016) (lf 16577896691) (lf 16577896691))) (node (node (lf 85771370446980) (lf 1135014318951071772) (lf 85771370446980) (lf 85771370446980)) (node (lf 12953444497) (lf 1080949679992766492) (lf 12953444497) (lf 12953444497)) (node (lf 121510733439131) (lf 1098983321835044876) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332411) (lf 8560117989505461846028) (lf 8255332411) (lf 8255332411))) (node (node (lf 83418980840616371656237060) (lf 107215269298240) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279136281) (lf 5637767220) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925351) (lf 828755794152849450) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 8560199058696801173524) (lf 3187075) (lf 3187075))) (node (node (lf 85837127537679366701088780) (lf 702640711539064848) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630403) (lf 1116998268757803072) (lf 1630403) (lf 1630403)) (node (lf 16040960235) (lf 945866978798223434) (lf 16040960235) (lf 16040960235)) (node (lf 3227975) (lf 7231925411090868355114) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 878287698908119056) (lf 8117513259410799607882) (lf 13355786375)) (node (lf 12416508041) (lf 1116976278525345816) (lf 12416508041) (lf 12416508041)) (node (lf 102158438002440724053245970) (lf 666607518017028104) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582258228) (lf 8707809033486695284744) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 7600842263877932630150) (lf 1135014320159031342) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 92487031319405306755432466) (lf 7084369475098456277038) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332555816989) (lf 909808494965243924) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 9002920912068589207564) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429659287) (lf 138551552344136) (lf 14429659287) (lf 14429659287)) (node (lf 3959840811) (lf 1080983764853276724) (lf 3959840811) (lf 3959840811)) (node (lf 7315693637) (lf 882803389875388466) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 7231889378995314442276) (lf 3490065) (lf 3490065))) (node (node (lf 778273) (lf 864770298124697616) (lf 778273) (lf 778273)) (node (lf 98531217821735768226848834) (lf 1116998268757999680) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 139104396091627) (lf 1044956066809110620) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162451) (lf 8707854088174666743850) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155659) (lf 3293533) (lf 9003074055346641010738) (lf 155659)) (node (lf 2214830105) (lf 702645109854011416) (lf 2214830105) (lf 2214830105)) (node (lf 99740291233317385855918146) (lf 138546787385416) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1974385) (lf 9002641686692668473352) (lf 1974385) (lf 1974385))) (node (node (lf 684626317392527492) (lf 878297595049787416) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053937981793255562) (lf 7084369465202851627036) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544200348022960848916) (lf 1062954524547579912) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880279) (lf 7305649320498383061004) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187977) (lf 878304194132918326) (lf 1187977) (lf 1187977)) (node (lf 31339638464533) (lf 100060390408244) (lf 31339638464533) (lf 31339638464533)) (node (lf 16913244378) (lf 945860936114782244) (lf 16913244378) (lf 16913244378)) (node (lf 2105583) (lf 6789149498030877360148) (lf 2105583) (lf 2105583))) (node (node (lf 88520954912905) (lf 10939531348) (lf 88520954912905) (lf 88520954912905)) (node (lf 8389091357) (lf 100061195894838) (lf 8389091357) (lf 8389091357)) (node (lf 16040927463) (lf 1062954527768805432) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 8707755005684329529380) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1089541) (lf 3309929) (lf 8560280143281303289912) (lf 1089541)) (node (lf 864779649611399312) (lf 83569326587928) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 59928551710733) (lf 131948912312396) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248952557) (lf 6272640657369000624136) (lf 17248952557) (lf 17248952557))) (node (node (lf 42333143932939) (lf 878304192388087836) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142328850567594852366) (lf 85767007830044) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16644751512) (lf 882782499154460684) (lf 16644751512) (lf 16644751512)) (node (lf 141303956283625) (lf 8560054939110678544396) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161436819) (lf 981891933633462330) (lf 14161436819) (lf 14161436819)) (node (lf 135801968418967) (lf 105558753935412) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585337444088922144) (lf 891817740720455718) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658034785) (lf 8707691946493453205524) (lf 8658034785) (lf 8658034785))) (node (node (lf 14698127515) (lf 1117024662070427760) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 102259682246714) (lf 1581247) (lf 1581247)) (node (lf 13282196222757368004680) (lf 1098986069003329604) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473729) (lf 7231925408891845099558) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 8560280149878373056580) (lf 13221601413)) (node (lf 11745419399) (lf 8855301930079440338968) (lf 11745419399) (lf 11745419399)) (node (lf 8781650092016033906830) (lf 981902372954128470) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 8707691939896383438856) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 837765199141748782) (lf 5301739535) (lf 5301739535)) (node (lf 1974417) (lf 1116978477548699676) (lf 1974417) (lf 1974417)) (node (lf 120410684874907) (lf 860278798225293332) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 7453367388276404027404) (lf 16980599003) (lf 16980599003))) (node (node (lf 702645114753925252) (lf 1080969474624847936) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524816023577) (lf 136347495530548) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 891817740988891178) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 8707809040083765051412) (lf 3318163) (lf 3318163))) (node (node (lf 88521223348365) (lf 9297861653864642740240) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734412161093) (lf 105559559340096) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943819) (lf 1044946171204460618) (lf 16040943819) (lf 16040943819)) (node (lf 3162443) (lf 7453313361573549899818) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 878301992559493136) (lf 8560280153176907939914) (lf 13355901063)) (node (lf 1351817) (lf 1134990677303361560) (lf 1351817) (lf 1351817)) (node (lf 1089990970954113218) (lf 747672311309844488) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 139104933028083) (lf 8707908112678497615880) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035172900632860393480) (lf 107214866432052) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1089971177395601554) (lf 7084387489496965791790) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398229021) (lf 1044940126843371540) (lf 51133398229021) (lf 51133398229021)) (node (lf 139104664527069) (lf 8560280119092047478796) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429642887) (lf 117660831105100) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 136347495694388) (lf 138001260109979) (lf 138001260109979)) (node (lf 6778560549) (lf 909824987639660594) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 8560054952304818077732) (lf 3277077) (lf 3277077))) (node (node (lf 516119) (lf 9150449830861283524624) (lf 516119) (lf 516119)) (node (lf 98531217821735768159698950) (lf 9298276011418640646208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957302051044) (lf 1062977068226936936) (lf 131957302051044) (lf 131957302051044)) (node (lf 3293523) (lf 7305793456577180106802) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 8117450199120411656248) (lf 1204357)) (node (lf 2214797329) (lf 9150287705672744402968) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 981897974504865868) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792662171752) (lf 7231790284410349322248) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5033517067) (lf 878304192119652376) (lf 5033517067) (lf 5033517067)) (node (lf 2885984269) (lf 837755297698627612) (lf 2885984269) (lf 2885984269)) (node (lf 12618104422856248573974) (lf 860268902083624972) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577650871) (lf 8560027917512914272268) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 107214598209590) (lf 3422724115) (lf 3422724115)) (node (lf 7852171301) (lf 100062001020980) (lf 7852171301) (lf 7852171301)) (node (lf 16913244316) (lf 1044940127917113380) (lf 16913244316) (lf 16913244316)) (node (lf 2056431) (lf 6789167512429386874900) (lf 2056431) (lf 2056431))) (node (node (lf 12416393365) (lf 138551552344148) (lf 12416393365) (lf 12416393365)) (node (lf 532509) (lf 1116992771199762486) (lf 532509) (lf 532509)) (node (lf 16040911047) (lf 891820491177246788) (lf 16040911047) (lf 16040911047)) (node (lf 3326247) (lf 8707773020082839044132) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3441009) (lf 9003056044246666379320) (lf 4630585349)) (node (lf 1351843) (lf 7084369463003828371480) (lf 1351843) (lf 1351843)) (node (lf 59929625468941) (lf 963883575726997582) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974505) (lf 7305676339897124077576) (lf 1974505) (lf 1974505))) (node (node (lf 5167620109) (lf 927848736091652124) (lf 5167620109) (lf 5167620109)) (node (lf 11745452175) (lf 85767544733724) (lf 11745452175) (lf 11745452175)) (node (lf 51133398278219) (lf 909804096918732812) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712114361) (lf 7231925394598193938444) (lf 16712114361) (lf 16712114361))) (node (node (lf 46731190542357) (lf 1116994973108994106) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 1080969471201902644) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942183) (lf 990896932522786854) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 7748515297854340235284) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698111115) (lf 1135043458626453624) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 1135009369000869946) (lf 1581121) (lf 1581121)) (node (lf 16712016101) (lf 945864779774967878) (lf 16712016101) (lf 16712016101)) (node (lf 3178821) (lf 9002839861568947552294) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 9003056050843736145988) (lf 7231862348606289805445)) (node (lf 15503515783) (lf 1080947480969412632) (lf 15503515783) (lf 15503515783)) (node (lf 16107815056) (lf 105012756471820) (lf 16107815056) (lf 16107815056)) (node (lf 16309182643) (lf 8707745983091911983112) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 107214061273134) (lf 9731956871) (lf 9731956871)) (node (lf 32439284441139) (lf 864786790262145070) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191345281055680184474) (lf 801722103908155412) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846119099) (lf 9002893890470824935436) (lf 16846119099) (lf 16846119099))) (node (node (lf 85772108734596) (lf 13086851144) (lf 85772108734596) (lf 85772108734596)) (node (lf 16711622839) (lf 1135020364117164084) (lf 16711622839) (lf 16711622839)) (node (lf 1990819) (lf 990896932791222314) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 9003001981259928535060) (lf 3211529) (lf 3211529))) (node (node (lf 720662262378037388) (lf 864770297587728400) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15302435010) (lf 981890277923520576) (lf 15302435010) (lf 15302435010)) (node (lf 15772246187) (lf 1098989367538212938) (lf 15772246187) (lf 15772246187)) (node (lf 3293515) (lf 7305793452179133595690) (lf 3293515) (lf 3293515)))) (node (node (node (lf 40133852209159) (lf 107212047974416) (lf 9003056054142271029322) (lf 40133852209159)) (node (lf 15637717129) (lf 783712102170083356) (lf 15637717129) (lf 15637717129)) (node (lf 8929206034056095482002) (lf 828737104602660872) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 138555110105330) (lf 6272559594774731063308) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1224996691971768328) (lf 13086818356) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339638579237) (lf 864786791604420654) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332555767837) (lf 1098983322371915796) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606910172) (lf 9003056020057410568204) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13745439023113) (lf 13087014988) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998078618) (lf 1135043453861691444) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638241445) (lf 1062954527366152242) (lf 15638241445) (lf 15638241445)) (node (lf 3473689) (lf 7231925407792333471780) (lf 3473689) (lf 3473689))) (node (node (lf 1319067) (lf 1080943082922901520) (lf 1319067) (lf 1319067)) (node (lf 963883583311200390) (lf 136347495530568) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 1099008064269221996) (lf 1957999) (lf 1957999)) (node (lf 3408215) (lf 8707746006181656166450) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 7748524324844804292664) (lf 1204359)) (node (lf 6509830161) (lf 783709903683698712) (lf 6509830161) (lf 6509830161)) (node (lf 981897982089117834) (lf 6443139148) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192107241) (lf 9002677715489687502856) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13624254603) (lf 1080971123154092056) (lf 13624254603) (lf 13624254603)) (node (lf 7315218445) (lf 864776895462899740) (lf 7315218445) (lf 7315218445)) (node (lf 16577650887) (lf 860278797688422412) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515448) (lf 6789149493632830849036) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10134659219) (lf 1135014320695902262) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 864793387331960884) (lf 31339772796967) (lf 31339772796967)) (node (lf 778319) (lf 1098983323445657636) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 7748434233061047418900) (lf 2023615) (lf 2023615))) (node (node (lf 6789122479188201341064) (lf 119859854442586) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1024053) (lf 9150666024534118629430) (lf 1024053) (lf 1024053)) (node (lf 15503777959) (lf 945863686705791044) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 8707854084876131860516) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2483200005) (lf 3539313) (lf 9002902928456405270596) (lf 2483200005)) (node (lf 1351717) (lf 8855256894083166552088) (lf 1351717) (lf 1351717)) (node (lf 12322920488879339913230) (lf 981902372551442516) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852679219) (lf 7453286321284087955464) (lf 7852679219) (lf 7852679219))) (node (node (lf 702640716170477700) (lf 107212853477404) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8781505959233624260750) (lf 1116978477548535836) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357961242) (lf 1044940126306500620) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360888) (lf 7305739392490930634764) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 83418980732527781374738436) (lf 107215269199936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772813337) (lf 5637734452) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925349) (lf 1062954526560845862) (lf 1925349) (lf 1925349)) (node (lf 17249018097) (lf 9002893894868871446548) (lf 17249018097) (lf 17249018097))) (node (node (lf 1946329101) (lf 684626313834856464) (lf 1946329101) (lf 1946329101)) (node (lf 581699) (lf 105558217130048) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 1062958376529264710) (lf 7315742795) (lf 7315742795)) (node (lf 3293509) (lf 8707755006783841157158) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 8707854103567829532742) (lf 4765048839)) (node (lf 15637733541) (lf 1116976278525280280) (lf 15637733541) (lf 15637733541)) (node (lf 1728595) (lf 127556167467103) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 9002902895471056437256) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892706443) (lf 107214061436974) (lf 13892706443) (lf 13892706443)) (node (lf 63225878437907) (lf 95663954493486) (lf 63225878437907) (lf 63225878437907)) (node (lf 1810525) (lf 882810540257738772) (lf 1810525) (lf 1810525)) (node (lf 8389566557) (lf 7748542315054057996300) (lf 8389566557) (lf 8389566557))) (node (node (lf 5838921751) (lf 10939531336) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184537) (lf 138546787287092) (lf 136902151184537) (lf 136902151184537)) (node (lf 7852597349) (lf 1098983323848310826) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 6272640672762163413028) (lf 3375377) (lf 3375377))) (node (node (lf 990878240020267148) (lf 1116971880478572560) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 1135012667535818816) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 1062964973599031378) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408207) (lf 8707755008982864412714) (lf 3408207) (lf 3408207)))) (node (node (node (lf 9740205143286557491204) (lf 963877532305375248) (lf 8707908153360427843666) (lf 9740205143286557491204)) (node (lf 15637880969) (lf 864776894657495068) (lf 15637880969) (lf 15637880969)) (node (lf 64327135158341) (lf 891787499385962504) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 8559955859918876213260) (lf 2023543) (lf 2023543))) (node (node (lf 1187983) (lf 117660831105076) (lf 1187983) (lf 1187983)) (node (lf 3557187605) (lf 1135002771931103278) (lf 3557187605) (lf 3557187605)) (node (lf 68725718556749) (lf 860285396368900132) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056863) (lf 6789140490831622602772) (lf 1056863) (lf 1056863))) (node (node (lf 10330320810210796666888) (lf 113262784577614) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 532539) (lf 864791189650931766) (lf 532539) (lf 532539)) (node (lf 16443547845) (lf 891817741928415288) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 9002839860469435924516) (lf 3359007) (lf 3359007))) (node (node (lf 1269911) (lf 1134986279256686608) (lf 1269911) (lf 1269911)) (node (lf 40136939708425) (lf 6443139144) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194347) (lf 6272523563778688778248) (lf 16175194347) (lf 16175194347)) (node (lf 3391835) (lf 8117459203021131530290) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90117) (lf 3195229) (lf 8560280139982768406578) (lf 90117)) (node (lf 1564823) (lf 981863890047156240) (lf 1564823) (lf 1564823)) (node (lf 58829174317131) (lf 119853210615880) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911055) (lf 8117197971152999383048) (lf 16040911055) (lf 16040911055))) (node (node (lf 84122371432581) (lf 1134996725959720976) (lf 9003074085033454960744) (lf 84122371432581)) (node (lf 129204361715851) (lf 1080949679992504348) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327672045589) (lf 990866691188293640) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130791) (lf 6567779557548658819084) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 138549404860468) (lf 10805715085) (lf 10805715085)) (node (lf 3825639461) (lf 9298276001523035996206) (lf 3825639461) (lf 3825639461)) (node (lf 105181121531399715726983196) (lf 891802892548751396) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 115457138689183988937637950) (lf 8560027921910960783380) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268893333) (lf 1117005970372755534) (lf 10268893333) (lf 10268893333)) (node (lf 8389091381) (lf 100062001168438) (lf 8389091381) (lf 8389091381)) (node (lf 7047274567) (lf 990893079467360312) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 8707745998485074772004) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3342691) (lf 8117513249515194957880) (lf 1335443)) (node (lf 10805780625) (lf 83567715975192) (lf 10805780625) (lf 10805780625)) (node (lf 42336231399437) (lf 117654187327564) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419347177) (lf 8560027915313891016712) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624500363) (lf 107212853116956) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 8855301932278463594524) (lf 1433647) (lf 1433647)) (node (lf 2031830) (lf 860288693293219852) (lf 2031830) (lf 2031830)) (node (lf 16712130793) (lf 7305676342096147333132) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161207443) (lf 107214866579514) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 1135009369000722484) (lf 101717107957927) (lf 101717107957927)) (node (lf 1585320401457348640) (lf 860288695038050342) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067569) (lf 7748461254658811691028) (lf 8658067569) (lf 8658067569))) (node (node (lf 10537361555) (lf 131954482479200) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 864793389479493690) (lf 516155) (lf 516155)) (node (lf 108807751488355205487820872) (lf 1062957277017636932) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424567) (lf 7231889380094826070054) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 9002920942854914785348) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 864774696439644184) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13893165199) (lf 138546787385428) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 7305739390291907379208) (lf 16846332147) (lf 16846332147))) (node (node (lf 85771571798148) (lf 95668450787374) (lf 85771571798148) (lf 85771571798148)) (node (lf 16174669969) (lf 1134992876326518812) (lf 16174669969) (lf 16174669969)) (node (lf 138003542139083) (lf 1098955282677751820) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 8707691942095406694412) (lf 8255135803) (lf 8255135803))) (node (node (lf 86321931657363) (lf 963877535526600768) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953542169) (lf 119852807847988) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990887) (lf 860288695306485802) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 8707773011286746021908) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 702640711807500304) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663171) (lf 1135012667535720512) (lf 1663171) (lf 1663171)) (node (lf 16846266603) (lf 990902975072010314) (lf 16846266603) (lf 16846266603)) (node (lf 3260743) (lf 7305712387385840779306) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 878297594512916496) (lf 8560235117180634153034) (lf 11208351879)) (node (lf 15637880999) (lf 1134990677303263256) (lf 15637880999) (lf 15637880999)) (node (lf 102158438020455122562727954) (lf 860277697908342792) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434528969722038816768052) (lf 8560280116893024223240) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1187857) (lf 100066497314868) (lf 1187857) (lf 1187857)) (node (lf 133603213631667) (lf 819750795330633774) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133398294605) (lf 945860935041040404) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224719085) (lf 8117513225325939146764) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159251) (lf 113262784528460) (lf 12282159251) (lf 12282159251)) (node (lf 32439015923739) (lf 1117012562409111604) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693605) (lf 1004410480989077554) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 7305676355290286866468) (lf 3522833) (lf 3522833))) (node (node (lf 221207) (lf 864770298393133072) (lf 221207) (lf 221207)) (node (lf 98530627489893313900199942) (lf 1135012667535917120) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139104396091621) (lf 1062970471157170268) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195219) (lf 8707908131370195288106) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 7305793459875714990136) (lf 77978150488493595035746308)) (node (lf 2214830097) (lf 702645110390882328) (lf 2214830097) (lf 2214830097)) (node (lf 99739700883462732043010058) (lf 1117024657037197384) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856946281) (lf 6051198663690790535176) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885787659) (lf 89620398637080) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578863022218) (lf 819740899189112860) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12544308438262509764628) (lf 1062924286098661384) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880247) (lf 7453223273088327909388) (lf 16577880247) (lf 16577880247))) (node (node (lf 1319057) (lf 107214598111286) (lf 1319057) (lf 1319057)) (node (lf 64325255864357) (lf 100060658843700) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832844956) (lf 945846088077295652) (lf 14832844956) (lf 14832844956)) (node (lf 2105567) (lf 7231871355800711905300) (lf 2105567) (lf 2105567))) (node (node (lf 101715631349909) (lf 13087014996) (lf 101715631349909) (lf 101715631349909)) (node (lf 532533) (lf 100062001201206) (lf 532533) (lf 532533)) (node (lf 16577798375) (lf 1062950674377728056) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 9002902910864219226148) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3342697) (lf 8707854095871248138296) (lf 872488965)) (node (lf 303139) (lf 1080947480969248792) (lf 303139) (lf 303139)) (node (lf 59929625468997) (lf 136347495694412) (lf 59929625468997) (lf 59929625468997)) (node (lf 17248952557) (lf 6567806576947399835656) (lf 17248952557) (lf 17248952557))) (node (node (lf 1946296333) (lf 864780749122306076) (lf 1946296333) (lf 1946296333)) (node (lf 11142328850567594819598) (lf 85768350007324) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16644751512) (lf 891817738975625228) (lf 16644751512) (lf 16644751512)) (node (lf 17249018101) (lf 8707628891700623392780) (lf 17249018101) (lf 17249018101))) (node (node (lf 1220629) (lf 107214866743354) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 963875879145439284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 843877) (lf 909818390569893926) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 9002839851673342902292) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550627475) (lf 1135039058432458864) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 1080966172667084858) (lf 1564859) (lf 1564859)) (node (lf 136905372803303) (lf 909835989198389318) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506497) (lf 9002812839971183280166) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 8707854102468317904964) (lf 11074183301)) (node (lf 15503581351) (lf 9150449835259330035736) (lf 15503581351) (lf 15503581351)) (node (lf 16174932113) (lf 1080983764853325914) (lf 16174932113) (lf 16174932113)) (node (lf 16577880243) (lf 9002839845076273135624) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239499) (lf 878304193596047406) (lf 3154239499) (lf 3154239499)) (node (lf 16174817425) (lf 1134992876326617116) (lf 16174817425) (lf 16174817425)) (node (lf 138003407855771) (lf 747678908379611156) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 8117450174931155845132) (lf 16980598971) (lf 16980598971))) (node (node (lf 85772108734610) (lf 1080971125838446656) (lf 85772108734610) (lf 85772108734610)) (node (lf 12953526455) (lf 138546787221556) (lf 12953526455) (lf 12953526455)) (node (lf 1925315) (lf 909820589593149482) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 9002956945263654748180) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682645) (lf 9297942718657935556624) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681079912863791333380) (lf 1080969471202000960) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040943787) (lf 1062960575552520266) (lf 16040943787) (lf 16040943787)) (node (lf 3195211) (lf 8117396148228301717546) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 837759150552727568) (lf 8707854105766852788298) (lf 13356032135)) (node (lf 1908901) (lf 9150666008041444212760) (lf 1908901) (lf 1908901)) (node (lf 981902380672499858) (lf 860280996443275272) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104933028069) (lf 9003056017858387312648) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224988445433233416) (lf 105564055535668) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1089973376418857106) (lf 864786790799114286) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725718605853) (lf 1044916484390510612) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 8707854071681992327180) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14429905047) (lf 119859854393420) (lf 14429905047) (lf 14429905047)) (node (lf 138001260044443) (lf 138546787385396) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906709733) (lf 990889780932476978) (lf 15906709733) (lf 15906709733)) (node (lf 3293461) (lf 8707628904894762926116) (lf 3293461) (lf 3293461))) (node (node (lf 778263) (lf 9298023783451228373008) (lf 778263) (lf 778263)) (node (lf 127008023109831) (lf 113254932774984) (lf 127008023109831) (lf 127008023109831)) (node (lf 138554573168874) (lf 1062977062656868447) (lf 138554573168874) (lf 138554573168874)) (node (lf 3342675) (lf 7453367409167124955186) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 8560172056890246201400) (lf 1335429)) (node (lf 4362346521) (lf 783709901536215064) (lf 4362346521) (lf 4362346521)) (node (lf 129207314800843) (lf 113256140750924) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723052) (lf 7305577260705321746440) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9597722763) (lf 89620398833688) (lf 9597722763) (lf 9597722763)) (node (lf 7315218469) (lf 837755299040804892) (lf 7315218469) (lf 7315218469)) (node (lf 14430134471) (lf 666609717040283660) (lf 14430134471) (lf 14430134471)) (node (lf 2039929) (lf 8707601870102859120652) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 107214598307894) (lf 5570207763) (lf 5570207763)) (node (lf 7852171285) (lf 1080963973643681844) (lf 7852171285) (lf 7852171285)) (node (lf 794719) (lf 1044925280483532836) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 8707628896098669903892) (lf 2056383) (lf 2056383))) (node (node (lf 10805780617) (lf 117660831187030) (lf 10805780617) (lf 10805780617)) (node (lf 1024065) (lf 981884780768084022) (lf 1024065) (lf 1024065)) (node (lf 16040911015) (lf 891820484734795844) (lf 16040911015) (lf 16040911015)) (node (lf 3359023) (lf 9002920925262728740900) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 9003074058645175894072) (lf 1409392645)) (node (lf 1368227) (lf 819738699897421848) (lf 1368227) (lf 1368227)) (node (lf 12249124504285601103884) (lf 113256140800078) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 2105585) (lf 8560054936911655288840) (lf 2105585) (lf 2105585))) (node (node (lf 81000833945388945089052676) (lf 107212853379100) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 981870486714155036) (lf 16040452267) (lf 16040452267)) (node (lf 67626206978123) (lf 945860934504169484) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018089) (lf 8560090967907697573900) (lf 17249018089) (lf 17249018089))) (node (node (lf 46732801155093) (lf 1116999922454822970) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 1116998268757737524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 990883183862710310) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 8117450179329202356244) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698373275) (lf 5756068777307456864272) (lf 14698373275) (lf 14698373275)) (node (lf 11806492703664705568800) (lf 927843784262795322) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16712081641) (lf 990900776048754758) (lf 16712081641) (lf 16712081641)) (node (lf 3195205) (lf 7305793449980110340134) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3506557) (lf 9003074065242245660740) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1116976278525247512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16107815056) (lf 105014367084580) (lf 16107815056) (lf 16107815056)) (node (lf 2007157) (lf 9002893888271801679880) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 927848737299611694) (lf 11745239183) (lf 11745239183)) (node (lf 32439150206995) (lf 95662612316206) (lf 32439150206995) (lf 32439150206995)) (node (lf 9224371956933029675162) (lf 828743699524943892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 8560181039900245147660) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 5637734435) (lf 1237015) (lf 1237015)) (node (lf 136901614297241) (lf 119852807913524) (lf 136901614297241) (lf 136901614297241)) (node (lf 8929278100447367282850) (lf 1044940128319766570) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 8707908119275567382548) (lf 3293449) (lf 3293449))) (node (node (lf 8117288054694580748428) (lf 79169669464080) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13222035588) (lf 105559559405632) (lf 13222035588) (lf 13222035588)) (node (lf 9224444023324234301610) (lf 990907373118521426) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342667) (lf 8560172049193664806954) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40133852274697) (lf 107212048007184) (lf 9003074068540780544074) (lf 40133852274697)) (node (lf 1515657) (lf 783712102706954268) (lf 1515657) (lf 1515657)) (node (lf 51132995625029) (lf 882810539452432392) (lf 51132995625029) (lf 51132995625029)) (node (lf 136355885498596) (lf 6789068428839538032652) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 79724190736521) (lf 113262784528436) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339638579221) (lf 9150449847353957941294) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057741) (lf 860278799299035172) (lf 68725987057741) (lf 68725987057741)) (node (lf 1139548161054703836) (lf 9003074034455920082956) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 31337759301653) (lf 131954482479180) (lf 31337759301653) (lf 31337759301653)) (node (lf 1126004372998013082) (lf 9150422830154240180278) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16443613413) (lf 1062947375842844722) (lf 16443613413) (lf 16443613413)) (node (lf 3490073) (lf 8560090981101837107236) (lf 3490073) (lf 3490073))) (node (node (lf 1319063) (lf 1116971880478736400) (lf 1319063) (lf 1319063)) (node (lf 1035941177349128326) (lf 113255335444552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211023) (lf 1099008059235991647) (lf 7584211023) (lf 7584211023)) (node (lf 3424599) (lf 9002893911361545863218) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3162467) (lf 8560181064089500958776) (lf 1335431)) (node (lf 6510092321) (lf 9297942723055982067736) (lf 6510092321) (lf 6510092321)) (node (lf 1053955576127045770) (lf 131948912214092) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194349) (lf 6272631650169745866760) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476787339) (lf 1134996726496591896) (lf 11476787339) (lf 11476787339)) (node (lf 303117) (lf 7600923335263932383260) (lf 303117) (lf 303117)) (node (lf 14430036119) (lf 747674510333100044) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259417144) (lf 7305658327697637818380) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10403094675) (lf 864793393975787578) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796951) (lf 102259413696564) (lf 31339772796951) (lf 31339772796951)) (node (lf 1827035) (lf 1098968476817285156) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 8560090972305744085012) (lf 1958111) (lf 1958111))) (node (node (lf 1269787) (lf 1080983770423492698) (lf 1269787) (lf 1269787)) (node (lf 8389042205) (lf 9298276005921082507318) (lf 8389042205) (lf 8389042205)) (node (lf 9076870068535266164902) (lf 945863680263340100) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 8707908128071660404772) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3178869) (lf 7748542345840383574084) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 9150404799263056248856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13893198023) (lf 117654187327572) (lf 13893198023) (lf 13893198023)) (node (lf 7986896947) (lf 7748434226463977652232) (lf 7986896947) (lf 7986896947))) (node (node (lf 702640716170477700) (lf 1080971123422527516) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1581231) (lf 1134992876326453276) (lf 1581231) (lf 1581231)) (node (lf 104576584825608357357895706) (lf 1044912086343999500) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 7453313345080875483148) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840616371656237074) (lf 105564055633984) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 66524279136309) (lf 6443040820) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990885) (lf 1062940778773078054) (lf 1990885) (lf 1990885)) (node (lf 17249018049) (lf 8560181044298291658772) (lf 17249018049) (lf 17249018049))) (node (node (lf 51129237020685) (lf 684626314640162832) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 105558754000960) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 1062958370959122502) (lf 7315742763) (lf 7315742763)) (node (lf 3342661) (lf 8560199068592405823526) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 3473791) (lf 9003002008747719229510) (lf 9597689991)) (node (lf 1515687) (lf 1134990677303197720) (lf 1515687) (lf 1515687)) (node (lf 50033618231379) (lf 860264503768612872) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727329169461) (lf 8560199052099731406856) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222791) (lf 1080971124630487086) (lf 11745222791) (lf 11745222791)) (node (lf 92484965266054652776169490) (lf 1116988373152989230) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53332555817045) (lf 882786897200971796) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658419804) (lf 8117477196528920117260) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268893331) (lf 13087014984) (lf 10268893331) (lf 10268893331)) (node (lf 16711622809) (lf 117654187327540) (lf 16711622809) (lf 16711622809)) (node (lf 7047258181) (lf 1098971775352168490) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 8707610890496253411364) (lf 3408145) (lf 3408145))) (node (node (lf 990879889489035404) (lf 1134986279256490000) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 47834058006599) (lf 8855401031261475225664) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389533805) (lf 1062964968028889170) (lf 8389533805) (lf 8389533805)) (node (lf 3440975) (lf 8560199070791429079082) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9740205143287027277830) (lf 981891930814890000) (lf 9003074072938827055186) (lf 9740205143287027277830)) (node (lf 1044936279761125512) (lf 85766739230748) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 46734814781461) (lf 909832137216704520) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 8707529812508821061644) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520417976457) (lf 119857706909748) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852171315) (lf 95663954755630) (lf 7852171315) (lf 7852171315)) (node (lf 51132995575837) (lf 860288694903832612) (lf 51132995575837) (lf 51132995575837)) (node (lf 1007727) (lf 7231862348601457147924) (lf 1007727) (lf 1007727))) (node (node (lf 10330428900450345598996) (lf 963883583041880142) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362559517) (lf 864791190456238134) (lf 4362559517) (lf 4362559517)) (node (lf 16443547813) (lf 891813887665029176) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 7305793448880598712356) (lf 3473695) (lf 3473695))) (node (node (lf 1269903) (lf 79171280338960) (lf 1269903) (lf 1269903)) (node (lf 57729259986953) (lf 136347495596104) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194343) (lf 6789032397843495747592) (lf 16175194343) (lf 16175194343)) (node (lf 3473755) (lf 7748542335944778924082) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 8707908135768241799218) (lf 155653)) (node (lf 1564815) (lf 702645108243398680) (lf 1564815) (lf 1564815)) (node (lf 58829979623499) (lf 1080983764853276744) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 8559919828922833928200) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268778629) (lf 1135014318145765392) (lf 10268778629) (lf 10268778629)) (node (lf 837765199679471754) (lf 1116978477548339228) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327135043605) (lf 1044940126038065160) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130775) (lf 6789140486433576091660) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187981) (lf 138551552344116) (lf 1187981) (lf 1187981)) (node (lf 3825639445) (lf 837769590141796404) (lf 3825639445) (lf 3825639445)) (node (lf 105181121531399715726917660) (lf 909832139095752740) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105595) (lf 8707601874500905631764) (lf 2105595) (lf 2105595))) (node (node (lf 10268893321) (lf 1135020368882270286) (lf 10268893321) (lf 10268893321)) (node (lf 483357) (lf 1080963973643829302) (lf 483357) (lf 483357)) (node (lf 7047274535) (lf 1044940129259290680) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 9002893903664964468772) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597587) (lf 3178857) (lf 8560235107285029503032) (lf 1597587)) (node (lf 12953329817) (lf 83567984410648) (lf 12953329817) (lf 12953329817)) (node (lf 59929625469003) (lf 119853210615884) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175177961) (lf 8707601867903835865096) (lf 16175177961) (lf 16175177961))) (node (node (lf 7453250302387237781643) (lf 878301993364799516) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 9150449837458353291292) (lf 25841409253391) (lf 25841409253391)) (node (lf 1753240) (lf 828739303625916428) (lf 1753240) (lf 1753240)) (node (lf 136905775456441) (lf 7748398199865981878284) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013756563) (lf 927848738104918074) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 105557948629044) (lf 101717107957911) (lf 101717107957911)) (node (lf 12987084341976450695200) (lf 882810541465698342) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 8117396136133673811988) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361547) (lf 136352529055840) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 8855301948771138011194) (lf 516151) (lf 516151)) (node (lf 13282196226605860044900) (lf 1062957271447494724) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 7305676356389798494246) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 8117513256112264724548) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 864774696976515096) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16040714383) (lf 1117024657037197396) (lf 16040714383) (lf 16040714383)) (node (lf 16443662547) (lf 7748461248061741924360) (lf 16443662547) (lf 16443662547))) (node (node (lf 1171471) (lf 107214061076526) (lf 1171471) (lf 1171471)) (node (lf 1581201) (lf 981870487116922908) (lf 1581201) (lf 1581201)) (node (lf 121510733373595) (lf 860277698713649172) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 9002839847275296391180) (lf 16980599027) (lf 16980599027))) (node (node (lf 86321931657349) (lf 981891934036115520) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023605) (lf 6443073588) (lf 66524816023605) (lf 66524816023605)) (node (lf 1892547) (lf 882810541734133802) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 9002920916466635718676) (lf 3285391) (lf 3285391))) (node (node (lf 121506572230805) (lf 702640712344371216) (lf 121506572230805) (lf 121506572230805)) (node (lf 1728707) (lf 105558754033728) (lf 1728707) (lf 1728707)) (node (lf 15906726091) (lf 1044946171204288575) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 9002812842170206535722) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 89619861766160) (lf 8707809069770579001418) (lf 13355835527)) (node (lf 15637733513) (lf 1080947480969609240) (lf 15637733513) (lf 15637733513)) (node (lf 102158438020456222074355730) (lf 738665112055087112) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 112434676543674628493180980) (lf 8707854069482969071624) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9346855575561) (lf 107214597963828) (lf 9346855575561) (lf 9346855575561)) (node (lf 837769598262853778) (lf 9150404811357684154414) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51133398294557) (lf 945837291984273428) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719069) (lf 8560235083095773691916) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642899) (lf 5637767203) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 1135026961187029044) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 891817741525762098) (lf 7852564549) (lf 7852564549)) (node (lf 3178773) (lf 7748398213060121411620) (lf 3178773) (lf 3178773))) (node (node (lf 221199) (lf 864770298930003984) (lf 221199) (lf 221199)) (node (lf 98531217785703672605851654) (lf 9150666030031676768320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1135039063399416036) (lf 1062970465587028060) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3227987) (lf 9003074050948594499626) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 7453367412465659838520) (lf 1106053)) (node (lf 4362346525) (lf 702645111196188696) (lf 4362346525) (lf 4362346525)) (node (lf 99740291179273090748661770) (lf 1135039055815114824) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 70926084186217) (lf 6567707497755597504520) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033271307) (lf 107212584681496) (lf 5033271307) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 7084387479601361141788) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 1098983321566609416) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 7748371178268217606156) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 107214598144054) (lf 1204243) (lf 1204243)) (node (lf 64325255864341) (lf 100061195714612) (lf 64325255864341) (lf 64325255864341)) (node (lf 138553297944732) (lf 990896932388569124) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105535) (lf 7748380189865518874644) (lf 2105535) (lf 2105535))) (node (node (lf 10805780629) (lf 131954482479188) (lf 10805780629) (lf 10805780629)) (node (lf 4362510365) (lf 1116992771199696950) (lf 4362510365) (lf 4362510365)) (node (lf 15638257863) (lf 1098983324787834936) (lf 15638257863) (lf 15638257863)) (node (lf 3260711) (lf 8117477209723059650596) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 9003002001051137835064) (lf 1409359877)) (node (lf 319523) (lf 1116976278525083672) (lf 319523) (lf 319523)) (node (lf 51132458639373) (lf 138546787385420) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974509) (lf 6789167505832317108232) (lf 1974509) (lf 1974509))) (node (node (lf 42333143965709) (lf 878307490923020316) (lf 42333143965709) (lf 42333143965709)) (node (lf 91277957943849737030778894) (lf 1080949679992668188) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2031768) (lf 891789698409218060) (lf 2031768) (lf 2031768)) (node (lf 141303956283577) (lf 9002776796880513089548) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944596496403) (lf 1080966176089964602) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925158) (lf 981890277923356724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942181) (lf 945860936248999974) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 7305793440084505690132) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698111123) (lf 1135039060579942512) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 102260219150394) (lf 1564855) (lf 1564855)) (node (lf 16712016103) (lf 909835982755938374) (lf 16712016103) (lf 16712016103)) (node (lf 3522881) (lf 7231952430489609371686) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 9003002007648207601732) (lf 13221666949)) (node (lf 12282290311) (lf 9298023787849274884120) (lf 12282290311) (lf 12282290311)) (node (lf 1966286) (lf 1135039055815114848) (lf 1966286) (lf 1966286)) (node (lf 16846315731) (lf 7453367386077380771848) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985295) (lf 878307492130979886) (lf 5301985295) (lf 5301985295)) (node (lf 131954281660560) (lf 819750793317351470) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003407790235) (lf 860280997248581652) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315739) (lf 8560172032700990390284) (lf 16846315739) (lf 16846315739))) (node (node (lf 83572884127876) (lf 1135012670153392192) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115288719513) (lf 113255335444532) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925283) (lf 945860936517435434) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 8560280123490093989908) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682637) (lf 819734300642934800) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115941660810297348) (lf 1116998268757835840) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846250187) (lf 1062960569982378058) (lf 16846250187) (lf 16846250187)) (node (lf 3244363) (lf 8560118005998136262698) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 878304191582781456) (lf 9003002010946742485066) (lf 7305658333200028598407)) (node (lf 12416491657) (lf 783712100559470620) (lf 12416491657) (lf 12416491657)) (node (lf 1089988771729391762) (lf 801715506838388744) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863588) (lf 9003074032256896827400) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971784716) (lf 105557613084724) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 8929061901273685835922) (lf 864786791067549742) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555767885) (lf 1062954525352886292) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153060609606975724) (lf 9003001976861882023948) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 7896026202252887867526) (lf 6443073571) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855786745484361882) (lf 1117024657037197364) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443580645) (lf 1044940128856637490) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 9002776810074652622884) (lf 3326229) (lf 3326229))) (node (node (lf 778255) (lf 79169938063376) (lf 778255) (lf 778255)) (node (lf 118211393151111) (lf 5637767240) (lf 118211393151111) (lf 118211393151111)) (node (lf 138554371817700) (lf 1099005865245966440) (lf 138554371817700) (lf 138554371817700)) (node (lf 3424597) (lf 8117450195821876772914) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 8707746009480191049784) (lf 1597573)) (node (lf 6509830169) (lf 6862972505321892069400) (lf 6509830169) (lf 6509830169)) (node (lf 120410416439435) (lf 117653516222540) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723048) (lf 8559955857719852957704) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10403029131) (lf 107212584878104) (lf 10403029131) (lf 10403029131)) (node (lf 352269) (lf 9297996768450533867548) (lf 352269) (lf 352269)) (node (lf 16577650899) (lf 860277698176778252) (lf 16577650899) (lf 16577650899)) (node (lf 66528306077753) (lf 9002749775282748817420) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3422773267) (lf 1080971125167358006) (lf 3422773267) (lf 3422773267)) (node (lf 64324987297813) (lf 1116992771199516724) (lf 64324987297813) (lf 64324987297813)) (node (lf 778331) (lf 1062954526426628132) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 6789203541226405904404) (lf 2023663) (lf 2023663))) (node (node (lf 12416458905) (lf 1080981571400237142) (lf 12416458905) (lf 12416458905)) (node (lf 8389140509) (lf 1116992771199860790) (lf 8389140509) (lf 8389140509)) (node (lf 16577781959) (lf 909834889686761540) (lf 16577781959) (lf 16577781959)) (node (lf 3440943) (lf 8707809048879858073636) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 8117459212916736180292) (lf 2483134469)) (node (lf 1400995) (lf 819738700165857304) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 963883576398102606) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 8707628889501600137224) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720907) (lf 963877533110681628) (lf 86321394720907) (lf 86321394720907)) (node (lf 11745419407) (lf 85768350040092) (lf 11745419407) (lf 11745419407)) (node (lf 51133398212635) (lf 945832893937762316) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956185273) (lf 9002812825677532119052) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801187861) (lf 1135009371618508858) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 1135012667535654964) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 1044940128051331110) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 8560172037099036901396) (lf 17249050865) (lf 17249050865))) (node (node (lf 1286173) (lf 684626311687372816) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119008) (lf 981886979791339578) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117024664621465828) (lf 1044943978019749958) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227973) (lf 7748515307749944885286) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 8560199086184591867974) (lf 2617319431)) (node (lf 1368229) (lf 83568521478168) (lf 1368229) (lf 1368229)) (node (lf 16107815056) (lf 105014501302310) (lf 16107815056) (lf 16107815056)) (node (lf 68727597867093) (lf 8117459179931387346952) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892722831) (lf 107214061338670) (lf 13892722831) (lf 13892722831)) (node (lf 32439284424723) (lf 95663149187118) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029609626) (lf 860288693830090772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 8707754992490189996044) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 10939433032) (lf 3691192343) (lf 3691192343)) (node (lf 12953526425) (lf 6443139124) (lf 12953526425) (lf 12953526425)) (node (lf 1876069) (lf 1062954526829281322) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 9003056024455457079316) (lf 3326217) (lf 3326217))) (node (node (lf 990879889489084564) (lf 79170474770448) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125357547602052) (lf 1080969471202066496) (lf 125357547602052) (lf 125357547602052)) (node (lf 1941613) (lf 1044950575089516626) (lf 1941613) (lf 1941613)) (node (lf 3391821) (lf 8707746001783609655338) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9739988966106397196292) (lf 927848735286345744) (lf 8707854110164899299410) (lf 9739988966106397196292)) (node (lf 1908921) (lf 783712103512260636) (lf 1908921) (lf 1908921)) (node (lf 64327672045651) (lf 882780300131205128) (lf 64327672045651) (lf 64327672045651)) (node (lf 138554908754148) (lf 7231790286609372577804) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731956877) (lf 5637570595) (lf 9731956877) (lf 9731956877)) (node (lf 64325255864371) (lf 9298023799943902789678) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332555702301) (lf 747687704472633380) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609204256988) (lf 6272631656766815633428) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 31338296188949) (lf 136352529055820) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224227823600260169882) (lf 864791188845625398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906676933) (lf 882810542673657912) (lf 15906676933) (lf 15906676933)) (node (lf 3522841) (lf 9002812838871671652388) (lf 3522841) (lf 3522841))) (node (node (lf 1319055) (lf 79170474967056) (lf 1319055) (lf 1319055)) (node (lf 1035945575395639430) (lf 117653516222536) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 5460866824533992112136) (lf 7584210991) (lf 7584210991)) (node (lf 3490135) (lf 7453376416366379712562) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1597575) (lf 3195235) (lf 8117477220718175928376) (lf 1597575)) (node (lf 10805813401) (lf 819738698689445912) (lf 10805813401) (lf 10805813401)) (node (lf 1053962173196812426) (lf 136347495596108) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194349) (lf 6567779555349635563528) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624270987) (lf 1135014318682636312) (lf 13624270987) (lf 13624270987)) (node (lf 892965) (lf 864776895999770652) (lf 892965) (lf 892965)) (node (lf 135804116066455) (lf 860280996711710732) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 8707610877302113878028) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013707411) (lf 878307492936286266) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508531) (lf 102259682132020) (lf 65424767508531) (lf 65424767508531)) (node (lf 1827031) (lf 860280998456541222) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 9002812830075578630164) (lf 1958079) (lf 1958079))) (node (node (lf 3959660571) (lf 1117012567442522202) (lf 3959660571) (lf 3959660571)) (node (lf 1024029) (lf 864793387868880954) (lf 1024029) (lf 1024029)) (node (lf 1908841) (lf 990899676537126980) (lf 1908841) (lf 1908841)) (node (lf 3277107) (lf 9003056033251550101540) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630814725) (lf 3277173) (lf 8117477227315245695044) (lf 4630814725)) (node (lf 125355399856260) (lf 7084387477402337886232) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040714443) (lf 119853210615892) (lf 16040714443) (lf 16040714443)) (node (lf 8255332403) (lf 8117369107938839773192) (lf 8255332403) (lf 8255332403))) (node (node (lf 79174300680324) (lf 1116999920441557020) (lf 79174300680324) (lf 79174300680324)) (node (lf 1433745) (lf 981870486714220572) (lf 1433745) (lf 1433745)) (node (lf 121510733439179) (lf 1062954524816015372) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 7748461250260765179916) (lf 8389615707) (lf 8389615707))) (node (node (lf 83418980840614172431630340) (lf 107215269232704) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558553) (lf 131948912115764) (lf 35737953558553) (lf 35737953558553)) (node (lf 1876163) (lf 1098983323579875366) (lf 1876163) (lf 1876163)) (node (lf 17248952513) (lf 9002902902068126203924) (lf 17248952513) (lf 17248952513))) (node (node (lf 6241361941) (lf 6420169578360718196752) (lf 6241361941) (lf 6241361941)) (node (lf 680003) (lf 105559559307328) (lf 680003) (lf 680003)) (node (lf 8255266891) (lf 1098987173548294214) (lf 8255266891) (lf 8255266891)) (node (lf 3162439) (lf 8707809049979369701414) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 8707908146763358076998) (lf 10134560903)) (node (lf 1368201) (lf 83569326850072) (lf 1368201) (lf 1368201)) (node (lf 102158438020456222141603906) (lf 630578720997998600) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582389332) (lf 8707773004689676255240) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892706439) (lf 1116999921649516590) (lf 13892706439) (lf 13892706439)) (node (lf 92487031319406406334308386) (lf 1135002771930906670) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53332555817037) (lf 891817739512496148) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067245805) (lf 8560199054298754662412) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268893319) (lf 131954482479176) (lf 10268893319) (lf 10268893319)) (node (lf 1116998273120780440) (lf 1135024762163740724) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7047258149) (lf 860288695843356722) (lf 7047258149) (lf 7047258149)) (node (lf 3440913) (lf 9002758795676143108132) (lf 3440913) (lf 3440913))) (node (node (lf 270359) (lf 7084369458605781860368) (lf 270359) (lf 270359)) (node (lf 56630687899719) (lf 9298140903429819285568) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584194637) (lf 1098993770618060882) (lf 7584194637) (lf 7584194637)) (node (lf 3457359) (lf 8707773023381373927466) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740205143287027277828) (lf 107212048171024) (lf 8707908158857985982556) (lf 9740205143287027277828)) (node (lf 1400875) (lf 85767007666204) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 909801897895477256) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 9002677717688710758412) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 13087014964) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 1116988373153251374) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718556701) (lf 882810541331480612) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 7305649324896429572116) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345598984) (lf 981897981551394894) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8389140539) (lf 8855301946572114755638) (lf 8389140539) (lf 8389140539)) (node (lf 15369543845) (lf 909828286174543928) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 7453367401470543560740) (lf 3490079) (lf 3490079))) (node (node (lf 1564827) (lf 1080943082922999824) (lf 1564827) (lf 1564827)) (node (lf 57729259970569) (lf 138546787287112) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194319) (lf 7231754255613330292744) (lf 16175194319) (lf 16175194319)) (node (lf 3490139) (lf 8560199075189475590194) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155655) (lf 3277149) (lf 9003056040948131495986) (lf 155655)) (node (lf 8191210140627507527822) (lf 7084252369413516525592) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50032947060747) (lf 131948912312392) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040714415) (lf 8707493781512778776584) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268844169) (lf 878287699444989976) (lf 10268844169) (lf 10268844169)) (node (lf 1053944579064422562) (lf 1134992876326256668) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12544308438262509879364) (lf 1044909887320743944) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130743) (lf 7231862344203410636812) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715081) (lf 837769590745808950) (lf 10805715081) (lf 10805715081)) (node (lf 7852204085) (lf 864791188308672564) (lf 7852204085) (lf 7852204085)) (node (lf 139103053766813) (lf 909817291058266148) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105591) (lf 9002749779680795328532) (lf 2105591) (lf 2105591))) (node (node (lf 12416393367) (lf 119859854393428) (lf 12416393367) (lf 12416393367)) (node (lf 1024059) (lf 1116992771199664182) (lf 1024059) (lf 1024059)) (node (lf 6912794663) (lf 1044936275599810616) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 8560181053094384680996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7158066364012550996100) (lf 3211625) (lf 9002956965054864048184) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 981868287690702872) (lf 12953329809) (lf 12953329809)) (node (lf 51132458688525) (lf 1135026961187029068) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177961) (lf 9002749773083725561864) (lf 16175177961) (lf 16175177961))) (node (node (lf 1155085) (lf 837759151358033948) (lf 1155085) (lf 1155085)) (node (lf 11142112669538808283150) (lf 9298023790048298139676) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16644751512) (lf 882810539720867852) (lf 16644751512) (lf 16644751512)) (node (lf 16712130745) (lf 8117333081340843999244) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 107214866645050) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 105558217064500) (lf 135802102669491) (lf 135802102669491)) (node (lf 12987084341976450695200) (lf 882796792805621798) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658034801) (lf 8560117993903508357140) (lf 8658034801) (lf 8658034801))) (node (node (lf 12550643867) (lf 138551552344160) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 9298023806540972556346) (lf 516143) (lf 516143)) (node (lf 13282160193960349040712) (lf 1098986074036666436) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3440961) (lf 8707628905994274553894) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 9002956971651933814852) (lf 11074117765)) (node (lf 12282355879) (lf 864774697781821464) (lf 12282355879) (lf 12282355879)) (node (lf 113813078204559) (lf 1135039055815114836) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 8560117987306438590472) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 878301994572759086) (lf 3154255887) (lf 3154255887)) (node (lf 1974465) (lf 9298140883638609985564) (lf 1974465) (lf 1974465)) (node (lf 138003407855819) (lf 738671709124853780) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 7305793435686459179020) (lf 16980599019) (lf 16980599019))) (node (node (lf 702645114753925252) (lf 107215269396544) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279119897) (lf 131948912148532) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892515) (lf 882798991828877354) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 8117513229723985657876) (lf 3293443) (lf 3293443))) (node (node (lf 121506572230797) (lf 702640713149677584) (lf 121506572230797) (lf 121506572230797)) (node (lf 1613893) (lf 981890277923455040) (lf 1613893) (lf 1613893)) (node (lf 15906726059) (lf 1044946177043005514) (lf 15906726059) (lf 15906726059)) (node (lf 3342663) (lf 7231952432688632627242) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 107212047810576) (lf 9002956974950468698186) (lf 11208417415)) (node (lf 1515685) (lf 1116976278525444120) (lf 1515685) (lf 1515685)) (node (lf 120410953375891) (lf 860278797419986952) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434676557187076642734132) (lf 9003001974662858768392) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 18143082815497) (lf 102265520603188) (lf 18143082815497) (lf 18143082815497)) (node (lf 1089973376620322978) (lf 9297978763947629002798) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605901) (lf 990873288258060308) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224653533) (lf 8707809035685718540300) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12282159239) (lf 13086916684) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 131948912312372) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 891810589130145842) (lf 7852564517) (lf 7852564517)) (node (lf 3195157) (lf 8117333094534983532580) (lf 3195157) (lf 3195157))) (node (node (lf 188431) (lf 864770299735310352) (lf 188431) (lf 188431)) (node (lf 98531217821732469624815622) (lf 9298239982621621616704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1135039063399416036) (lf 1098999263142862940) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3277139) (lf 9002839868166017318962) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138821) (lf 3408225) (lf 7748515317645549535288) (lf 1138821)) (node (lf 6509830173) (lf 8855139800492854706200) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233316286277107722) (lf 1135043453861691464) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13577380161132323242088) (lf 6789068426640514777096) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033287691) (lf 837759151089598488) (lf 5033287691) (lf 5033287691)) (node (lf 352293) (lf 837755297430192156) (lf 352293) (lf 352293)) (node (lf 12618104422856248672278) (lf 1098953083654496264) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577781943) (lf 8117306059743079727116) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 927848737836482614) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 981884780365135924) (lf 3557072917) (lf 3557072917)) (node (lf 138553297944732) (lf 990882084351082532) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 9002758786880050085908) (lf 2056439) (lf 2056439))) (node (node (lf 10268876937) (lf 136352529055828) (lf 10268876937) (lf 10268876937)) (node (lf 8389140533) (lf 100062001266742) (lf 8389140533) (lf 8389140533)) (node (lf 15638257831) (lf 1098979471933562936) (lf 15638257831) (lf 15638257831)) (node (lf 3309863) (lf 8560199067492894195748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 8707908139066776682552) (lf 2483101701)) (node (lf 417827) (lf 6863008534118911098904) (lf 417827) (lf 417827)) (node (lf 59928551661581) (lf 1135043453861691468) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248952553) (lf 7231889363602151653384) (lf 17248952553) (lf 17248952553))) (node (node (lf 5167521805) (lf 107212853313564) (lf 5167521805) (lf 5167521805)) (node (lf 11745452199) (lf 1134992876326420508) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 909832137485139980) (lf 1794139) (lf 1794139)) (node (lf 16712114409) (lf 6789203536828359393292) (lf 16712114409) (lf 16712114409))) (node (node (lf 29139004497941) (lf 1080971125435793466) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 105559559241780) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876647) (lf 945847187588923430) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 7453367392674450538516) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550627467) (lf 1135043456478969976) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 102261024456762) (lf 1564847) (lf 1564847)) (node (lf 136905372803301) (lf 945864786217418822) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 8707691956389057855526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3391869) (lf 8707908145663846449220) (lf 13221798021)) (node (lf 15503646887) (lf 83569326751768) (lf 15503646887) (lf 15503646887)) (node (lf 1687696) (lf 1135043453861691488) (lf 1687696) (lf 1687696)) (node (lf 16846315699) (lf 8117450172732132589576) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956875) (lf 107214061240366) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 837765192095268910) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 860285395295158292) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 8707745985290935238668) (lf 16846250203) (lf 16846250203))) (node (node (lf 85771907383428) (lf 1135014321366990912) (lf 85771907383428) (lf 85771907383428)) (node (lf 12416639129) (lf 1117005965339246644) (lf 12416639129) (lf 12416639129)) (node (lf 1990851) (lf 945849386612178986) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 8707854076080038838292) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 837748699420852240) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115943859833552900) (lf 1135012667535753280) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846250155) (lf 1098989372571549770) (lf 16846250155) (lf 16846250155)) (node (lf 3260747) (lf 8707691958588081111082) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 878307490117713936) (lf 8707908148962381332554) (lf 1122313)) (node (lf 15637880997) (lf 7084333436405832597532) (lf 15637880997) (lf 15637880997)) (node (lf 1089990970752647314) (lf 860288693024784392) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135043461982863588) (lf 6051198665889813790732) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1224996691971784712) (lf 107215269134388) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 3825639475) (lf 7600923345159537033262) (lf 3825639475) (lf 3825639475)) (node (lf 68725987057749) (lf 1062930883168428052) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975708) (lf 8707908114877520871436) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1253401) (lf 10939531340) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 1135039055815114804) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638241477) (lf 1044932977064927282) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 6789203550022498926628) (lf 3424537) (lf 3424537))) (node (node (lf 86441664369572614215221262) (lf 79171280240656) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035945575865442498) (lf 6443073608) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 138554573168868) (lf 1099005860212703327) (lf 138554573168868) (lf 138554573168868)) (node (lf 3359063) (lf 8560172053591711318066) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 9002893914660080746552) (lf 1138823)) (node (lf 4362346513) (lf 7084333434206809341976) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212802) (lf 119852807913548) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200706664) (lf 8707529810309797806088) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11476770955) (lf 107212585041944) (lf 11476770955) (lf 11476770955)) (node (lf 892971) (lf 864776895194464284) (lf 892971) (lf 892971)) (node (lf 14430134423) (lf 738667311078342668) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515496) (lf 6272640659568023879692) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5570453523) (lf 1135007172595253302) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 1135007169977434164) (lf 1499191) (lf 1499191)) (node (lf 778327) (lf 1062939679261450276) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 7231925398996240449556) (lf 2023647) (lf 2023647))) (node (node (lf 12416393353) (lf 1135024766928781398) (lf 12416393353) (lf 12416393353)) (node (lf 434205) (lf 1135007169977778230) (lf 434205) (lf 434205)) (node (lf 16577781927) (lf 909834883244310596) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 8560280132286187012132) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630618117) (lf 3506545) (lf 8707755023276515573828) (lf 4630618117)) (node (lf 1466531) (lf 819738701508034584) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 981897974907617358) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679251) (lf 7231925392399170682888) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720901) (lf 981891931620196380) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452263) (lf 1080949679992700956) (lf 16040452263) (lf 16040452263)) (node (lf 67626072694859) (lf 990868890211549196) (lf 67626072694859) (lf 67626072694859)) (node (lf 17249018041) (lf 7231952416195958210572) (lf 17249018041) (lf 17249018041))) (node (node (lf 83417800140907063963435012) (lf 1135014320964337722) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953558581) (lf 5100863540) (lf 35737953558581) (lf 35737953558581)) (node (lf 1892581) (lf 1044926379995160614) (lf 1892581) (lf 1892581)) (node (lf 17249050817) (lf 8707745989688981749780) (lf 17249050817) (lf 17249050817))) (node (node (lf 51129505521677) (lf 7084234350616960499728) (lf 51129505521677) (lf 51129505521677)) (node (lf 565315) (lf 1135009369001033786) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 1044943972181205062) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 9002893904764476096550) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 8560280150977884684358) (lf 4764803079)) (node (lf 11208532105) (lf 83569326784536) (lf 11208532105) (lf 11208532105)) (node (lf 1966224) (lf 107764958093380) (lf 1966224) (lf 1966224)) (node (lf 68727597867061) (lf 8707754990291166740488) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222795) (lf 963877534318641198) (lf 11745222795) (lf 11745222795)) (node (lf 63225878470707) (lf 981880382318608430) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956382669815962) (lf 828743701672427540) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389566573) (lf 9002902897670079692812) (lf 8389566573) (lf 8389566573))) (node (node (lf 5838675991) (lf 119859854393416) (lf 5838675991) (lf 5838675991)) (node (lf 16711688377) (lf 131948912214068) (lf 16711688377) (lf 16711688377)) (node (lf 7315726437) (lf 1062942977796333610) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 9003074038853966594068) (lf 3326221) (lf 3326221))) (node (node (lf 990879889489084556) (lf 79171280076816) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125357547602052) (lf 1116998268757901376) (lf 125357547602052) (lf 125357547602052)) (node (lf 68726792478797) (lf 1044950569250971730) (lf 68726792478797) (lf 68726792478797)) (node (lf 3359055) (lf 8560181056392919564330) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740205138888510980100) (lf 107212048072720) (lf 9003002015344788996178) (lf 9740205138888510980100)) (node (lf 1908873) (lf 837755296490618908) (lf 1908873) (lf 1908873)) (node (lf 51132995624981) (lf 891817738707189768) (lf 51132995624981) (lf 51132995624981)) (node (lf 138555110105316) (lf 7453151215494289850380) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9731956873) (lf 13086916660) (lf 9731956873) (lf 9731956873)) (node (lf 3557187621) (lf 95663954657326) (lf 3557187621) (lf 3557187621)) (node (lf 68725987057693) (lf 860280998322323492) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 6567779561946705330196) (lf 1056879) (lf 1056879))) (node (node (lf 31337759285257) (lf 138551552344140) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362559541) (lf 864791189114060854) (lf 4362559541) (lf 4362559541)) (node (lf 15906676901) (lf 882806688410271800) (lf 15906676901) (lf 15906676901)) (node (lf 3391773) (lf 8707691955289546227748) (lf 3391773) (lf 3391773))) (node (node (lf 1564833) (lf 79171280273424) (lf 1564833) (lf 1564833)) (node (lf 57729259987013) (lf 119852807913544) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449731119) (lf 6051162634893771505672) (lf 7449731119) (lf 7449731119)) (node (lf 3359067) (lf 7748524321546269409330) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204363) (lf 3260771) (lf 8560199078488010473528) (lf 1204363)) (node (lf 10805813393) (lf 837753097467363352) (lf 10805813393) (lf 10805813393)) (node (lf 51132458688581) (lf 138546787287116) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194345) (lf 7231862342004387381256) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476885643) (lf 783715955829489692) (lf 11476885643) (lf 11476885643)) (node (lf 7315169293) (lf 8043645193033766928412) (lf 7315169293) (lf 7315169293)) (node (lf 9076798001593970114710) (lf 765688908842614796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130805) (lf 6789167508031340363788) (lf 16712130805) (lf 16712130805))) (node (node (lf 14161191059) (lf 107214866546746) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 102260219002932) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827023) (lf 860285396503117862) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 7231952420594004721684) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 6107144219) (lf 1135026963804553306) (lf 6107144219) (lf 6107144219)) (node (lf 1564735) (lf 864793388137316410) (lf 1564735) (lf 1564735)) (node (lf 66527500755017) (lf 1044942878508122180) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309875) (lf 9003074047650059616292) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9463472261) (lf 3309941) (lf 8560199085085080240196) (lf 9463472261)) (node (lf 1368103) (lf 837753099212242968) (lf 1368103) (lf 1368103)) (node (lf 13893197967) (lf 1135026961187029076) (lf 13893197967) (lf 13893197967)) (node (lf 7718199347) (lf 9002812823478508863496) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771571798154) (lf 1134996726765027356) (lf 85771571798154) (lf 85771571798154)) (node (lf 1974447) (lf 85768350105628) (lf 1974447) (lf 1974447)) (node (lf 138003542139091) (lf 1062926485121916940) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 8117396131735627300876) (lf 8389615675) (lf 8389615675))) (node (node (lf 83418980840616371454885892) (lf 927848738507571264) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524816023607) (lf 138546787188788) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876131) (lf 860285396771553322) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 7748542319452104507412) (lf 3162371) (lf 3162371))) (node (node (lf 6241361933) (lf 7084252365015470014480) (lf 6241361933) (lf 6241361933)) (node (lf 1614019) (lf 1080969471201968192) (lf 1614019) (lf 1614019)) (node (lf 7181262891) (lf 1098987168514957382) (lf 7181262891) (lf 7181262891)) (node (lf 3211591) (lf 9002956955159259398182) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 878285499884830736) (lf 9003056051943247773766) (lf 11208302727)) (node (lf 1908903) (lf 1080947480969510936) (lf 1908903) (lf 1908903)) (node (lf 102157552558725185994768402) (lf 860268901815189512) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582389300) (lf 8117513223126915891208) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892968591) (lf 1135002774548742190) (lf 13892968591) (lf 13892968591)) (node (lf 92487031301390908245950482) (lf 6863008546213539004462) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 68725987057755) (lf 891794096455729172) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 8707773006888699510796) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12282175639) (lf 136352529055816) (lf 12282175639) (lf 12282175639)) (node (lf 1531963) (lf 119853210615860) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 882810542271004722) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 6789167521225479897124) (lf 3457297) (lf 3457297))) (node (node (lf 270351) (lf 9150404794865009737744) (lf 270351) (lf 270351)) (node (lf 47833655336967) (lf 1080969471202164800) (lf 47833655336967) (lf 47833655336967)) (node (lf 8389501005) (lf 1098993765584724050) (lf 8389501005) (lf 8389501005)) (node (lf 3490127) (lf 8707809052178392956970) (lf 3490127) (lf 3490127)))) (node (node (node (lf 84122371432583) (lf 1080971122617221136) (lf 9003056064037875679324) (lf 84122371432583)) (node (lf 3959808043) (lf 85767544537116) (lf 3959808043) (lf 3959808043)) (node (lf 64327672045637) (lf 945860934235734024) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986667575) (lf 6125057699778824273932) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 131952334995508) (lf 9731940489) (lf 9731940489)) (node (lf 64324987412517) (lf 1135002771931168814) (lf 64324987412517) (lf 64324987412517)) (node (lf 68725718491165) (lf 882795693293994020) (lf 68725718491165) (lf 68725718491165)) (node (lf 974943) (lf 7453223277486374420500) (lf 974943) (lf 974943))) (node (node (lf 84122774184073) (lf 113262784675918) (lf 84122774184073) (lf 84122774184073)) (node (lf 483381) (lf 9150449851752004452406) (lf 483381) (lf 483381)) (node (lf 9003074085041038983332) (lf 945860937456959544) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522847) (lf 8117450188125295378468) (lf 3522847) (lf 3522847))) (node (node (lf 1826971) (lf 1116971880478834704) (lf 1826971) (lf 1826971)) (node (lf 1663051) (lf 981902372551442504) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 7305541231908302716936) (lf 16040943823) (lf 16040943823)) (node (lf 3539291) (lf 8560235103986494619698) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p27916 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xefc1eb512b875644aa898c3c52261457e10c8526a1f71cc487d510b8ca2442a880c3c3220143561db90d4a20f0f0c88350ef877243ba8aec049214d292e2838a4aa2b701341e942b9875e0ae2224c51f08910a1611a8284851308d41444287846a0a1a844c3c32111133e28d84ce87a30efc1e844198786106220bc3c3082d19de11b8676865b0eb41964331875a0cc2199c3ad066511a61e2846886eb0eac1ba436f87560dba1b6c3ab06d9094e1198252851708d414542e5846e0b92174c23705d111c61e2847088d70f1423543f587820fd224fc51d093d0cae1d6832a865f0eb419742ed846e0bb2173c23705cd0bae11b82ea851b08d414643f387820fca1f7c3c107dd0fc61e083f088370f0c20d441d87861072237c3c508dd0ed61d483b489af146c26b44d38a36134a268c51b09a1135628d84d4a12f0f0c84b514386a6450a88cc235223143d611b90f4a1b30eb486c5159809242aa8abc04d21514556408876f908e1dba8a9c03b0799454609f8e670799453e2a1866e8feb205c3fa47a3908e1e8a8a6c1a703a13ede0888fbe9e173c2c7db42b18562026c144514b8c5e20fa2cbc5970b1e1ae28a4c5e10bc6154a8a3c1b102a1451606d80d7004d0f361db83cca2870eb4343815f065d3ed628987310a493c3636485070ddd11b61e2846c9e173c2c78684851f693c2e23e84791e151fde23e90448fe306c4067820683bb1ca428b84b908b61fdc3fc885710a220343f8852503ba123a25cc1a10d86116c25c51418446066289fc6cb06dd14a6289852887ab010c1ea513d8bf617e42a9513b902221164238844a273144c10784f10a4944de15782869dc310842178ee0a0ef3d44826847b20ed3efe1db803b027a399c1e6446d8ca211b27dbcf0f1f7e11ec7db446d825211b21b8c3ab06e144d60f881f903310f5e02783d6a26744bc10e81f903a944c608f846e8b27165c2c9871e85bf08bc16f512f843a0662896c3c5023e11b2895c6cb06e143e639a90f8a2531cdc1da5127878a11b2892c58300ae448e2d4912180f2424e414875390161d4a38bc7190e2e424a88fc0c705550dce1d58372a23b0eac3658372a237069c0eb51198ba2028c145423d846215ec11e4edb8ab616a2554c6050c02154a4f6c9ed01562aa258acb151db63b2c2108eea9db72c5476d841f1d9d3b7e1fe855b07993b6e2128b159dbe3b6c2158ec8945b28c45169119160e0d2458a5119867a0d045994a2d946228b450e833f1441445e21384232095445611891148f7315841e7476b90161ee2317c80b0ed5187e317861f0e3d4456023823c9ccf1eec3b6c7a50ed9397e72f8e6708f2393a889c5f5074e031c15445278a261cb429346b581861ccc38f46a58d4a1ad438f479b90961e6a888c5db0bba30b2887d10f0ace158c829510f9f06157c7c2510d8aa619a42f2510b825211c2190c3a5064144263a887b2a1f70e8487d479380620f2a3bbc8570f25070628985270382203c428877681871b1c3628552817f02fc00780c2a20f026420d51058d92141c3785103833e12ea880c099083943fe2b585c50bd143f63d58815902e205287dc21b076543e62fc871ea1ef146c1d586d10e3d43d6328812905d1076e32085530d0619ca0ecc1d903e2076a879c301090a044409f50f18aba08ea877c58700b20f9a426c7830ea321343a850ed81fe02ea875c05702de01e2287c1b50a1d43a608280bca1cf1b2c38f50e58e821ec2871c6d50906199286fc03f21bd438605c81c30392081a86fc0fd0179437618890db8dae199286cc69102d60cba86bc09521ad1f263e4884b0f61435e00b800f012603fc044818902fe081a86ac565007612141e746238c46186438f50d388fa044c09f50d1841e07bc292877910ae2032867c3bd0c6e044c23150cd8f0a1da64168768a1971a74354871ea193055c33d817d0d361dce3b988171091054636484d282970544008814aa18f025c05c50c58b6a430e35186b30e3d43061e185d10146106a85fc097055e0a2285ec11b0232081a85dc51f0c0e112237ac2971ecd1bce37987050de9427611b909ca1730a5c7b04791852e3f1a3a6c74d0f211f1640587c4a16f0a5c7e947bd90961f223a0c7410f7942d63de884b104942ce00f814ea1631efc3e547e782c2081a3a2c7450fcd209e2c183e48e871d0c41350af8b5214c432e479d8e8a1e723dfc7430f7d0f4e1df83d2a15b15f485250ab8ade429a854c3bf0af20f5a3e8c11d029d1d263a487d0a14f0efc1ea50a3a1463a1c2b78e908f17212c3c550a5846208f2851c5710afa3b32850c0f1213f204c3afc8350ebd17be0b28169004d17ae2f785390bd5059e0b38163004d2dfe0ae815b004d292e36481a909a528ee06380ee8cef047417446718cee14ec3384a319476292c1a3833b1461292e51d8b7f0672292a51dc345066e0d0c51d4ba186fe2e8284ec11d0c8e0ba284dc1f303f2075a84cd0992022108c80e5099884e10b48065097834a06a420e5095a12a4084217900ca12b10a421190148e171c343859093838a072c1035091846600742a28252a11f07d40fd81d6a11b423418382ef06063dd2846d08d05f60c447b7508d9ef20bdc7f3508b80c6019c103508980920f5a843c045029d42168429087005600bc7375087a10a382c01a8df4a10b00b401980391bed) (q (ReplayFast.packedGroup 6 0x19ec24751118ad20f32626d111189a177c61451e1a23208d426b809f035a0a2c2a58026a3bf05ac24f51dd8cf61a628edc1a303a141ae58a884f207a10bc8354123824e048c1034ac789e613d426e8ac6a3b311242265155842a45528ebc3ab034e081a8eac1a706e546ee03991baa3a7468c84651d1812e171c14451cf834e44aa4efc33713bd47363238672a39706440c7827a93b3207c4ec51c9a13e03b28e3c77b01d9471601f80b8a1e7144c0ab90f30a51470e02a8244a38301cc0be51bf808202228d2c7dd1025468e08e82e4a3430f141e184d089ab06c426a47db8e46082c2ed80ab0ec5124624887daa32b06b410351918e861eca8c6c04121e2009a8bbc04307a544962ca83f4a20b063c0a550f98a72152433950d185120a142e8917696e31aec1b94b6d859217aa5b4c57721492d8e3f98810969f449421b4b4984fa0dca599c56d0ce52c8684f919e95b71fe44074a85819203b23f7d18d07991bde2ec91a485831fbc406852885531bdc1608b6905860b2c599821b0dee0b045b48b4907222a141c98b7106f22c840d3911d04fa1cd4398844b169e2b6c2fb80cd16c602d414482a90bc21e6488290d096c71bdc10f8b690e622d2487c9161101a1ddc3eb86f7043e0b042258b4f169203348d891af23222d8c13e850703522dc41be91a116410b065b486f70582086c1628b3285832d245b68b690e5a1bdc1608a85043e041487c9161102620cc2ee91950c2520de0d181a5004d0b068d1872d0dee089c8df8a85020a0b0456d85f50bba184c41b881522c243e626c84dd21f146fe39684f522c2204c41982c115b617d48dec5dd0c2546ee0aa817ca32f1914896477b8ebe1dea8c8d11b03ae2c840cd81a916c646c48c187d98ff21f624ecc82f0c251bde8c889d916d2115c319862d169202bc88291970432031c07687590ebe1ddc40991610dee1c941548b7104fa09fc59091b9834e4472882c4f309ba2dc48828b62a36f086429451b58a5246b62fa80c7101a204c3bb875f1066444c8d680eca3671c1c38786f08d131a2438f51b1880217dc21b464b8c961c7a8d7c5f7055146b614c8612a357012c85251a98e861e0a84bd0970891469e2e7828ca1f343e40eb51a5818e17d43b15125a24a03b28c8c9d9150a2d245b4919116da0b1c8d15191a322468e1c88b32a323082c05684f522be204c3af80ed018e46428d0c6d106e5467e06380eca33b1c948b0519b8b8e0a1a3f3c51d0fcd46660a28143004d465e15f8ada89231fcc24851958bea0af456d519380e603ba8b2d1650c25464615d8adaa2ab14a48aa817ca31302ac8c4518f80920f4a3aec76f0eb946363c487baa31701cc078909f0a514626063827f01da444c8c3c7770eb146161008198a3071b0c20084baa303033421c517f8da2135a8bec3db0cfe0564248517b819210e41fd8614a2f3011405d5177836613528bac15f066145ce2ba83d0a2e3126400b83f4a2df06a426a516d8be610da3ffc59907e91dd60d986d109a9185e3ba87fe8c23185c37b8610a2d71d843d551698f5620542945167902a1e6241cc6c909a91eb63d68838a2cb44dc2945163a2c244de40a8836a24b1f5c3ac511f8bee0aaa88bc7450f6d443684f80eea207004489350f983522d8a879c74b1019428610c80af21424582878c05b00ba081a871c7470ef943860f788208ec703b430987631071437606480eea1a320548b050bf8252194417550af801a00640a74edf808a438242ec5732219216e28990d090b3156485741dd8cf6077242bc3fb2249070610781c08a4b1ca429248558abe438a428c56721b91fc628d87f08973145425c484f8852445a425c0311dbd211e36390f8908708cc89b4835874e447a3dcc3b70f711e4e1db8792904f145488148178772209a405c22b21e11ff601d90f2876708d485f42db845e0b6a1d0c3a107650aa61d382a888230eec20847af842e28ea1f0c3b907c10f9e1dc83e6848b08b41224243845a090a155c3a705550a9e1d382a6881b0eec20642ad874e0ab211dc22b04750b8611782e085bb08bc16e43cb876e0f2a1e7c3b7079d11861de846087c70ee41f143e587720f921f4c3b907d111761de845c88cb0ef4232445f877a117a25dc515097510de28c84368ef31ebc3bc47ad8f5e1eb23bac7af0ee91d8e3d7876283df205c0f747df902e1f7a3d2c8170ff91d8640b876080171e9400547898f4a1e223abc7a50ead1d563d287548f431e943d0474790161d1a404c80b10111fa640587e8906720d441947dd906a1f723cbc8350f2d1fb642387ec8fe7211c3f9483d90a2213a3fcc8510ff11f5642887d4903f215c40f474b90ae1d2a3f7c8570fdd1f5e42b87d6905b20b441e4807905a201a402c84310091f3642187cc9037212c40d473f90961cfa3f0c84b0fc11c0e42d870290472164381482190ba1c0a40fc8550e0514d640f8534903b207429a481b903614d23bfc8230a691df6410853483df1df40f7477b8ef607ba3bcc77f03dd1d2e3bc81ee80171d2c00547478e8e002a39fc73f0015123e28b848e8923145c24844398a3210e2205c3bb0815103e1dd840e88130eec2044463877a118a8b0c5130a49148628985208a47144c29142b1846a0ac28a3c51b228d3ed610d8fb4a27f0eac89f43d5877e0f520a8c51b02a144a61d4912887af) (ReplayFast.packedGroup 6 0x1e4a910c02f0b060fec02b83af07521eec3d987550e8601dc2d380e30c120b325a7c02f244210bc21092230b060fec02b87810f0e1e0c3a087530e86205c03c80770b4e0844064860b169d4886017858307f6015c910874107ce123491187870f061d4c3a180790b52489e0b792258d26129a911c2f710154886017858307f6015c1d683a90e9e1e044128079101616a40b783470d260d746c4521f87560ebc90ec5d101460a3290dc743102e0f9c31f863d0c7601e42d385a90be6123c39387f51041486611d87e908c1485e06583d1075e0eb429b8253001a0f4a90ac62f027d296652c9211a4222e32909c5410835484619e83411799483e1428d3ea41b0a1c69f4a1d82220bf450e520b8f021e1c39f862f015204fa3f4c7e90f0d48261d683af240f16640358252a40b00e418481771439480e1d683af082e1064900c541002e094a8ffc5c5220147f604491fb802e02ea8fcc3af075218b408282cca3ef1e2411d51f58d2612b28f9c43b21810f862c183e0a3db12f488051e9892642ae03083f49a7b02442df840e9a73189c2f54d358af24572696c7990ec203ba692c56f07a1348e1d583ad1a3f04a432882ec99e717142f24cc9809a42aa633cbe506822df250fc3af075218c4166479f87560ebc64c479b87560ebc8cd42d78c72044416b82df0f3e1e6c317883b027a0d2433142d7867e0cf409e914b0cc5032e16b8cc91a3e032c6798203075607dc1d4826904ce319c0cc8d2302ee28841bc8a1e9a3f0eac1d6831305f234f468f8d1d8c8e0b9a509c57722290b5e16b83ad0756468c68f80cb19e6012c1d790a50a7215dc1438d391a3a175469e871307561c3437682fb0dae0d8459142d7819633cc16ac04b0479032e8fc8d1f01960bf466482f11a460bfc69e82ab875a0ea40c886b106b9032e0658275019647e468f83ad075234d42ae8a131a4a00f440587870f0a18bc3b5882d05aa0ff4633819706ba1a4c3588d3d0c72198c242847919920aac69642d587560eb41d483cd164a2c2458d82d505ae47a469e8485199206441ae869323da197a8f4c3ad07521ac41ae816f032233241bd8136a397073c8434d318c8a1ba433a4d2994f229dc1be8a869933025c1424a1d827a43344054a138196284c1398c669427032c1d483ad143a0d7469a855d23f2347c017880b0f021e143a0882d0d2632646968d351426129264cc63f07a215e42ba8d3d1a721b5c32f4a1d9a6a032c0b7835b032e319c017880b0f021e1c3a0862f143a34f42bc8673214e191402680491a5a332464c8113037204da50ecd3506b6065c633816f032233248fb813d08fa34b42518a13891a124c694831b87f6160c02b83e6819708e469180cb0636349450982a9143a34d413d869502ea34f262ac039027a433411d4a13942628762b7820303ee47d2509c70d0e321ae40ba827a8f2f0fdc2c18eda86370c6c664803d0ad208ec3c3862f019605bc8fb8137036a080c0fb8199010e06e405f8c988d830ebc1d482cc863700f42b4823b0f021e6c0658d2323f2347c11c83a923960c6c69e86af0ada0aa433986710c6a1914696811705be0cfc59484731a621ba414e8d38863708e406591f91a3e15a401e823b0f021e1c3b5818f18ce472c3a9879b02de348c18d83f91a5218c42c686c109420fd402980750ef7038c22b46c18b1a0aa42da853b0c720ea41b18d2d022e11e416f833f16510d8e249912c863700f42b483cd23d211e402980571a5a34a424981738b1a0fd2065cd23075a0ea451680cb0d5e05ca155c041033b047c0a641739a46032c15591f91a3e08e469a827b0aba202c3c087870f061e6c31787430f2e05cc66441758af20f520b9d1f700de0eb41d48a2d0d2631541d5839f075e04240b98a21143a287c50989b5026e0c6c063821701de06743bd417387560e7c1d683af02e605d41b1833d160a2b3416f89cd0a621b0431d80c701de16943ac85f50e5e207a1b1c3ab073e0ebc1d48ad11632274406380ef0eb21ddc3a58363054d23b65848a23067a2c923cbc041029a1c0e00c831d82120222155c029007a42a469240cb875a0ea46918a2d0e1a1c6435c80cb005200f48558d248197348c69e83ad075228b438687190d7247f48fd8cc90b6647e468f86390ace1a4c11d87810f0a20b4331865f019647cc0208d25029a11e408f8d2c8197348c8fc8d1f045631541d583ad0752319c0658b0506fa2c1a065c3ab073e0ebc1d4831d067a2b444768b19164a2cc416a86bf00e217d439187030e7e1e5c06582aaa3fb0eb41d48a2d23f2347c31c85670d260eac5108a1f04ee319c017823b0f0a20b41be865ea3f70eb41d48a2d0b6247e468f86390ace1a4c01c823b0f0a20b4331848507a234928fcc3ab075a0ea417382e521ea468c323810d1a5a332469e847d062a00e42b3823b0f0e1e14317882d027a47e40b7869306ba28b469151f987560eb417386350c8e198c69e51f787560eb4086811105ca347a8fad0a723e601340cc51f38ade0f528f8c645226147be84f91b6a3db47b4592837d163547b61c1838f1739192e327864aa3d71cfc3b2813ca3d300bc2b3830b23cf01e4426c84d0475479610a81a382f61dbc408852881a306cc36884d28107033c068802680ff06940d1808300fe009a8b5d16b0741478e39891b6950b0864542448f82ae))) (q (q (ReplayFast.packedGroup 6 0x18440d846108c6123420283f1087632ba381c03d10161e1c3b5862f076e348c1d583ad1b9e32cc660811308f6191c425813d05da316c0b780110e05373e01e880b0f0e1dac3178dcf0f3e0edc69183ab075a35346ac811308f6191c09f884b05da06d46358011003e43b26e7c03d1016348c1d583ad1b9e34746ee4dcf8f0e18bc065858507560eb4089847b027e06d46e782ed246b004400f81050175373e31a86471b9d48ce1d583ad075e0c5417282e7003e1524323828d1982356414991f91be1373e1db80cb045a1e043f0881b08c616ec2df84af1be247fc6e75231859e0eac1d6923123460ee418a8cd8a463348c6cc83bd194e032c2c282cf045a0eac1d683af05ca468c17383b9021a007c66c86350a9200e423e828d101635143c087e11036118c2dd85bf095e368c8ff8d94a45f0eac1d785c707fd48b608286c0a4571e24405522987f631ba911c0772126169a910d221006200ac653522198e600dc62d521b8b06169a02fc05f18f5485e3229126845f0c2c18a8cd48197032c12f822ea41f1abc2da520d82260eac1d68d2305da191c6ee5201839e02ea045c08b011a351490f8d94a3cf00c41e6910900ed46a631285b4845f032c12a822e9f6f044466a4de380621eec3d987550e8601e41a08eda9b7b1a4c5164db99be211fc6f14db58a8217b26c8c3ab075a0ebc1439201050908be90b822f1b0336042ae855b19f936066cf85691a2108be90b822f019535e62a085e49acb0ff476d4d498ae646a2686c5370a8217a2680c0ff18f701040c7808898ef47e462d47738ee605ea40bc6090b4d1fd62e291068c7b15242f6463b8ae61ba43364403905a198a1f3c4bd08d108be11783e71b7233f4201863b0d26482412e8d0119fa34441fb858318c600c402b8797104a20a43a0875307ca01dc21a80e30c5a114a31dcdb90ae648246808cfd1a220fdc3fa8cf907560eb41d786730a86152412980170c760a3467b4403a412340468883f70fea33e41d683a91a3231ec154869519f60d740b78191102e33121f3c22f1b72482438683ad0e320ebc20183e71b6a36446de83b7007a18f434986b904c231dc1fe823b0f0e1e0c3b5874310963b6c23c84850b0236bc66e8253023e0644006814c8c7b48243fa8d65075a0ea415486951af209841ae819118ee05bc66e83fd102d0f9e3fa863d07ce37b46b68c7b1a1a05bc01e823b0f0e18bc3a9876b1a920fe4642818f19d21214088813c9a9305bc1e6848519d2063c6378c849a1b0eb41d48a2d06ba361263dc70d0e32096c35c4817890a3eda1f3c3e704c231ec349803d102e08ea63dc3f7007a0eb41d4835d02de08ec3c387530ed60f346378c8d090a064462f4c6f80ae01e21f3c3f70b0600f438687190d720aa412e8c6f00ae08ec3c087870e821d4c1f38079091a05bc2534c6f991a1a54637463d8e1a1c646cf8da7241e31cc1308d750d721a54154460b807205dc8f34403845e36e43058d0d080618f41fc8c7b0c761e6c6a94c7b87f2015c01e83b70ae60eb41d4920d0476488437487870f06212c3a9874300f21e5c0b7869306ba19cc51686451b0211cc6bf463d9a1a36e49048db507fa1e6c6a4863b87560d8458d4403a41218f4201863a8c7b097464244038c160fdc31e803d076e15cc115871303fa0eb41d7823b0f021e1c3c187410ed61d0c1e587970d2619c433986e90a8618d42a4864504a6206c2698053002e017c1f2841d080631ea305d2091b22367c305920f8b060eb41d4802f07f6015c11d87870f061d4c3a180790b5205bc3498a2d06ba35d2906c5830ae60fec11d87830e86169c2d486090d2646a62f285490cdd36e63fa8db919f246a417d8d18a35336e43fa8cf905de33ec15582f9198936e617b8d0c9b57003400c814c9a1b1fd43cd828f1a7d34168d485a4902f1e0c3a187968fdf1fbc11d422f845e205a5a7c05702ee01e240bc3ab075e1fd467c8d71102e1504149920c902f0eac1d683af04a6005c149920e8feb0eac1d683af05ce0b942a1801904a50ee61d583ad1b4e34746af422f845e367c6888de904ba32149048db507f200f41dc8dc708421e4c3dd878904b608ec1788d8487ff025c14643b9a43e0a4c6a9422f845e0ffc1dc460b84ba31ca1ffc3ff04ba32221ffc3ff0c16097463d460ba43e09741498c6a87ff0ffc305463da4120eb41d785810b06094c02f8c768c171c4c1d5871d075a0ebc30585410ba6094c00b82848c77097463b460b87560ebc149828704ba31aa1dcc22f04ba318a117d209045e36446808db9007a0ff41dc8dab08420f2c3dd878924450ee6904921f05263522117c39f169e33f46298d15045e182c682422f8062160c1fd8057077208bc21085b907961ec43dd87b30e82206c3aa921a8c1700c4629858307f6015c1dc822f073e487c67b85bb102e20a43be85a70b5218d431f863d0c761c9c3058d0910421fd468683cb0f621eec3a0875507ce123c03c4d0d875a0ebc215842f1a1a325425e809908de107400c92038a82094a40bd21f19ee16ec018858307f6015c1dc822f0f8a1d4c3b5881707ce01e43c98435091a05bc21592031a1a12f468484a70c7e1a4c40d88250f2d2d3e2c183fb00ae482438e8205005e2d3c6d1922305261e1c3c18d450ea61d0c90f80770b4e1124071860908a52d3e91083fb169e) (ReplayFast.packedGroup 6 0x33e41ee90831f3a0a7c77843dd8a72155429b8029001e00341ee8f9b1cd23bbc18a8d810c6e044c014800f001a1184231848d095e0fd420e905d20de015c0468d7e87bb18dc08985390aaa14dc1de8d3f2146381411583151b5e35fc6e7846108c6123425783f5083a3b4c76e840717da0f7425186930b72100c29a4dcf862a36026d7c11300ae3b4c1fa848d243136068fb87ea9aff0c54115863702260ef439f800b0eca20ec3f58d09827a198c230816f1a1134fe1898d3e9ab30a647b44d3f853e388c31b81131a7e11843f587e10eda20ec869866510aa06d436985111f2d34fe14f863702260ef424683f51f0e015c69f8bed12ca0f746ac8463095e10747c7808d0b72438a6acc7eb0fc21db441d813d244e198a69fc11308523e3c20e84af094a118c0b78d318fd6348e3b6813c9a1312349124cf99ea63c0c14f8e78999f12342514ccd885e0f2a662c69123bd32ce29c853708760fcc657c0170835327688b83ce991b191425e9130990b0b843fe83890cc931fe2b4803d0475318e2b686450d5e19ca62cc105017d315e18c8d8898a7045c31f846298a31ba440dc5730ce905f6120817d0b770a3c14e8c9d0f3632f20bec241011e05f4147879f1a890a962b985c50bd905f61d5817d0b76333c17b8b1f06c20a922ddc3ab07520c3c58f8379165105f60be828f0f3e34fa0bec0cb07560eb41d482f7051e0a9423d8485090216ec18c817c8b77206c14e85ba903748bc6ac8d4d1aa21dfe2b98d308b7737c46c48dd91aaa1914358839f10350ee63588672873f14e433942cf8d6219c2152c79f199909060478cf919fa32541678cfb054a3314120847b090a342468c86450d6219cc29c85731036345414b8cf684830be40888cfd076e032c1d583ad075e0ea43cf8cf706c22b3c582824104ea09cc6c08d1118c60ff44258fbf0f6605bc3a1835d063f1a4c2d442a5811e0b3c67d8cf9054a0bec1dc42a5811e0b3c67d8cf9054a18e41dc42a5811e33e467e8c95059e33ec3cf8cf706c209d46c083b701960ebc1d58acf075a2c1418f8241054a0ea458c8c9518a608b41cf91f9020a34544e785bb042e471c08a82e10f421dfa583c42b0f710ee61558d18859f33e417780cb06320eac1d683a902fb2c141bc8b06811f023c0be83b9059e3252428c43b08a10b3e69183ab075a0b948d182e70022043400f86471a32342467e8cc508f600ec31a831310a20b3c31e8d1490a31b4c332883f018218bc275c1b521a50ee61d583ad05ca0b9c008853b21490b3e242803b07560ea418986d719562c8c59a883f06f648520bec08f02fa15642b28d9f04d633f20bec08f07560eb486d855b1a3a34641358dec811f0b3c04785690ace0ee2047c17d104e13ac646885118ae13ac413817d191a21446488d23196611ec0898c51007a0c5431b823b011e1e1c3c2862f105a373a428cd2310a231fc6ea8caf062a11ec0898c59007a08ec04787870c5e04f409f816f02ee06d466e8c84995f1e946f64c7f9a4631fc23d84850f4a377263fc03d1a4609d4657831504761e1c31780bf036a434c0a08d7f02de05dc63f803f0112363600b80bc995f00f48768caf04761e1c317813f19c706d405f4cdd807e47f266ac011003e02ea657c3ab075a0c2417386471b192146674885104ea3352428cd2319c600f4181823b0f0a20b466e8cf108f218dc4288caf19d933761d583ad0c8e0bb4660c01f002202f2646c827191a04146484c8d8196330407184eb007a05f4691830904761e1c3c2862f0ea620b46d78cdd2192323423d80fd18fd3236065803d01c60c2411d87870ea636bc3178c8ca1db04349064c8d861200f407e8d2307560eb463f8c8d0226191c09f82ed036a48d2864cd23090a03f463f81130c6e373e09e8663075a0ea41a0834916f13376065803d01c60c2411d87870ea636bc65c827718b53306275803d104e05f4691810518a232cc648808f18af1e94660408f862a023a50fc56b23511e961d583ad1a3913ae413817d1a460b3c6cf8c571b32336401c8cdd143e436c6e7808f847618dc23e8113077a032c116839f0f021e1c3c287e10c5e20b4230846321a604f433186650cf6055c35e84eb033e0824390869b2192212402a87a503de1cfc04784ba9b9f038c01c8ca71b9e032a86dc2cf0771373e11d87870ea636bc07e8c729b5f01540bb807499bb0c541dc4caf875e0ea431382cc995711f431b90da904f0eac1d691a28c7b14ec31e481b87560ebc1ff47038c6216d20bec3ab075a468c0be461780c23402117c6950cc505f69188d2307560eb40be8ce3192208bc23c8616845f00f41db80cb0b0a0eb41d4822f18be01541fe884b0f621eec3d9878b0eaa1e243a1824500f2202c76d833b02de1a4c1ae8cd4845f0eac1d6822f0c2f3474678422f9a46338c1d583ad0c6e1c0c11782e5003200fc07f86168e0700fc01e880b0f0e1e143b5882d079a198c1fb869519ba335407f80610c2f065c044417da46200f41db80cb0b0a348c11683ab075a48cc40587810f0e1e14317876b105a1c0c24290d510960f341fb8cab02fa31fc6d7803f01fe0184044816f032e04f46bf810d0d2a0bb431a866282fb1f84089863721a604f440d846108c6198c332820902ae101435e84e9104e1a5430b817c99571f84065822d1966316c65581130c6e)) (q (ReplayFast.packedGroup 6 0x1d260308748a47301dc91bd1090f25183e40988330c1d3a2e7458f7d08523a1a745c42f08423a2a91ac097017948ce00b8088a0e7414c83984231de548c61b991d5035e0302917c03107fa0154202913ba27601da915c21f03a148a621e9106a44f01841f9477d8efa0f2a912c09f05113bfe23e8efe85af0c3416b50f3842a43ca8c5c211231508be2ac822e8973136c25c4cab862632aa4a9c72112a546ee10891baa2bf08648af4b4f80722d3a741c0371d0546a62ad91a890830eac4204e09806e38228d8c0cd2361460e0d091828a4b144c2924a4b8ad2489240ec15f1039212e1db884a8a37146c5255225807a0f2a7cbc55b1f2d486625e841ca42b42f40a7520d8082063c0a6520b8b12162c38f52058cfa0c828fec01f0022040c0e680ba89a706a426951f780d20fc28fac59107e545ee03282069e9b11fc2428f4c84871614121451f8a3e035410347e584660f042cc80c28fbf20143f247ab8f561f7c594812f14891f7e09a813114411eae5038a7902662a723d4c5d10146141c20e47618be603243d587a90ec21f7c419917b01dd477e2ff8552a2bf031c8e4915ea38f0284262841ca35f025c14551958a364652533c221076912e625c8adb0a45123e19f833d14cd0b7e31c82de85831ca410a82c1091d46a61fb9152a347044c62a4b4f861208ea1dcc57b077100b60168b4e8c1715741849205000e182a684c0391a11464600c82e8a2970afc22a513b8f161d3a885c11d21db01140a647ef807a1fba873c0970511438e3aa87c6a1b70b0c05e50d38c5a17aa864d1911db5428e29c91aa9f7f007c0a34f9787fa1e4a6f1c3fd1bc5314633e881e8afb191c62844b584361cc41d090fd1f690f5e2be83d6836f10b401b81b701ce02ca259c4b5096643827c9c5c70bcd3e2e39691649ec744dc3094f5d855e094a629c4b118a53c0608e82ea9dff18dc6f690d29dfb113c164844c9daf44ec34d476d8c721db42b283010ffa0444332838905c136d629b8db49d07108c1e74e6d8a860ba2691cd230f75399608e8e1d8c8e0baa70bc00f0a72429a705c57b2229382621683ce9be304740a64deda29619926eec0cd235d37666ec82c90a3e113a6ecc51f0899375689b86149b9f07442854daf823e11aa6bfc3c52215342618a823a999f15dc8d54a1d8b8a105a4b2c6d103660dca3ffc06b0ffd254e28984ef0caa149447ad13b0d31210639a90e6903b0d3c198477da322169a3b3c05904851d461488e348e9b1d3417f83011c151d3670683151c391d262c683f28cc71524145465d8d92133a2ebc5c70bd9167e2e385e88adf18b42f4404f8b8a106a026c5d10839010e0248043009e01341e385790aea15bc0548139827211f42cf8ef308fa0a7474a459f827211f429ac29b05423e7a287c4ad07ba1ce438f4407832a061c10341398272101a275c29f1e0d118628481a90a21100e284851107bf06a426b43dd895a1a1425241398542100a054c00f001a0f74054813907be101e73d829d1cdd10162c2805504850f7e1ef840385363c121efc5390aaa14dc1de829f1e0e18dc1ef8efd07e60fd46598435091a3bfc2dc842904562fb44b287cf0e9220b43a2877d08ba167c25784b10cba3c04369850887bf18dc1de858307f6254c5f684291dfe107420d84af086a0f943e187bf105a1d1440e845d0bae123432e8693094508ae04685b9080d04e670b8e0b053e37d2054c5390aaa14dc0148011001e003409c80a9045638943318df6845718dc08983bd04560c541ef8e0708061184231848d095e0fd420e8dff1c02160c2dc84b10a6a380c41687690cca434c369850e88070c5420143df862a0f7c201d22b0fd50f7e14f8315045618dc08983bd08c2118c24684af07ea107472b8e5d0b0602342588d7f1cca0f7c5f684050a6a1da4275850a815314ec2aa85370152100a1f2c58307f6015c1f24663862632ac0dc883f0c5e434a054c313015104f614c8f628153044c1de813d107e210431780a8827b155431b8113077a198c349874d0fd61db4054d0d3027a1d440388b4111ea02a4005475181622fb23a6c6370226333c23044038c6e044c20183130e9a08ec3c087870f0a1f84317882d1a111d36189874d0c6e044c3f58461091a0fd474483fb16711d3618981130eda1d3409e81771d0a1d4417447658d961bb23a8c317064639fc206c5852385100e2018301062a3a0a201c6370226100c09e87650ece1da43f087510f0a1184405848d07ea48a4744440382de18dc089840d0fc220ec8fa86628273044c29d85550a6e00a4008800d02723a5470484031d6a18fc17e8a1d047605bc3c087830fc21d0c230848d07ea12a476b86931b03160c1fd85a88807044c74a92051d8a0c3c11d87870c5e100c09e4d3f8216081a201c16f05d20d4425641398226155401483bd02723e7c1878f9f045639b4201823a881b118424684a4827304e414f8e268273044c29d85390a6e00a4008800f001a0ef414f840d08523e4c20e841b196612bc21a8f8b0b060fec02b83e512a61f1c3e1876d00161d14054845f0272123467cc16f0949103608983bd17da25941fd8f8b07e60fd421d8435091a3e4c04685b9081a1f4c3e7876d00161d1402a807108c23d7409e863f1eea0ba419183051ef1101e214840c88071e1c317813d16722d04038920a87bb) (ReplayFast.packedGroup 6 0x6628d1c72b21f7086c87d45af8b5e16ac06141418ad211ec8d1413b8282001409d52f7890211ec771520f8b12483a54fc4f109b62a7a655c55f1955077626d81dca5bf15a496f52a98baa4aa2390c7290e414a2e30c928aa40b0d0490252f5805e202a939c6c924e5497e348925ea453172491444b38a2a12ca75ccec11d720fdc75b4dd59baa49aa8fac44123e94bce14f8f5e9ec34bcc14f82991ec14bce75082931d0d4bc64ca899b08b626327f1cf9b1fc63bba740c2a1052e0a747404bd197a62a742708bd0a5df15d41ea52ed879e3d962808805900a1ed2274c4e909ea30f2752cf6d1d4a3d9414a8e8d08f23a52752c29b051e3a9423c8eaca5d72f141c88ab09edb3db4147829b1d413d8e3968f631ef5458e39691630c251eb63d692c88c1f1cb43079160a5d3331425352d585363aaa8a3cf771d860a447e74b9da5aa0a6414f8e1a95272a4c5ce505f9bf60ff475b4dff9bfe0fdc7024a0d87fa0fe482f47ad8f5a28327b6cf61052a3a1a7b2cf6d1ec211e47b2404fa28e013a973c16b094d4b965bf91409f3b15947ce52e39e3e3cac23c8f22a5c3157484152df8ac2156c7cd52dd8aba158c2b4904ea04f4b74242847b204d4b7680b847d201d4b6e31c8664a5b318dc33252d7895a128c0b0849ea5ab37e41498df69fc70a447f147519c0e1d447124e6b9f060a3c7ea47938f2600c473552d380ae01547dc4acd8ca22b32968c56304754aa62b0910e973b4b445504a8f951e2a5c1c28b9c841b08349544dd58e5a3752968c38517454b3e2708c16951f0e441bc8a8ea55706640b084a2a5270d0494951658e5a4592954d2ab25514b361c28b9e88d7048c23551658bba4592835d26b0b42375230ac5a10c29123e247906b069228da965cf4708f23cca964c72f074128d619f8349146944de7bd91370c214b1e1fc8ed2a58b08cc118827aa58708547c551698e6243ee8b490fa95270e441bc8a92a51f44fc947912a941b1cbc309420da556084c1068a0ca0d7123c5ca4b158b9210f420b484f962a41ac4278431085a41021c1d0bf19890e061c08383154d1c8639587208ff3138c3fc4b81966a0cec5c052c1843614a295dc83d0db54a86074916095cb4aec5204acd825211ba4f4c345067e2b324efc33715c927764ef89dd13d1277e4ef8345067e27324efc9df05511c6e950849e8b0f057c38d405980b2161a95fc03f01114af61f6806ca5770d1c59244398e221c5421c52b987ee486a390c72117c54ade1c08b9ca56b40bc760842f20254ace08f8148a56319cc37552af88463cda956c64705d1319e51c833f14912e665cc8c668e37019c38d52ab8436083c10a8a06a4a7494c5984a958b220fba00dc01b002e0034126816700d90dde1bb838d071e2a52954ca4704122a82511c349068a288a5c3c345170d4a6e32a904ca51715ac945471b8e3a1c4438d870925354a9e2e4841aa54b413483f83f720b5415e82b83f920914a8e04a8093040d4a8603283f2a53f172c144529d813e081a94dc59304a54a66506813514514a5e0228fbf01814a56279916090b713840cf885aa50b172c143523f868e4a12863c047218d469627a81c0a303164491f43db87b614a48d291808ff314648c186c30ff14a4e0aa867d0ee54a461a182a8a44b0dbc9128370a51f06bc144528d8b82179a411c5cb21cd1fe63fc8822a51716242da52898b8217a28efc60323bd4a1e00a802101814a1609986590ee54a0e124806ca3bb01140a442c182ae0b048ee847d03453e1e7c383f91f014a063228672a4ff0034129527b8e4a49ea0e9c1a903a549f6070820691eb1ca432c84ed11e949ee2798520a4f3026c1445277a24e135a5fecc0f17fa196459f4c2f985e19645a547d9a3061f648d8443989ae07e424f4159819a056421c467f8cb60aa221cc3db0cfe10e23f8c16b0fe123d647a8520a4eb0f2421952738a0e45ba3b9c7730d3149c63948528a1c705ac1994e27a1c6389c54150e3825e04c45ab4e2782662b023e2c0570636438c03b474d8e9a389a3b3c7c50ecd124639284ef22c110e6248843897330d2419e8b98a4df087c28f526d879213ec765520582aa4812935c72d0a513dee396852095470e5c551484d87fa0fec7bd4075909a01d2934c03d079d499e02b8f8d2435499685e816c8d3719f41a0869aa2ab1cc48aa5095a12a3b0c75b84211d75161e2c383e8a4c710843dc5261836606ac237525f82d60cc292ec0190111496e01780351c0d4966734904f07f2417292bc7110e121bc2074d09f01d11d9e2c38766a4ab41bc7778423209d1d3611c874d1c320bf471f49dd93ba0cec4e8525394920d1c5f252519f3638941fe8f82a49f40bc72483fd20293e467c18e9308463e4276bc7291dad44262ed8bce9efb3df47c88f83083e3e62735d10900f9396602a92389c4f1d3471349538cfa254a729ce591cd60fdc729524d80d2126c1fa524b842a19f40aa87290a5220443b787a3108a48140bd83010d3149262ee80b11cf5491e79a8f4d1ea9438633e815521c149163949243842a14a28fdc00d23f5490621087928f8b1e3c3e290eea47f110403583f2a467003c919523d87f63e2291dc13302f540de1fd83fd206d3e3684980769daf3b5c294481d848e20727bfc6b109593df67c68f7f084a3df27c6c42108563e3291cc0312471)))) (q (q (q (ReplayFast.packedGroup 6 0xf44696c53919660f4c007804308363ffc7fb843507f634b209cc3d71ff64d2c09c4d5fa24e124c6af8d7519fa34947fe4d759a4a400a6afcd5f07f63fe467e8ff49abf155c893848d1abe33f46ba4d5f8aae357c7fa4d759ff2357e7e9831a9a8b14ec1e84d2d8aae3fdc7e983e49a531d041f24adb885210c456d4d1f8c8a33f625e846e95b70f448bb83d30a7238f471c800f0086486471d4a55861e0bdc78e4a0b8d0e4c424dcc33d0f590d6639d835887070e0c86c47fb8a72152433a4381813243a21bbcd2906ee0e0454647dd96460de459a468988fe382228ec51d0d111de632582ec897714ec2f2443788021b0c0d0918309761fec0ef87dd086d03c65cc8a6a81d703ac0ef80f08e470e940aa87788977458456d84ba8def1c8c16289b90dee282c05582bb143229748af84f514a929862ad83fd23cd20be29b85430ce91bde15d86f68e470b1c52f46f794aa28644178a63058a0b1c4dc8a5f015e1c8c37b821914b920be41782c5137120be163882e947f06a4939850703aa4ccc0eb482f844244a452f882f06ae2982417c727057628642fa8a3f22261ddc41786130bba295251fc27d04fe46e451f4cd9850a026c94e4ca7818e17d46968834992b1cb48da4c7384164622617d02725c52ec698c867f185d24ee5668cc4912b24f449d802691272254449802696e7290c5bb8339164d2b7e2d685b10aa516ee2dd8c94942b499410349078e1e127a413ce93051e3aaa3a3c2a11d09197e1c9837917610ef62b0855b0aca420a16fc55b1f390b762a5853d0bc90b6e2a085390b690b6611a930885a720dc0e842459ec23f547c182911d9d022e0458cfd053a0a3c6d1879b1a89022e06583bd1abe09ac13482671b3e31cc6ba858500aa0c64122878d0f3a0b4c04582db05ba044431c8cd905aa369a045c08b04ce35d41de8d5f05ea382c6d342d38116032c1358d9f0b0a0ef46af82671aea0c641348c7300aa09143c6879d05a6382c6d382f505bd022e065826b1b3e16141de8d5f04ce35d418c826918e60154122878f104e08b465392210116241c16987470776365413f921f1a890b4e065826b1b3e16141de8d5f04ce35d418c826918e60154122878d105a0b4c16c811119b20b546d386950ab20e1c32f4907994e022c1349221019609ac6cf8585077a357c1338d75063231cc02a82450f1e08b41d5870d075a1c6448387470222336416a8da70d721a545b943bd877a099c6ba482784ce032c1d683af075235d450a83bd1abe0c641bc8ae0877b032c1d583ad1a3e023c3d288271b32022c6d38cd9077a044c23e8033061a2b7c1348c7295bf08b402a817723d528566ba80cb04060eac0fb83ad075e0ea456f8ae906320cf46af8a15104e09a40cc474988761d229abc213042e26ea0acc5f702b143f604b90dea00315ac31385e688c7044c23e863708c53c668008f1d08f23c62800c48508f6400203ec07d21fa4b229aac07302f1442e8e781a72236442c0ea5349875e181438f41b183624d22992c03f26494d4e0978b54a6a315cc2f2534f83661b441b8435986b208941da534d9bb611ec6d2534b8af20f429a4c1ad004d4d1e100849ea68b07ec26b53438d92135a8bfc1b322fd1b3636686cf0aa54d062498cdea22f159488b4fbf801e3efa99fc2c9017d4cf602380b88007146428a80028ecf439c1518766a677144c60c5339806e4c7c3e483ca8c3b187438f532b996a4cac6568c5d0a8647a299bc5190a2a02442df8410a4374c8c90d9326a66b124c6e0533381324cc602280bca65f026405e532d862a4bd2001c7c10e821f343d8840b00060f2a98fc5190a2a4c7a995ccb519260d8c65653278a2a144c993511788f20f3488b93298a2a145c31b845c8fbf145428b863708ea4ca43ef845ca653145428986d508ea1402992c099004d1ee628a851708f218dc99287b8a64f1b542805325a22e1172991c5190a2a16e420443e18a32145c1f0532184d6346a98fc08d08154c7688b931b8a2a145c089845ea4371ef440051c380ae0f8a845c2771bdd3f4e3a088250bba486a6f1c58500aa1ec46f1878b23853f46334866b23bd3e1e1d686870e3d0136051804c9c3f01ac70f4e2f8d0a1ae2710d08b04a52fee5fd831505fe3c5a5fecfd11fa60fec717484d97fa21347c34e1f8b320fca5fece231c3e0fdc7104bfb9df60c047b84b398c960b9a32bcbfd0cfe2ce432b8bfa91ef23dc4c889b10cb2241247bc67f131e195c47b467f8caa19fa324c64d0c921c7a98ccc1f1682195c60e5317885a3e5a98ac6430c821c7a88fc57b0ce90336066911ea1f71cc487d53138ad616d23d3c6830d02154a1d0c3a103ce1e9c3b791c0a2931ce48a486810cd21ae28b5c21722d54c461a99174a2d745ac077481d8d0e20728e0c211238101f639691b680f71054224400180fa000403d47fd8aca1ff431c8deca61f0fbc54a85958b2a1c7a986d20b0b694c2e0a28143075e451410381a523314c2611982b8a5f3096c97c528381024a0a032c06507e118563938614a60f45ac076530582be066209bc0390476433409b530384ee09d40cc53018ada16d42a18b329743150c2da4b1f97420e2c1bc8b1e97432e8459452ffa5fe2c941c98b3ea5ff0e2c1cc8bc29af314dc6bc44178b9a105a97ec5c30bcd41ae393906aa5f7089489452f984ba) (ReplayFast.packedGroup 6 0xf144638cc511ad22d61e083c50cf619f445a4d3da576203a64ec3c10786113422b88d181aa1122064c0c9018e2342629ced9085e18b48324997889621f4056897083ff07fc38f4963807a15a420f8c9d18a5255e343832c929f49c446a494b834e0db2232c5170a2a1192005c00b0fa61042074c21901d2148a4a3c021002a48024a2cde31f2d250e2b09240928317d42f988d191a2457c4b1493f8bea17cc4c1915f11b924f691b80789273144442744b1896234f248ec70f0dd922b610b88ad01de031482d48ad8f5e22b2466c919198a265a456d0dd11a51b6e1d283a7118d183e16380c088b70b14060c60f115a24e493888cd0042152c1df801507860f14144845b128a45fc48e8941127a030413f83c901623a8222dd271119a116c49f89470c1e22b41078025003a008400a84e10a4620343eb86da88b7251c30788ad041e116c93888cd0896252c49e87d98bea4592307c94708b6183c4a79271119a0f0c93989450fb224fc225894b127a17d426e88958bba3d8a3ecc60f129e49c43ec88ef12391f6693888cd0786183c4a79273128a251c012801d0042005444a84dd0fb123be010854b10df0a248dc485389b61492245d3470891116e93882cd004a00740108015112a183c4a7886f1ff2214c477893f20b607ec0fa82011272122422d894089130f0c1e2934288b7183c4a7894709b2086429188110fda0f24245880f0faa0f041e289450a1607444ab812b0e1e122424f845b1285255e307894f0e6a1bb42ea80af24e9122e26c83c3078a194c36f848b09ae04ac6e748ef928e21bc10c9271119a0f0c1e280af233e3ffc3ac827f0fae24748d8918290a73fe43168956907b086407646dba3622252307c60f0bbe24f2307c941128e183c4568853206a251426f872520b21484407883d0db5214e4a3872520b213644a088530db71b6c32d88eea53b16cc35c485389b2251c3928853102a148293ec219239347248b051878bea458a82cc3c3078a1afc8c3460f8da6183c31682dc8c1f49f482c860f0896252a82cc947041e1c9449e84ff24e223341e183c5127e458440687d7236241644a2527d927a06d43698021077e00541e183c50176213c2869059a2fe0e2448e460f928e083c49e84ff036a1b4c93888cd077e0f041e183c50bea17643078939071224748bf850d20b20fdc8255271857a46224abc3bf0786213c49e491f87860f1448f917f12ad49961ce89a6a443244c66289928e4725a43918cc51219487e3948520a3ef47dc4d2872d135147de3938729134544a61109128916b229466288b4a3d70f0c1e2865ca34317cc7c55189857e114e8af84528c271764309515f8c0e457a8c3c91d0d7a460e8bf8944a2bf0f041e180df089143260fc81f303a9416e1e083c30bfa112272fd0c9095a153c29e866d078a0efc72f88f720ed397e2a7853d0cda0efc1e083c5031e397c47b905b07f24132891c3bf078a116c82283c912e1438e491837912791bd687186f51f31438e147829d1fc1432681a90c91332138c4b850c9a06a13b426d896aa1771abc599503583524682813c4f909c62682801c3fb20693fee7fd90030c5a3f4a801c3bf0786213c4b34fd38a7a152c1df83c31fa6259a7ffca85230e37727fdc1051ff3008400a80bc9fef037c85d4ff5857e0a227c8c21d23ad3a2e7458f9083a708740e94fef8ae617a27f6cfed062229527f6cfed1e0e0bec77b4fed85f20c4c7ba4feb8e3e131c6ba4fe98dce1b8438f4fd38bd2213a55ec4dd09ea13b455e4dcb885e108c6e54fa98b82170c38f4b13a54649f24e4c3911391283e7138a0f026a28aa51cca3916260cf419c8b309f074b7496f8f830aae3e027cec6690cd6154a589ca2b066e292251ccb1314720d0c5be4f7185120a142e783709d573c0c17c8f72948b00ec1e540cf81aa033c20d477d8ab616143be46f78dee29123f7c5690fdd38f61e9804307a138ee2ee84f522c538de2e391ae9c1308649384da78d22438a6ccc3fd21923e5a6b1c4bd1599351609184bd08d633f424b85491b4d215e2cc825b21b2094a40bc43b23ed02a621780a908523fac6cc88571a8a02740508017001e022c6b188171c6e34fc1038185063934fe08381932465215e2c285831f52367c7f44817805610bc05484291fd6351400b8d990aae205c25284a302de1a4c42b8fe908760fc240bc42f015236642ab802b091a205c21780a908523fac6a2809d0142022c6b1843b093634fc2274d459b32155c21780a90116358c2188fed08523fac6d18e091f5216146a28e370056015471d848d1c7a205e7f483fb06361f143a080e3104a205c22b4e3d9b4610ec24c92a7089a18cc38f4e3b8116358c71d83fb1fd210ec9878633089938ee25284a302de1a4c8914e398d3e128a6a2c0a9085e09a46a24e09815210bc12a8d449b4f471c1034da38b9a130c20e4d9f8876387a6ccc0a9085e3fbc2148feb05323f043188d95057a115a6cac0a30ba20a226bac64908dd106604e843f0831357e29c87029a8b0a7c7b84d2d898a071428540a981520f5c8ad829f1ded2b6e659843b214e0034007921307e504e621d83f2815302a400883d28153351456d806f07ae04ac214842f0862175405381391a4a357c1e8934b07a602a46968ffa8273351456d84290862357c56d812b085217540538d250272)) (q (ReplayFast.packedGroup 6 0xf0c8bf88a9003a0efc00a91e1250e02c4750829708650e961e282dd0782220426742dd8746077409a854f0a7a0efc16e84011332247c1d283c90cda142494d89a08803077c16e915f07460774010854b080224ac4ad83c9090e139c437850a89cf256c1e0844b00420efc00a83c52246264c66284f9117202ec4cb926c890f0e8c09a854f0a7a0efc33685092536269a200c1df05ba112c1d285090a7a00842a583bf002a0f0c2f680bd109d0e960ef905b03f60f048af854f004a00842a583c5074a1b2c1448375090e0ba21d2c1df0896457c0ee813510da10dc46542dd83be07742a7853d05ba0e94492897d0802142433984b78e6a1b2c2fb4401826a1ca41d1854f0a7a0efc200866d130a195435e84ff209910060ee892503be153c29e85f2874b077c0ee854f0a7a100449484b709ce176445b83a50be71b2c39a86730ddd0e960ef89a1072a030416583a48bb3077449483a30a9e14f42a584f90cda26842f685df0cf513e62a7802509f1139e0ee89290a16139c28443a5826a1ca429088130ebe0e9443d44b787820f14243ccc509450e960578a8485bb2664200897e83bf0e8c0ee813507820f0c1e282dd125e45fc4cd851509c647dc4d1848725e2331448a83a50cfa148440681df096e207c2f88c9c83bf0e8c16e83c507860774497917f090e4bc44cd84e30bb20f0466281df0a9e00941df903d0a1213e617491ce890f0b744d191f707460f141e181dd125e45fc4cd84e3026a13e429088110fda121c2ecc3c912b913e632c890083bf0b744d182dd078a0f0c0ee892f22fe266c45d819f0746138c09a8021077e005439491390a1620343eb927111b646c44c081df017621fc44a80ad1d9611ec0e042dd83ba184c26c82dd0bb2142c2ee84f88bb3177416e861309b211340ee85d91ec622f449545d9a2be0f0c0ee854b078217c42fa844911960ac48dc44f987820f0c1e2917f091224ac0fd8f630be217cc224892485bb184c1d181350a9e14f41df83c3078a19b416e84f90caa1764245905320f611ec7ab84fd820a251a27cc61303ba0f0c1e2893722fe14221bdc4fd09f20dec46048b1a1323afa44ac3bf07860f14830904508463b8a410c70f0ddd1fe627684e3133119ee1df83c51cc50e8e09a867b131a1c9c1d1899103ba249c3fc894f1ff6262c26c8521101a1f5c1e283c322fe261c8d888bd12f11fe633d83c507860774493917f0a164a1c7e9467b8746264439a81dd124e1b2c29e854b24e24a3c8e685f78c5a1bb2273d27111dd0e8e0ee89270da60f141e1917f0a12153c29e86d30cda0f141e181dd124e45fc4c384e711ee0e8a27fc4f3084234f493d43a38a7a152c1df83c30745122e8398ee1208610a476843a3a0da413421085ed210107761c381dc86f7136481a902683bb07744d381dd06f623044c883a30a12397c4b043a3826a1ca428981dd06f6230427f867b074640d424584d9130a1484406881f0bee49c4470448b83ba0dec46083c3078a0f7c24584a289ff0f0c1e286bb0d860f7c4d044fd89fa13fc27d899089fb25dc27e896686f707740da853d0042152c00a837b017617b40ee81b50a220efc1e187f886f72084165837a904307740da8511077e0f0c16e92870ff3213c1c4897683bb07743fc82c506f70dec06041dd8ff207748f584d9078a146c16488af117222ec0ef88b10be622523fcc1dd078a146c09a8385117222bc4598457116a228c47a83450c1d1c8e28983c1078a43cc39146138a7a00842a583bf002a0f0c2f488cc83bb07741bc860e886f086470480af16410b0e2f985f5121e457c46b41dd88ae077c16181dd24e210dc2f985f711b510de8fb8437130e26644cd84ed1ef6204c41991bc83bb14648fb83a3026a0f041e2896712e225cc4a0896b03ba136c36189691ef633144068c51121910de30984dd086d184e1d1813512f61fe44c542c3a3ee0e8c09a897912fe26044be851303ba136c361890f0a4219f440a88210bea49c446941df87820f147fc871525ad04d609a8613126504d616183c3078a45fc09a85091ffd04d61e283c322fe26744d28975058626a44c784ed1ef620343eb893f026a22f44c1840122da077c8b248bda2be23ba309c9a512ea0b0c4d4898f09da3dec406893f23ee04d4825851307820f0c1e28613136249cc4ce86c3103e19e496b4613934a25d416189a9131e13b47bd8813106624fc8fb861285870f0409a83c5058626741e183df11031c3c96b42c3934a25d4440844b1306263c27682cb01823ed440687d723620b0a09ac88112ea263c832850b133a04d422589831caa257a09ac8bd20ca26740cf88dd134a263c4ba84ed23ee070409a82a8a0cb22f41e183c522fe0e1449948dd917a02c44ba4881910226944ba898f09da086429188130ebe02bc8cf88dd22be2a144c144cf87860f1426b8461099d416685a8d80a0970e9c93888dc9fff153c29e866d12ea26a44c783bf078a26c416e84f90bb2398e83a904b08f2420272ac3bf0786138c20083c92079393e7278e5507ee398a161c2c311b9242e485807310d1122e1e083c3078a1c3c388848a9ff30f041e188d0919b43a4427467b87820f1433d88cc992b086464a4ed9a4ca22e26e7c08722810f6e2fb83da92f70f041e2867b0cfa4882487c3c1078a243c662897a919b19f446648d78782) (ReplayFast.packedGroup 6 0x4d41d1832e826b0304069873b058e053c09a8a67135a0e7445d414f8a9e0b72012c3c101a60d4c3438401103a450c50580210a9609741648289004a4c140fa905b089d00962a780250a7a00540a78e65237219d21e0c95d08a6034c1a983c1078a3314243801d01a60efc1e083c5031e26349788c2f2032403c35783f72049121e06991430a9e00941e183c5090d114e069914306a60f041e28cc50a9e00941e1895d08a64bc4243d17f05d5114e00e83bf07820f1480c900f07f2391200ec01d09fa114c1c5890488a70e4c27e40c9857e236200ec0c908a613f4243801d01a6139c44c89a310fe128415e821b0e62265446d83db07220de44c088bb117a24ba273c0c9059213f4244c38b10cd03260718021002a02f427384d9091201bc0648457090e01bc27e80210a960efc13482bf051222b43ad875f0faa204c8f1898b015e0f247b092748913139c07184fd003a0cd406980210a96115c2d982bf089e0a2482d81fb03ea0804244852106f20e4444891b9110d1486010854b0512034c2a780250a7a066428591ab23720bac13d91432121032627e821712e2032488691e289cf00540718021017a13f41d8854b077e0f0c22b844f0c5a0afc82d884f051207ec88e90e288a7114c273451ba2be0b32229c0e30c1213f41d884530599139e304853d0a96139c43e85e9057a00842a582891316121c082853d077e00544b883c9214a0912273c60909fa086c1bc838b0722139c15e80210a960a2447491b91145139e010854b09ce21b4437886089fb034c060835909f913fe1ac80d286f7034c060873b24e20dec09a8a671db113f6307801d11320304162885f24e2222419a84fd112231cc1c388872252227227ec60f003a226406080d3058a217c9388889018e17d439d8335026a299c44e87db110d139e8af8487003a034c42f887510fa21fc250881d24d621e4273886889f31fcc8be44e796c645f2243c487058a133e22d80c0890f21c44ad845b24e2030446782c7192a257222dc38b11e1070637485ec803b00740e0845a88031ce494e43a59c5e12921d1c1f307690dee495887d11b2268c6398387117244a44d3401da4e2007216ec02505d50b2e5ce8750844f1c44377414987fa3f5a00ec3c1078a00746628cf8803b00840a4854b051a007400a816f01120cd42a78025077e15141e082ed04a6089c06082cb06f621b4438886304fe0b741d183191f460fe47d243a3877e0f047e183f91f810dee19a8149044e03041658339118a0cd40a4822701820b2c19c801d0a8a094c012854f05da00540b7808906f601cc478437b8042152c14682dd04fe23a216ece2b063238a2165c01d0042152c146801502de0224484890b10d2231c16588a5017209fc0558df8859714f42a5912912320b1c2f3891504fe176c71a4227867a0d0c47241dfa13e1eba0e0c343067a05bc0e0414982de052419e834303830f141e081c111c9052619a80d324e2030439d813514ce05241da822711660b2c0ef82dd073a221216ec0c7073a2382165c0d30e760ed40f9854f0a7a1a1c0ee825f0cea1ae20efc33524e2030409a80d30e76299c0a488b30db624440aa9265078a0f0c8bf839d1342216c163872d135907763438330829305bc1e283c10292070666284a48293153c19a81350a7a19d4012816f002a0524938801d077e15141e282e904a63c2c0e083390632228c78c81311e2d07062a7802505d20cd409a853d0cea05bc00a814912322294472865b02623c7417890a51e0d04d606980c10e7649c4010854b0d960b2a069c13501a607740e08349074507061e283c303ba45fc1d280d306f6085409a872903be22cc45a81c10a4a204442286990cb2228a0efc1dd05ba473c069816f0a9e00941e083c525d20ba20eec1df03ba248a1d2c1df03ba248c01280d302de00540da814906f6085409a872903be0efc1e083c3078a45fc4b3850b026213c47a38f33094e11e4662929312190e8e16e80c10e6e49c436580210a960cd4165c3b503e20a241b941c18382136c27888b6838322e42728998833f00c449e40d383be0774012801d0a7a00842a5801507820f0c1e2819f01a6248c44988af22fe142c2518161093e1c1c0e085e905960e4406041c185ba1b2c2a7853d2561034e0cf821f05ba077c0ee8025003a00842a580151246224c1d591b9034e0a2406987e70945067e0cf82dd03be0774010854b124646e48c48288833f077c45781df03ba04d401083bf002a0f0c1e2892312ce25c41d18873017645fc2728729033e142c0558ecb25ee07021bdc1df12e10b7616e813506f619541d2437b83be25c41bd83a583be25da1bdc37b0747077c0ee83c3078a248c8bf896a86f704d416e84ef243e20444228729095e153c29e866d03be04d41df83c1078a4b5c33c89510a121a5c2ce92a485bb259c0efc3a306f60b740ef83a30a9e009429e83bf07860f1433983a5080240ec821847d1e5e472c2438ec888030e8c0ef82dd0a7a153c33984010749121e1df83c3054218b4820440187860f142009067090a3cfc27e8c5288030efc1e1847908f63d1427e862d09150e961df83c3078a40f4830847920d90b761d182dd06f713643fc91eb06f50b761d181dd07860f1416e84af22fe24ac1d284010792247a200c3c503ba146c36481350e52148440787d5078a))) (q (q (ReplayFast.packedGroup 6 0x3764292485d9bb243c2423cdd9108d164e6ec85928d4b3764352451b9bb2146a42dcdd92195188e6ec862290af376486248379bb242f238fcdd90e3d081e6ec8206903f0d54894481d9bb21b0c1f944e1958e138240cc58d23d11ff600381368ff3150c33947f3803e0a2a3f6c6af23991f6e19c8b7a8faf159c17f92da8f8b0c043fe47af8ab600ec1e747a7a1aa00ec6914771867a2e2a26fcbc709be2f3a3b0c38b168913de27b84ef09b6309a270c4e11576137c55944f7983e137c60b44e189c213dc61344f18ec213c496747619566136c558475b8a9214ec2f4462b801a363230ec62b0c391d467cf8ef305223f92397d1cd023a4274505814c8e47416418d437183661b444b283711b2a43d48bf46db862a3c52366cda706b91b0e034917a8d6b087489a81d08d2f03740134689816a02dc27e467b812e474486d859e878b026402480bd0aea17141e245478a8e163c2c6806d004d19e636486ec8cdf083c71d46558e2a1c2435c459589d2211c2da45918b22165200ac0151f39184e00a8ade8c1f005499245f7802a1b320d8c01503610b4e00a82d28be7005441b45af802a16ba2f7c0152291176600a87a68aa700549854551802a3f422a7c01525c9006e00a801a8a9700548ef407f802a01fa041c0150105151600a91988a7b00545544525802a4632290c0152279146e00a86b489ff005442e41db802a076a061c0150185059e00a816689fb00545bf44f9802a17ba013c015004d13a600a855289cf0a4c14f8e96899f39fc14c8f5889133e9c1488e9c83ff07f40ff448788e6258a22dc06b10ad114e211933880fb086c03e444b81b64a0a1dfc56d241d0e9e39892c085bf159434442d98ad20b7a168c55d169d0b0610d935684ff005415182d9228908c610a82c083430fec3e240d389f613a2054c3472495008e7f880a91d61004e0d0860901a60b6429f854d002609fc2f48105046208d474080228027068430480d3046e08d4009913f046214fc2a685e9124217740828023051e0a5474941a181a608dc11a8013227e0684162845283430b2406941478a7e15342b740d3828e0de4069814706fe23aa0a3c237046a004c89f80d305a2246a069c2c701a608dc11a8013227e0b640a39129034221ac49680c70bea0d5c1aa8931111e1c9c1088921065702bc2ee876283430dfc0698013028e088451f912905b20e9c43288ff11f6031c2fa851503421b0c1ab835506960aa4445844b11c50b461c588e683370d2487d414785b20a8c16640d3846e08d4009913f0911008e118823525aa3daa009c023002608dc11a8393073a116c4a588aa8047004c11b8235129a0de41c88935129622fa009c2c50026034c01180130aa208dc118853f046a42341df866e804708dc11a80230e0a0dbc1c388e68047299c0a340138026034c0118147873a2282011c237046a066a009c35506ae14fc2a8866f046e008c118823500263fb40a3819b9296121a069c19b1106245c168835501a60b1c4d542d1899e154411b82310a7e19bc8468902833708dc119834b065a0cac38383a281a7226c10884cf135e0b6406380d305a224d2069c72705b217d41d38237046a034c1b7836d133e1aec0cd851521c10b4644d84cf135e0b6413f91130f2a1e8c90282d11205133e11b823506ae0efe39d83b503e20db424342d9877e0af416c448989120dfc1cb88a68913239c1c288a0890f121c47383871205121e1cc837f12690b661df82d92295116e4a683871235114e4a4837912590b6606f860705b1112e108872721c10f1616485e8878718b416643c189320fd21dfc3bf11920dfc46143bf846e08d44a5889f118644fc1cd88de81a706cc069437b802a16bc30f41df83be478a1bac4930ffd0cbe2e790e685871a7c355871e83d3340407f90d700ba016c76f41e3890211ec81141a38d06166a09ac38f1575034e11b82350da20dd2064c20f09ea02b495040c189ae13443648510803b15ac2f24015803a068c06080c9002a18241bd886724e2032400a8c951189007622d81a3026a005439783b10c12007443e821725921d8428d897e8183032400a801d01a60d6c1ab80c110ce2234108807d11f9068e06482c5018204d447e41598aca0f32064c0c907160302064c4ff0192225c1c580c1002a49c44448c95058a217a064c015071649c406080c9042a49ac40c872d02b2079c0f181e902aa055c16191650e45056600a821524d600740d18133058a005443b91ad11a903261c580c1002a182406982c506ae0dea012c72d23c900861fd900a802b00541c58158802b00840648025002a01cc1648866804b056400a8025003a0e2c472815522aa23f20acc60f0193009448a801500420074064887f042201cc8dd87710ebe28ec46d915f21ba2602064c2c50782030200ac01501820b1c27f8898802b008401280d3065e12841ad83c1002a0324398821b0a520e2c40888e509f223e2064c021004a244c4c981590191005600a838b11e50cbe1c5888c8043257416384ce802b00741df8021002a0f0c22580bd058e030409a832e863b063c18e43c1934604d600e90fa804b034c1a88135004a0b24244801d042e45a400e8021077e00541e180bd065f25c43169094804b04d40128899042600748b489a285bb390c1fb8e46829f0fe41fe901a826b034c060873b0d0e) (ReplayFast.packedGroup 6 0x23d419b8b86946f0d1419d8b76891f30ac5a283451791062624781888fb71f6c52c8a29066e28da52cc33d06862c42519c8ed066e0d0c51947718ee2295a51acb83149e0cf45de4a1588424072507c125040d2736009808293931bcc33cc6790a1525262908948938f085452149c18b5e257248fc91f1c021084703491f885e108c72e428d813e0a323fbd077123e1fdc44549b7824621fa4dac4f309ea2a9a083c7251a7a458207bc10701ee081a28ec51d0e3d26c639a86f0935f02d405b8026935b1b2c4ae45938196164a4d5c591125126a62618508934f06c426849a59d1e0a547b349a385360a3c75349a1953e2f424cfc95b14f20e4c5434385870a29e24cec37907222a424cdcd43051e33ea4ccc379072229da0d5c373035622a41b746d18da249da0b3c3ad02ce009c10381250665265e1c98aba932b341440544e589e2309460c84e5156913c655e84f0932700ec737468d8d1a166a4c8c3ab040d263e00980150dd9261614e8984931b26347124075805e01d24bdc97b1eb525fe14e897e931b0a3c71a448989123d6a4c5c293053e3aa24c3c29d052e386a4c2c2971ed1209e413829505363daa4c1c2971d3d260629b914e92ff0a5c7ac497d851e3f3a4bdc28f1f4d25e67528b1e92ef173c1434975968a12d459349738b9e1c7a4b8c29b1d8525ae6ac8e9090d32374717886891f30a8414b896b11f237e24b5c2a1052e3aa24b4c2a1052a3f3a4b3c50b0cf2144244ac3ad02d6225486c4963a28e258c14c92f292c73a141498e9e92c30a1c70b828492bf0a7c491437792be0dda32fc65f173e0e1c5e7495f87220e741c28ba680db01b42f9495d8e6a1bb24adc38b072e0e64553416d8d0a05b24a8cbb906f22ea24a7cbb921f62fba1a0ca59068228d45214341868248424a6c211138d1e9e24287a69293174c274494783ee080c0cc49378ad624da4a0c56b0bd124062b2856925523e7a2b8c099089103ee2b891aa81e705dc0a0407f81e603ec01f807f016a240249fc8bb246524de44185e6926b165c35c868704a523f600b88fc9267003405e49318c92449a497c285050e003c29c90a4925b389c5078a5e92571ffc8ec49298d860fd21f9c929214a00340088e6d07e524a629b853b23220fca493c59310cd0c067bc8f6f06023be2491c9231bfe0ff496349258e662192491cec71d9a0fec6fe49218902222a48fc88b090a41da3edcb2f0fb6291a28ec51d0d1a13a2457c8af17c1246e4e889b5067a27321d2c3a509592466023923483132dec0c48be0922f08544db4915802a1952489c6950e45244673c8df507fa39d2487c4a50e6638ba486c649114b048c8934341914a0d02485d2af1e85242673a8e7b084239da1a0c34116ed241648284810906405a482d011090a40b2481c47f1e491a3e3478f351c2a0fe479d468f8d1e0ff41fb8e128d1f38441fd8f2c8d171a3c34584e8920313f410348ff9cd238cc1498e228d5b173438f46a18d421ab438f48fd803e05b247dc6a70d6e1c7a47cc3fd1d4123de7678e0707fa3bba47acb7506762f020c4c341148d01a6034818881c3026c07048f3843a0742478cded027d23be92c90371ca20fdc72b414997fa23bc0a48e3091df0fdc1fc8e328d8b17b436284e891d7176435c48e9816202bc4e048e78306063410348d7a0be3b02469c8d711a5231646285e691cb124c471c0c10a15238639986ec91bf07ec0fa81d491bb1c3c38286b8917f237445f8a9691bb0e4c1c88aae91b707340e3820691b3210487b850891ab23541c983911585235e1c989c891ab2f641ce8a9c91a726fc1ce89ea919f0fec93348cd86123152465c049246923262b981c0918f08743f348c58bb2146a461c6e310d523062ba85e8917f0e745e148bd80aa161491148bb830a064c10348b990da02f2311c7390d96178c2ec871f0c4617ec2f748b78be6081a45ac11d004d040608080f5040d22ce06186ea915f0cec5bd44f989f2127a078cb9918ce03c2456c5671a1122ae5de833f170522a632582e8914f0a546aa413d827a229c76a82911fb1229e149829f1d45132e26581fe913f0dac146485d835e009a09ece89027a3e2224ecf671d1e0a647cc4189893a449205dc04502fe0624436889f0176070c42e48a5867a0d245c648a383ea4612450c3ad02be081a209c4130d9e4d14224489f802621b40228545017522762b49268913709fc15c4899855e3652033c06700c6081a3f7c3fd0fdd225e02390ac912b0d9410348938aca454a448c01f0299223e431888d8386081a258c41f0961222e445888d1e9611fc798488d88e611d479c488ba5963d42336c09f040d190e2b9881b0ff61904321861d0bcd187e33688890c82190c30f4889974219b2361cdd90d8516466ec85908b2b37642ca461d9bb218720f4cdd903d10dee6ec837a8587376416148879bb22ce2442cdd91625220e6ec8fa8910337647f5487f9bb235d243ecdd91f2121ee6ec8fe890f3376450a48779bb2430a203cdd9080d21d66ec8cd88ef337643bc48739bb23512438cdd9269111ae6ec846a90df376498645539bb2154a436cdd9254519266ec864890d7376498a48699bb24c3a433cdd91c4121966ec8f8690c7376490a48619bb2482a30fcdd90c3d21066ec88408a1f3764287464b9bb2192a42fcdd923ad048e6ec81228a4b)) (q (ReplayFast.packedGroup 6 0x3bcc776842b1da128560a2821d0592070c05e8ba10126228447a493d87de058c59b8145117e18c40b782c9127a314c9978a14927b19c45d89033202e40c47d88e4b0aae00c402a893c966f058c1f788bf22652c2687d8c1892d3333c13d491597022fa245fc62d058e22fc48a88f491a72b945bc833b17ad22fe304816302de18c445f88d3057e09ec1f7821d0d6a07148d585390a1225a4143927911420dc245fc16307de08740e792aa87df18b41f7467983f608144d543ef917e1cd431882c9002609ec31083ef23661bcc378857b0186166c22783eb09450fbe3188621057e09ec1f788bf0e6a4cfc0b182c9089e19e44518b09089223bc6ca88f89613058c318827b117e1cd433c89470c422c24364850a87df24541f74b0d97722fc41a28b3687df0b1c47a83ee933b26749668a98932f0a1c6ca82850a92007c93b43efa67e18c40b1816f059218241f788d39d823adc6fd8e990ab600c402a858518e522fe31684e087e30fc42f644e1917e4cfc31882c9058e0afc270893911ee02bc46949399b2a24e2270d33f0c620b2432f88d3161a138405589971531138647b8d950a221dd42708ee91d960ff47014b0d961a2f2245fc2c7117d2dd64fb80ab15692c361c9839115952c2639a895d0e3e126471c406d80da075a4f9c01303ae17cc06e844e915f22bc1548b2f067e2c424e9c9f313a60d144f04ae585522ca419f8b0c9483026c47346658bbe19924f6c0c30dd920763618207103a036401348af915e0cdc1a28b948d171a2c8ba48f591ea27b251bcbcd146e2c9a519c09b0cd927b61548b09067e2c924abccd5210d245692f84a291fb060c474c86d22f10fc62bb827a87df23a44f642dd87de0fc42a08cae829f382c13d40218042053c16e4471892a2202036d08f00d908a64778149052621320b1c4ad04521a1c39c895715ca058a114c62d122a2b942568693057e0b1c114862108e2342416a88fd03fa07dc1d580cb011607444cc87ab192233b46748c5f085e2f1a47ec4ad0cd62b941648013089e1a7c28d8d05034511c62568ae50e720e942568ae5122a0afc163822905aa11c40fe81f7075607441bb4471895a188439c8d2284531ce41649115008e382c29c853b1c5e2dec46e90e70452475466080bd012a026447e927710da11c40e481cd0fee2c7a476c8ed1466290419c8b7482c71ae40ee81631c3a3564323911f04f535662fc88409a8b10fc1034d3da24e30ba691c86b223d2456572827a8bf3004c2fc85fb1229342646e895c9a0b0fac25247718ee22f22114c22911fa4cf267ed34f0a1126360a4829711dd235e92782a111ad261e4c3898c8f231e4492740dd82d20372572c5b30959294e10c919c9447497c252490595ca288c52982a88ae3024c2b840dd81ba4af2481c9051e3e240c79549738f3e25cc8d748f791f223da572cae51781008680980211c811e463c882971f9a0ff47164cf98c6209ea633c8c30dba16443b64c5398a6319c216842f2055319e761842b1d7d2f860ec82d50de5105e8ea8965082d19e616a86f305aa19e250acbe118ce10ac50a4cd98e1e166a5f0d0152056107c8104229845233624ddc20b137526ce10c820f136525c65f0897099b321b499e4c9d87320e2c5e74c73a242169a633d011084a4032629d015202210c475b473d801a0fd20efc07303bd0ed637485ea844b089439e83b48d13004c3444c518e6635e2613c58d12510a0e14182b8982f132c1034bfd90c213a206fc60701bd24ce1fa80171265037e06f82b892670b2449983f497c30a5c14e8f5e97b300c401d8e0e9307041422b497d9e220a64739411b8b96173c42d411992d2260c7614101a3ba3efc08d8119020245e24b8c97d1eed199e33389711eed2f2e8848bca8e8f0a547af4667853a1d1a330c6670a5a19825e8c5730eb619ca5e3c5851b312ea6159929e86e717d47c54125824a0dca5d0c73d14cd2aa609082ea904f1cec533439585363bba069c0d3157d0e367408826826b04d45938a7d072a2d2a09ac135179e0e6c54c4135871a04d2507c1f91551248601d915082430484507488b906e05323fbc7f71116120c4904b7b8e321c3435c490b9d160c2448448b1a13222c45bd841f1d752426484890b085210bc79745e78ae6220c36e85e6973f2cec87d8b24973b296466249b7a432152467e44cb899626da5ccd2ad0c8e2646092812113220b9a5b1c5c908392ace39986b88d5b491c5b18ab28b9317243564b8d8ff64d425c3c34925212e0e009851a96ff0e741c88b3496f7426475b4039807a00e25b1d2471e9a120483f4b398e6623aa589c43b2426489a56fc7330ddd2b1e86c8d631989264e01b8992807300d401c8e749587069c1464abd83ee074255dc5f525852ace828848320912ac62b986e3155f220c2f444bb8a9212ea17bc30f05ee3c6a554c1f303a12a9e10a923a9373084c4dc42d380260b4a2a9c21d0aa526661c589988f8b12143e244138bfe104a54fc03d2221112e0ae844a952312f429c841d003e14ec237476d8bc6178400984e88b2708fc2c943bb8f421db2005c3bb001526e62fa89b884631ca41184a85861e0c4479549498026252253bca77150a0e3c1ca8a80950f1c843928be8924311dc4909046950b2cbc1cd8aa094ef2b2c5f1838d16d529663289261217d294e1a18a5291eb) (ReplayFast.packedGroup 6 0x157c82745578aae15648294a93973e2a4c87d92b7152d2e46147829d1fa90006849800097030e2c1cb8a9696ff26347c94b79859234349264b619b2a0a245d48541249a11225afc84d02920a444914b538042213418585b285ef0bdc75541ab835610a481f448b89160c447454a95965e0e4454042b98ffe0ae406f8a9496872d0c7668eef08563ba25a1cb43209e10b483e4b43886210bc8244b378dae23ba382c3971531179e38787050bcd26e64dc8384963b25ac16583fb027923e62a1853b0b6a23e2588c55d0ab2155c7cf4b0f966212d45b3498b85423a424b5cfe312d6262c7f149178e261bb2160c2c1122d2c361608b0d0422279a4ddc20913752c361608917148d2b964f184b513ed2b663768cd913d9267e7288e4d085237f24adc0bf039a22e2499cb1f11aa423c43e45f98bf21fda26fc4df09e624ca48bc219122d22a64ad899e90df21bc454415b817e01140ad4ad78eb6449a569c0d313452b1623b900e951b144c28b8519186921c600a85d910e12a162c982529267137c26e8bdc83cb24cc59740c9819207948d248d791ae0aa251bcd4926a21aac34f8882944f13742798c3e8d1b474c49c460fa3f6183a20bd0c1082d0a0e301868c81af035c1414a1d89b2213a45ac2371169223e022888e8c3f15b430f498f8e66263a368c1b30da1285614a8fca934b24e433b908c9347268c4d24a0d837e06f473949f38be6075a4e9c24b057126e61cb899906fe2a324cfcb7f133d0b9e1c5837f07322e9a092c2e9024a0b9a4d9c39707162a824c8c11d0cee193c172474785361d1a4c6c5c7251e466a176ccc1017e46e4176436786ce1c7a4b4c4690fed254610a89b2927b091c166438593320e1458c44e594fe0e4459444db89b613945aa46cd9e0219dc0af887c89f70c9436644e389f62b442718b2e927324e41818307060a3c1a49cca851ef20c4c77c493384322742488c1fb018123e6129827a91ef49fc13d48eb8096218a46bca7906922812090c12105c922fe5128b0b164e2b4c4dc8b46814b069405248a7875a0c9c441489196c22cb45878a2713722b5a3bcc01124b90b663bc82d91f0a15647c04885892e125460b486f87560b92307c01319aa183a34cc6dd0dc621ba278c7290d310a360eb911b0519138e1b98b3081a713c427180d290d3035422646cd8d9a129a410c1fb03ea07421b4c325064e0da40ff820686ef0ea41d583768d2f036434b42278e12089a27dd0fb16ce13ec56c481d8e0e2082027c04f14391a361f5868c9037471c6a247f3832223ca0e5c1cb038a081a3f3c00f1121162e2c5887a8c9f193c8ea47ad965e2c4456c8a2913722d9a1b4c20706d22aa23bcc2d90ace15748284717837a06fc48846798c9244b2272cb5309ba2d0226dc7171686136c5a240d389e2034c272464d843a19e21b7c965159a0dbc1b6864d24c113ee2fa87ac89c7139427184fb158913460d484d08667426c33c83328e2f13b42718b5e8cf3076488d8f008c4717148e345f9a1ea3fb2270c99105d103368b380cc8357108c217906e829f08fc06581cd038e019c0a741638a8a44ba0adc1c91171053e0e681c7110901a60098163029e1ce40ad80690bf206ac2f785e30bc2068c4758c67128e0fc616a827a8357056c0a780691a1206ac0ad814f0e7201a42fc82bf04f624bc0b182c70d3e19ac16a8e0b214a251c35a800f05861b2436f8b63109e13944a888f705420a547f040698c5a058c0a7815b09c201a432a827b05aa382c35a4069829e056c39c83f10d721a0c0d5816311ba138410e84a106b209ec15f892f0c4626343bc8069126619e489787170f23213c32f4623829e058c1ac92fe87e3053c0b1815b0e7209ec69182d5128d06ae1d5814f00261e440d585e10c4506ae3c8814f02c6056c1d58739141618f440d865511ba06ac2e383f08f23053c0ad87910bf2342434f88408f23058c0a7815b14160b2413d82bf06e214243c8821d2236382c023891911ba48c23c8c163029e056c50582bf04f60d641d58739059202fc3108d2311ba06ac49c81348ef32dec21d88688b67394c506903907f641421b3c5cf06ce1fcc3bc43ef8bee135a0adc5b3029f053c49e863112d1053e0ad863102c60fbc3c8873522521f9c13d82d5029e0b245f086ed09b2071438787130d9645d44ee88af0432239c29180c510261d7c41e80af146e0de41c58b1c8fcf0fbc3c887350c62056c0a7827b05aa0afc37686cb125e04620a7c1cf029e1bca0adc3ef02c61ad40b183ef043a4c143c8912902b6274c47a415b8592058c1f7912f02b6251c10e913511461f9c3c88cf9222a382c48c853b237234f41f7879122522c7a3c8c631127a25a42518163127a18c41f788bf0f2209ec8d58537030614e415f8145028608741648013114e20740e289f2914f0eac49788f9114e23da40ec7e7103a49e44c647918f220b1c1f78163127a19c40a28143117e087431882c9039e070c13d82bf222a14dc29c853b21ce060c46b83ad1171235e0c1801311a6263440e8363011636e414b8d5108e635323c8c631117e235c31888bf04f60afc88a853921ce1e42469c8d315ca0d1419b8b9093a7058c1f7912f0c620b2435a827b1232445429b924d131924f60b183ef043a4aaa45fc62d117e0fbc0b182c9166e19c449e8657142a0b1c58689d3015e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaac13d40538026021c0ae806d0286000438983ab0e1a0eb40b782c901c601fc05a80a70f3e472c4d780fb0dde014c2f58d2506d6090405b868d00ea261a05bc27500fd02d603f815d00da050c00083ab07520b24692826b016a128405b879b15ae25e205bc07f00020eac13580b50942088c0ae81fd03ae1c4c38683af0dda139428440b5800209ac102806d059206c4331838c80ff0414043806d0002032c11f807f032209ea03fc22302ba00040fe81d7040a021c009806d019608fc38983ab0e1a1c641d782c904ce333c49786b90dda01fc25140a5852a0a846aa407f889a142406e8545082a0292036c15d000207f447980a70406373c133918f02f900060ae8223033202dc036800102ba066405a80b7002601fc2a7400184ea00020ccc00105920664146c6af260106660cc8001051a16c42d6815d04d6088c15e909b22361c1443a8b6d071906660cc80f907060572146c199000203e40ae826b010e0af41c1815d05920b6c0098143028a088c4f9909b051a005c2a38a1f07190e0e0c181ca83330004043815d04ea1ad2000c087000101b60a18688800304143fc915b02ba1fe40a2814300da03e4000819111ce06940cc83f080db05743fc81450286060c03681910002088c15e92c501f20b54473887d035221d48f883830ce20e1425191b3093d0e0e164844d083a0e320b1d1cf19f901b64e681ca80031fe40c1819102ba088c164806d0002113406a851f10fa06940d4801302c60fb406e838304460af412a88750d1a136c4d1406d859221a40e540018ff2060c0c8815d0286051411182bd258a020c43e81cb10ea057443e82c5044605bc16480e30946113446e8adf16da000421d879080034b14036825500011fe63fc881702b91ff63fe8074902f0d6c35a47f984461fe495547098e121c4437647f9830e057411182c9057a23cc12d8267034e128c43a844d01ba0b4c0288793a2e60e32344c689139a223a2c8c59107e91d46009857f13d9180e48f899e883b1aac34f888309fe28dc30186dd058507fe21e80a1083a07fa336c09f03fe173c44f40c188ce03020aec08702b9162649d90d882bb04140ae41b383664462235c6e50dbe07fa1b5c901221d0d9669890ce846709ec0ccc23300d6009a0aec36502ba0b240cc85c71281066607c815d06ca06640d88223057a0dac1d58285001e42ca1b5c18311ce21d404f836b175221da0d8c2c905b60af414382890756027c473419986ca057411a80f90362088c1648199226a251c9558161184e1abc359826b1a4a1134028854f01460b147fb8449250a1624692823508d616c44f6851088d71dd4427846b0ea1161e80881e31e490d960ae80f90362088c16482c5057a0d943568587089a1e4c16a857b033219b45b0479387ae36545bd865511ba112447584a11b2a066489a924d1356150c39988a50a22213c3a8c7f725d51ab62bb859e8b0f0d9412a815d057a03e40d882230592113495584a3009603742c3466d801e42922c3c4cd075624ba266c183046a20dc473885d10e90d960ae82bd1b2a03e40d88223059209ec6c8836509421ffc22684490b0e19b45d44365836203e40ae82bd04f6133413d8d9104460d9413d822302e60b62266cd950592133425086551255133611184cc86cb060c473887506ca0dac87c9224899b364495584a30306239c43a8365112a0dac91290af24050b6611f80cb260a44d44334001963a000416580310489000616c8963059609144b58001027a233c3c986950bba1d4220ec4cd0839155e165824507fa25aa22dd25f1416128a0b9c5370ff105760ae82bd03620b240b9801308b60b542b98b8d215e1b8c36e85570d5e09ec2c9869f047e005406588828aaf128c8e6867321b223e222dc2c90ae6088c4a392ab0d561a7c5574173858a22a40ae817305aa0e320b9c1b101f20b140ae801304460b249828199226a251c9558b9902c20db434f86af0cd611349a585510586146c36f838d04aa068c40b884f1339057607c815d0aae116c35684a1059242bc0b9856b089a43fc94484488e0b004c0618ade8d5b155c0ae8ccf08b606c413d855702ba0af485789350e662db222dc5570592116c331cd0d2625116e2ab815d199e05740c180f9044606c413d823f0196081c2ab84a322e60af416282c9215e116c5af85f911f223d44d28b9e8bf32e7486c445b847e032c164845b230212643ad85eb1e0221ec4b28ad2800325ac165813d163a2c440008d808aaf057416280f9071a088c02588630e1a1c4c37688a882bb06c4111819902ba4aac4a39135260a0af407c82c90aae2de42fc856b0d461acc55745f9802619542fc827b034615dc46285c523b117e649a8c5110cd155e0d882c50aae09ac1c6455784464aac46e88e111510e161648bd086ab027c1b28663155106c612d82bd04ce0d6c1aa834f01f2155c1c2850b06e206440288187066a088c16481b089cb265c1c641b18026128c22680dd0362081c0458a93163e0f244ce438584ce06440c3822326060af407c855706b60d541a782c909ca2f4419a85f9070a0e341b88d9501a6213c4ba45f9936643ec1c68d95109e1c12272c18703220cd42728fed0bf21ab438bc75b09c11ab6379893289cb0aa45cf84e50d5a168458787171505155e1e883d322e614e4007828907190ef61de855720a2) (ReplayFast.packedGroup 6 0x255c00d8267104e12b200dc26705aa0f5c509895704d2095403482cd039e1bcc0e481c305561b1436180db00360db422746c5808a0b5450989570d8a073c37988b50f07252c22746c58392070c15580450126239c445417b81da1d740bd46b38cfe1a2a28dd1b324ae146a173c1cf18b10aae91680cb047e0aac13a8277199201a2155c2c905560b9c36280cb047e1acc134889700d11ace065823f04f6063c35942e78f3e182415587130e1a029c133827323f21bb4173915b0116090463f8783051e354a3c1cb11019616143c187430b4e0ff44c342e787560ea417342ab85aa04141558cc90e3309dc26d86c08d671e7c1d683a9145a266a155c0cb047e0114155827b031e03f43bc814c86cf1abc1b346998d5e12b2345c2a9162e0cfc59a41bd89d2093c345413f837a120401d813f1cce0f3a272c57309ca1a622d5c56b1af21acc2da444f85ce1f741c3839316310db60d3899106d90b66000801305b2050c0d383ab11ce051434b844e85b30d6c1d581a71dfa0b6445d80d921be23ca16cc00108ae0b642cbc06907ae349413d42d98002115c10e82d90e7216ac34185971ab220ba359c6b30d4624da16cc2bf05b11b1638c84010d810da632583688c7b13b47b145898fe21622080c1cf0f2204022e0c6e9119218f46da85c10c7615cc16185c30d89218e242889281e70c24079485d8926449a40bc57325fa4a343508d48900b18b422b4753900a3ad408287531eea0a7414790091f8a18b440b481d8082063c95948179c6e02fc8e785ea8f2306343c848058ea60a6c7ba4791800223f23a9c753058a1e3e16384568ea71e441338fe704d238fc1eb8ff307fa00c440282a304aa3eac02a8585080a1e3c3c58753104a01e476d816f0d262412402c3d71fe6099c7f382691c7e09ac12a8031200e3eac03483fd00aa161416680e3000201dc3a787550f1620ac2068edb062e36f23fcc2690407099c10147ad84ce09a412a83d700d11e4613590068e7b433409d40a1814224fa0edc71f058643e40ed47378212115a385c6f303961c2c48b473580261ccc2d685b113d91c7633486128e2f1c1c48e4705965e2c640f28b2d09722caa37ec1fd15790c9e13783268ddf0f441e985370e791ade7be8b910dea0a3c14e841f1fb91a9e28b851518411a2620a83ce8cef01fc103466d900a0f3a331c69711cd186612d81a28bbf0de458d45cb85160a142a085cb075e146a113c7150e3a089c55892568b5309a4101454f859a0d5c89445478a0e1b2439b86ee89f72f240588aa089c31c3438986ee86d30da427044f984aa04141668cc11135136e13a84da89cb1cd42b686dd0bc218644618bfc89c7000422b44dd8c4a25020b6c86502d9136e12f8068874318e408888f086930844039872b06920e848b544cd8b8a3fba226ce711cf60a4c73744158072264a109c4151792084c52b44158436271a1c2cbc914ae0d0c5a243838d0a13e21a0d25f06810dc619e834316150d9e2b6888886ab427c075433388e62272193c25904e201a2111c23509fa088a192c145028608d401385f314810b4e0c181450286087411a8223002e026c2a984cc84470a2c144827f10f9080e12a806883eb1abc30f415d9fee11240fd81f50402241c49340fb850617da043cbcb0bbe021a05bc49b0955014602880fb02ba080c15e8351058a0cd42ea82c90bd61ccc786875b0cee02dc16485eb239e175411140b780020b2405b88bf0f5a1374448415d84ea03ec1a880510002080c10f801305a6057438486f30e6607146d5825b04ce03e42bf81cb10f2126c56c415d80a203ec1a88105057a057400087e70a120dc4142832482bb080c082821f057a0574192c26707190b4e8ad805084470004164838b06fe2e8c5748a3d15762e92102c0010592138c0d8c1b11452084c59740fb858a014407d82c90eb617ac082800106ba080c10f825b01f2081427d81ca840b2074199420380a206be000814a81f7099c08280510002052c10f82bd0fce0b1407c835d071a03ec142816302b9059e2e7828882bb426c88d8874824b1bf476b40878bba2f9a028c26702ba0494101820506a20c8c192832701f20414085820700a2004c164875b155206bc0438166840b080c0ae82c901f2042c38b4203824a05742ea8267066a00041648fed04060d2c1a8825b057a0414085805109c6083404382d28407099c7f6815d0baa0cd400082c9058a0af408280b709b2076410684e2816f0b2405b412582ba17541338335059215d446085eb0eb6167c2e185c5040604941a588a7057a1b9c07c81050216076455487750002083416484e3134626cc1c589a08407057413380011fda080c1a8825b1b4e12aa101c2c91a1a17ac2ba85d5066a000416282bd06ba1c1426c80b7816e2c3a0d8c215043628820aec267058a096c07c82bd020a042c0d8815d06a20e340cc86b70d4e0b24226844106ce23ec3368977225622a20d8c10b020a0af407c82c504ce06c20ccca0f033221d20d8c38d1b2a0b2422688d10e124a144548199941e217a0aec00106ba0e340ae84aa81f70c9407d415d9b4e05ac07dc355040d02de00082c90f5a12d45108ad1042a461a05ac0010959021e00082c9089a0374255407f892e2292036d13b0819014e7c685a88003000402982c905190006036805305aa021c00080cb047e)) (q (ReplayFast.packedGroup 6 0x5f4155829d197908e60e88de904720a74688423983a21fe43608105054232e20fec0cb191225146c441f78196315c6b841d78b760aac0be41d184d6074405a871883a308e420a827519f607442ce83ab03ee07f41d683a90d9e28e43578d190d1a1bb40eb84e106ed1bb6389870d075a0ebc1d484d90fb606c489b8dd50baa1b5c2fa86ed15b908e60e88239053616ea367c0010e3111ae322836283a3029c155826b02f907069a5860d1dfa110422181d11c72128c25287ff08d61aac35884e300d22364855818f117614dc2a081c1011609a40be80a71b960ea437e899c83a33bf422184410c1a4d2c249849b09320fac23588e30fe612b47bf86ab03a2081c46d926f0586004c22b86df11b214241f786cf0af615cc1c6828b108634fc03441d1895a238c1d783ad03ee0eac38984030dd2263c68e85d30f3e3dc43f381d08fe718342498efd0882126423588e307da110c9a5800108ae231c904887b00d20ae43f980a704ce05f243dc00118f623cc053826902f911ae235846090f31c5477e844125ad21c625184a51dfa138c2fe82c290d315cc29082c290cf124c90b482f905e0a741478f12905f3c1414b8ef489d313a47354791852e0a8475647858876441a3a5c4bd00991b361fe877c8c73121431c436582260d9231cc565022218e4642456f8b8a15ba347c19705a5171e02a803107fa22f42ee923889ef0a74781419990420662274c29d217111b684a860302ee242220bc5c709ed0ad66fb82a11c4906ae2d983130d1d043e27480c311061bc2080c10f020105c654890a7001e00444db414d823a1f440a68f01082e1a5c366410f821e01fc56d8ed322ee381402b934b1c7a0f4c1e88ef11dca003c00885390a762a4418a841b224e3ba421a848d115a1e043c28741105a0fa42988854829f22644b5410fa2b639e203fc29d00fe10840878f8100fe10842148ecd029e246485b414f884210a40828ecc821f01fc214918f02030f5c748407f8baa01fc76e81ab02020f5c7c7410180fe0a7c76e40e98dca144203fc07f021e000448c82971fb502f6310845680ff041405f918f207e10ac834810502023d042b0807f20e203a423d9063017a043e14e8f8e817b19140e68dc7008e02f2074cdc720d20b4c72d81b5094a03a446d84970936418c82a811307f224841878e0b1f1d03a610090690076371c07490631efe407c079895b008e3e3a074c48d040241a4249905500ae0fe41e687b10e820f8c87784351f760ad40a7407fa31e40fc2159069036a04140808f41007615840538dc71b8a372424283130dae3bfc3e290631ffa04a4328846f08da01fc9398493018a28045318c4320aa084429180e907f220340b88921021e1d2a1eec5110dca1b7c1ee871e8203371c080407f839a01fc46d40bd817a256c049807e8ccb0c542af863708fa118c3f0883b0cc907c60fe81f08da30aac3c846018ab64ae20adc2ab02b5171e2768a2681770aac05d41e9855607a226dc16721a1105613b84da81b30f1c20a407b81b201ea160c2c11619083e10789ba81af180406b409f8592027a05cc0450172132e0e482ab11190eee24283ba88e311c449841f183e2132a2c9c2ab11d116265198288846b004c10e89f2813f0af42f5809f016a466c11a86cb15bd0ca65068ebf03723c9207bcb6904f5027e11a85c7105e0eb4144898d013e03dc02885c7105e0a244c6809f23360b8c00f8d95075a164c194810b0b121b4428543298dc2142c472927681ef0eb4000827701ee09cc0b58329156612a2417c5c70512007c4c6875b05d1164e00085c7057a474456182890fce48aa11ac5730b8e08d42c990010f361b74371886109d2191c15e898c8b270af42b98f930b2647345bf4593846a15cc39985c70dba21c400a859302122dfc144800f003e4294956835104f5202e16284568fe3090414a8cf68d8b076446a44eba3de20f220cc03f01fa4cba091d1ed097a152420c846f23fa048a101c7f11e7213ac7ab8203085e108473e8f4509d63d5c1c0829d1e0d183621d8efc8703011c1c042038d8a3c1c43387f11e7213ac7ab82031c3216a47aa86c504d63c1a2d4c055006215847cb83fd0b0a1ec43be9239033e36643c5860d04224a4c206420384061cda27cc0c310ad13ae3f8882f09d613e473e44eb905e202c27587f11e7220bc1348e191f2e16a4433c2551e1d13ae41785770fe23ce410184230bd217147a242038fe213ac101882f8d8a3c1a405c26b1ea913ae2758061101520ae164862a90173cf440592ef1eae09a4783918f053e39f2275c2c919e213ac73e803f257e064c0c282c9117113ae417826909d5202e1348f071e7200f413b8f550aba182495c882b0f12202c1398938905f18b47ab460f8132004c01f860f05a613f446d467b807e4cba2d4cde3105d13e602390d318b215dc33d82670b524a2489484f8905f099c79547f18d8a0f5c78346c58d8a1f7414e8f568fbb18b44c146c5853639f2361c43b0fe9162e2e284bd24322c5400f846f10fe14ec373862919e50f7e21c83df08921c3c9a340fb81f614721b6c56b251616d42c58d7885a74afc66e805b00ba236a15cc1911efd01963ff80df00ca0ae206dc7391269006e8d585390036431c0e482ab01b60ac441b40db8036431c8d5853921da0aac169401b8556006c0c1815a8037) (ReplayFast.packedGroup 6 0x17ac3ad80bf0aaa1b4c2838547036a0b3406f824704b60bb416b8d9d17f6336c6b0848307410b5e0eb87b505ae216467587c51add0b5e0eb85130e9a31c46308c6d05ae2cba42cc5150a260ff442587b70f6620b440387430a06216434a8d828f6b11fc2428ce688170fdc1f043e3a3a20afc20541d787c637cc0eb87dd1985102e04f845683af102c68d81d71ba20f8c6f986238aee15ba205c2911ab60f8c6f98383813e20120ebc3e31be6075c8b98da883af075c64783e31be6108c98f87bd0c5a1ec47cb8def0ad609ac2cf8d1b0522356a0ebc38303ae330a1c1c3e31be603fc40241d787c637cc0eb83831ba24bbc6d482691a3615a403085190a2a0234211840b0fa60424139878918f6363c5a78202870718340ebc87b211636fc1f18df325de36a41fb83e10f821d043e687b114962a7c0eb8dd10f6a4cdc66190fd1ab5075e1f18df325de36a41c18de7085a075c0f48cc287070f8c6f992ef1b52145428b85130c463bf42c5843d087e300460189591bbe1c6403d847b095a080c02083828f6b15a422943e387c61ed46e88adb1b520a7468d8381198610bc21d88770a322faa3dac877053a346c43e8da90ac2114c21080a119861f343da8a45020a006c101487d853a0f5c68d4877853a346c1358def053a346c43e8c8f07fa21da1f1c29d1a3636fc1f1887f1bde0fdc43b487f853a4c821f1c3e3191e21f614e887b84d2346a1f1c29d1a36146428b805707c61f043e6887b198621f405083811ba121f614e8d1b10f6330c02390ad1b5121ee28c851700ae0f8c3a087b1053a346c015887510ef0f5c6d448758ac233323aec5190a2e015c1fc83e281431084991409d96260274050415d998a05720bcc07306a61d740bc479b90be1e6a439c001059228e46ea87da8d671acc4694871842e4c1a436c2d9089d21ae009808501020a02434c01308860184140481f857e094a36dc2a30b350d2e40f8a730db62bc41a588618e760d5c533481f872e2b521a5c8610696166c166434b903e286457d8afd15aa0e6457f839714e60d2c894481f95aa0e5c539881f07322bfa1a5c34b15aa02a4571486195f60b1c57e8af121f60d1456a485b94ba4d4c55f459b857a166c36dc38b15a9176e2ed91628b370b1415e8af089cb004c272410fa366166c08742b7856e0b32302c44d05320a7c77a43018c0a0b3217fc30114aa0bfc36d46058c0a274a029c05310e11a3e029868e87bb014c1ee410f80a6043a42bc05310d1048e02981228b17014c2c540fb80a603ea423c0531115210e029893e8c1f014c30745ab80a616aa28dc0530a3513e602984f889cb014c27242d380a60b4a1b6c05306d9028602980a0906f014c51941db80a6076a40bc053102d170602985c08333014c0cc41f580a607d22c8c0530b210da6029836882bb014c0ae432580a60c9220ec0530839048602981209037014c4ad47f380a6221233cc0530cf1072e02981ca88e3014c23847f180a6206a3d2c05311b51e7e02989308f37014c554411b80a6046a3c9c05316c5179e02985e68b93014c2e4474f80a62e0a28ec0530a391c7e02989288e37014c473471980a622ea350c0530d411c4e02988fa8e1b014c463406780a6019a321c0530c85187e029861e8b2b014c2ca461d80a618721bdc05306f50b0e02982c28dfb014c44346ed80a6220a367c05311011b060298876880f014c20346a580a621d233bc05310e5198e029886c8c93014c324464d80a621aa28fc0530a3d192e02991948c7b014c430450f80a6143a2e3c0530c95149602985248b77014c423458980a61a9229ac05310b513860298856882b014c41b43af80a61c7a103c053040d0eb6029890c8757014c33b41d78902075a1d4c30b04050dc6100871a86a708448c941bd86b20dc402983ab06a61a1c1d48ab30cd6450c3238013108e06f21d5c3ab06b2113a1d5c35905b222a21d4c25f14150dde10e92f886e3282c000893c85f72cdc2d942ef85de1d4c1898f171c1a0ff478d42ef85f20bec10142dd80a6050c0a281c50cc5082610a82091569049683585a102490aae1b88b728503014c10e88b6848302a45bb423988760b720fec191033907de3e8864d1be1075e23f820283a318b439b405180a601420c4cb81164a0e4453d417d8a6a3a5414e8ef281e31e447f282951de5032e0298588814b0c0c17783051ded014e065823f014a03c40be827b22ee014a0bec3d700a503c613380f107a6014a078c00f07560ebc142805300921e4a052cd2500a5023e0c7806c81170204042802680db36ac63d405380da1e6c02981d705361fc2029c06d0f3609a40298c6b052a31da029c08b03a201b413387f90d82038c3cd83b7019608b4018805500a636146a183fd245e0a541408077011e328c3a78d5d05563edc39f405381160744036879b04ce1fe436080e30002014c06580550baa0eb41d480f1014a48bc53089450bea18f40c440a59aa60a540478cb905560292029c0cb0d262dec16a87a500a602946c2405380aa00c42ad858507fa014a052c0cb07560eb46a98ce91ada05dc18c8361145d01b611c817d04d2099c3fc86c101c6022c06580a5011e07f464481f7006201541fe806c83fb156c06583ab075e171c62d8c99052e31aa052c2a107560ebc0fe80a5243a372a0bec17d05420a6c68a417d8482))) (q (q (ReplayFast.packedGroup 6 0x200c34a8ce50f7a1d0c3cb80a119be0c4c67045898052075c22982ed19de322c30b8dba89f300a40eb8deb09f200f4229457582b20f142ba826b0aef00a40eb8d17198e31942ac8c7b00be20040308cf50e82016468145758052075c01e845319de07a4645455f883e373227ccceb0036344a1e2c1d7060e033c0148cbf196e3174215847f0fbe4c9c2428801007600f43a08c9704ae326c02c932a82b3056408280cf0789056618380cf02b213e22a3c29d19fd056606781d70a8e056423f8105196d056601881d706da114c6e1860d1b660fe43ae90e502b1114e2b284528ab310ac9934547819e00a40828cbe89f3041465444e187f21d748728862890b075c2b280cf005232fc65b8453885619b499343a1990610ac645409f8132025c04f430780520e846d28307020a0a7414b8cff1232351a1d0c30705ce0c1c1d085470ab218342298c6107f2337a229c4e10052075c28a848508a613e41fb83f9190e322c64084630f7219943f18c650f7e016412c8c6889f3183401481d70a2a36ec27c84630fc220ec6554559860e151c27083a103ae14542ac855f18fa33841fc83fd090a36b46e485751b821ee4332826b1a0d15d628b8513092630ea2afc4e10a2e144c21080a106da1ee461187cb090a1efc6308ce50eba4d022acc54707423bf40148c8b07f20ff46dd8deb0886163492685558f4a31621d0c3a10a8f00fc07f82d3030a206a1d0c02903ae145c28984e1222e151c27c860d17de30041d084930842376a2a3c1d709c2445c2a38555024633922aac48510c6114c2ac87b08a8f075c2b280290aaa12142a345598e821d74640455598c233bc670875d0842000a2a3c51317f113e601481d719be36c46dd848508a60db46d644e1806200ec630436f81fe183c21f8efc860f033c1838ca886db02843e49262860f033c18384e1192d0c1e067836d196a075c23c93290fc220ec0678029197e157c36b92d9060e099c652436d819e0db427c8cb086db033c28a8513097a1d2c6b18c9f06de0db465044f9819e00a465f8513084202843e587bf1832033c0eb8479196a138464b82df092632b412a8059193513860678029053a32fa229c5150a2612f461e436d86c22ed2067c2a1019d0b7e28b85131845016628c851700b108be214842f1b2d074625284a3080e2372067c029019e369401483d71a2e075c28c83d122b634941e991771c7a14ec6778deb0022322c6ed9127265a124c3c08d291b75033e0eb8565005207446dd82df1bb6124c1898dcd045e033c23f8cef225a37946d78543094a13040c6871e8627124c21d8a8c85bf00a40e88dbb03ae159423c822f0c1a37320e8c029062637ac0e883f906d9074601483131bd600dc0eb856508a6445c6e68ddb03a2379416f87b10e821d741b6c2771915074628a851303a10c4e01b81d70aca00a428a851307ee0bb4229911708fe37346ed8de503a312f460141af853e33fa0d0c2d710e9027e6a393371b2d00a63168028806b192433c9131092a12fc1d74029a2e600d40148ca908ae027c18941479b420fec63a4035806a075c2b284e1045e114c23c847f03421ed46e981470c5a07443ad8de106c60fdc6d941a183ae159401a84e1045e11e422984230342145c28981af19ca25bc61181d1092633ac1fb8cde835f00d427084230a2a144c612862d06da17ac22b8f0d035d138616d802903ae068464983e308fe32dc1b68479196a047c2b285150a2e144c65d920d18ba0ff46008c030926125425f8cad075e244c05e805119490f8e289898917f2074465d83fd100a0f160848c5c86db18a437385ea863b186c9444035834245cc01a802903ae32c46cb8ce106da36b401b801303a237241d083fd18fa0184020831c8743145c2899117266a30021b6c035005232c48b98d970a26004c0e88dc907ee2fbc057829513de027c6a541d18ad6189469c8d0d251213e20d0d173006a00a40eb81d103420a5414d8d4b0742341a0d0c1d7005200d48b981d103421564067836d053633fc1d0c5770c5a167a1b6c559019e0c4e14a8d4683a306846548cb103a21f3c99b8383193d074631685150e8a118c65a879d0ed220b4242803b05da32b43ad83130c723284094885c8343068416d8cba834307440d08dc905b718942b584dd1a1a4a242e184e083a312142418da11b3a15ac312836d0b561a8c68692890e9d06860d08565045d06860468da10c4a15ac28c85151a72137494486d30b6e170c16d84110d2616243e78d77105a0c3433040cf890a08ba01ac5c5005213742b78577006a32ec14d8d12806b075c014856f0aee15d4659862d0a76145c0678ca919fe364c01a873718e900d601a877b0341033e06781d108f232d414d8d0a83a3074465683a1192d074601b82ed1b62445c1fe81d118f1033e2c580cf195a32dc64b847f074300f417640cf8b1618b42f586d30a2a144c01b80cf05da36cc16f842d1ec9033e2c5862d0b8a1ed489884c908ae033c08583aa845f108c98f87c91d05057699486370fc220ec117409d87ee0ff46d9809d190503ee28e80fb098617dc25f859902b908e6249823885db0fdc0ac82d7a1ca0f82014c1050c5a00a406fc0a70baa3164023c5eb0e0214540f081ed0df2144c9398c4b0ec6280a014c62d07c6075c2e283c50fea47fc20c9333265e43fc2f48029008e) (ReplayFast.packedGroup 6 0x1bc1fd8d931b3e0c4c6cd80b319b60ae41f84071803a002c6ce812d1b4a09c4013851904560a7c3e78cff0e8a01c411e82d518ea004466d83fb0166364c4338d9a825b002c6ce8271003a009c2b9812d18ea0fec6c9860d1b2e109c98f87cf0c5a201c11785e7251a0b0c6a4422f8a2a144c36981bf0a0904b6013862d0ae609a42cf8f6c816711dc98d4071803a09bc6d2402b86323582005c0270016369437485eb001618b46d2400b803a002c14f87f919fd002e77e8271003a009c28c85150a26115c07180010622365c117808d045616e44b68a57053e1f4c67f8757021231d401580710166002c09682d519b50c460008027087a12b416186df135109c628b8513180209c40678cdb003a144c5f78bf9062212b400080af13dd0c4628984a1149e04cc59d42d7884e4c7a138c01d004e455c16a829b19fd06be13581ae84df09a40d7415987c200a4643401d804e0074649815922ae32a20acc02704e232fc16b842b196e0704656826f18ba00c43ae83f90f8e1d54875802702b21a6465d4159804e0b5c1388cbf085632dc0e08cad04de31743ae87c30e8a158400e8c9302b232d418884a7198a427465081178c7e045c23243118a2e1a4c3914307804e14542898c03095a130c161426f804e0b5c1388cbf085632dc0e08421196200746498513031e0ae477e826f095a12946528ac7087a0f243558a3514ce0f7216bc2d7060e317216bc027003a0b5c0fa8cbb04e232fc3298f970b521ec464d87410f7a1d740508cad1b3e32c2183c01d1926023e084808e85af0b5c176c5150a26309216bc0132676009c28c85130d92304c16b855105850b5e2898b45003a324c37f81e103d61be4615923f14ae064497d848f194909c600e8c93004e15cc1f182710dd21b743718cb708e632d48cb8495054b0c741d742718c86009a136c2a5004d03ee01385730a32145c28983b50dd2186c31286291312142461980fb187508e62e284e520010076013801d196e09b465d81f50d5e1b4c2728cbf0472145428984810076158421592ec84db007465b826d195a033c654848104f109b600e8cb7004e09b423b8481196a32a43228493220642a2136c26d18ba007465b802704720ff4138426d803a32dc013851702ea32a4240826d0f5e1ec43f0931b196a124c60a426d804e05d465485190a26107c13642718a322fb45f9841f087632c200ec027003a08e69a58ca8803b0074013847b196a19140ac8cbb0ada07d435786df0dca128c31e8013092a16520acc0270c8a070465683f707c21f043e6877f197e02846588d1f097a0f9c00f8509092a1b943c9401d804e033c654803b02b2317411c8cad04e232fc374801d197609e61fb8278803b15cc312928d003909e616b91a884e30db4658826f804e14542898efd187a10fc26284c30e3212b421e82c2847332a428c8513047232fc1b6826d84e232c211cc02703af1ba4869401d8c4a187c00e85c30a6905660ac8cad02bb07040134159819e32a428983f917f1033e9a580278a3214540eb80cf004e05640ae8c9307ae34948bb8c971976317499687810e821f841f28cad07a60f44006853707ea118c2498cb482bb456c0134159a31e009a014c5190a2e470a013c0cf0052075c1838159004e05746548da51b3a120c1368cda82bb009c0ac8307019e00a40eb847f0f6a379465b801b053a343a013c02702b20c1c01481d702ba00c4242823904f2114c9998dcd083e09ba13cc30702ba009c018848502b208e402280291bca0db49978dc284df075c2b283cf0f6e201c28a85130db2140211cc30702ba009c01881d704f209bc27087bd0fc20c4499484850052075c28c851505da114c6ed82390926373420f933708121a9c6ab85b70eea46ba176c0291bca374c1b682391b8509be183815d004e00c40eb856500de056401487810f62212c1e783cd07f222b4176831108ea37946f0836d04be09bc1e28dc288eb009c0ae803100de056401481d708a6107c6f5826f1b9a097c1e2c06910a10c4601481d71b66114c6dd42ed8052075c68784531a2d09e601481d719ce114c677415d82b20c1c067802903ae14542898ca91b4a367436a815d100209e20aec0cf1952075c0148da5060e367436a81590a2a144c0ae827999c6140a0aec0291b4a033c6548159101220fc0ae826d8036151a0aec1d70e8200a46d283071b3a09b46cb80270a32144c66d815d1b2609c621d8c3282bb146428b805707ca0fa46d0853110aa0c541868cff04de35da013c159060e033c01481d7004e32a46d28d9d18ea0574136867b1b2d09b6212921a82bb009c63a83071b3a033c654815903ae120c23a8cdb02ba366a013c159060e075c1e2802708fe11e43da8c831ba6057663d881d0113017402d84ca804f0f140ac83070052075c0138de519060224673801b1a1e1bcc36b831116b1022601483071bca056401d836d0cf6370a013c3c50052075c136803b08a6322c01481d70076114c0ac80271bd6099469d803f0aca09e46c580891b7601643e38789169e09c468b408980260c1c28a85130e92206403089a71879009e01f81d70076114c009802905da36ec030808902de06140cb81930cc6362c013830d02ba04346ed87a70626157a136c3c502b200a40eb857509f2162401e8577003633bc630826d0856156466b87df1002)) (q (ReplayFast.packedGroup 6 0xfdc0ac403b804e15b4357802b04b20ae48e68c8b18ca31c4636803d05e24b4201ac7e30f7e01643ae87eb0f120f1c0138279006a321c634856d0d5e00ac2c78263191616d41938c710ac22d3c6324035807609e43f187bf00b21fac3c480351a6e095c1308d131b0e15a45a7403580b2002c132802b1a760db45838d2b06de00d2015c02b004d013e6318026806b1d7402c8c8304ca34ca015c6af0c4a13941b3401d88f64c6a005c5130a2a014c013803503821464289800b182625bc01a802b004e1bfc0f081eb0df2007425f8c190a2203a40278551017a30ac0008b45247e295a027c5130a2e01ec611401d803a1464289800b1826145c611802b08722444224401d8a26002c5f785191826145c61180350056007401387010df212f4261843d087633145c582c31856013c61484570b421854000883114ae211434d404f8a260b245ba400b803a02c4289802b156a002c015851300e100d6015800b003a144c01a82c9013a053455a804f1555027600e82c90016144c4fb89ef009f10b4027812d013a18946f0414d8156007203dc495075d00d603d8513005600d455a407b804e013c266812c80e32aac1e48abe806b00d400e81b9037e339a020c6850d561b3c24f402b806a076401381d71dfa009c289807b0a0e01045f7807103820074005802703ea36dc01583fd1a0609a463c40719dfa01ec283800b01f6144c0208c1917de053403883f9001603ec01a802703ea33ac643847b0212375c05e8457097e125431983ae829b00d400583c7004e33bc9a6846710ce07d46dd813987ee37aa020c03500160f1c00e80270a26108c2178dcd19de10ec25e8dbb269a2fe41fb81f51bd500d6005801d004e14642898041006a108c217804f1b9a15f42b986e91ad214440b181391766175c1b08d4a8273010401a804f004e00740058423085e373437484610a2201ec07d80130ae61dfc1f783eb07bd00d60a6807b008200d409c883924e605940a58001017905960fd85190a26304c013864506c6112209cc51300f6010401a8775175e30b409c8027029a191401a851312de1464609811f225a01ec020812b03c207ac0f6916f035205443888a5702ca23444fb817917dd0596013846b029900d628985191826009c0a6807b097e00d40b2844503ed0596013814d0c8a44b4289807b006a144461681cb02d642749a78387175d054638681450d2d00d60a6807b0982144c28c8c13004e01043729273006a111438d814a829b01ec02080270a32144c16f8c13029a054436f84d703f6070421c844882a3010403d8513029a146460982df004e14440e083de829b45fc2898baf0cba1344616813987122ad203dc5150a26014e61e800b18060f24612404f80160074211842d1b850106029804f025a04e4029804f025a0b7c02080270a2a144c21e843f087601ec0a691f1198a2e4a0a6c2df0256009c32986ff03c207ac37c85131716331486c84c709920b0c38d833518561dcc52b407b887e10f4029804f025a009c03d91f1098e132409580270ca6078437c851305861c6c615929314ad01ee21d843d00a6013c09682df02560074013865303c21be4289814d00f6054424f870f0d0a134c615929314ae00045ba415180a6013c096851312de04ac16f831700160f1c013865303c207ac0f686f903f207cc0b081650a4a054452b81f5252630ac3588bef004205e43b882c513ed0536029804f025a0bb2027c0270b8a05342b9804f0c8a44b48f884c7002614742909288809f009c2e2804f029b15cc37186290bc9013e005802700a6013c21e80fb0b8a15cc13686dd0026147207dc5170a260534600404f8b8a15cc02785ec80a734b477e843f087a014c095800b0e3606bc0d085c501f60f2418341af804e194c28a81e10df2144c6128a571716130c94982c3185506860138efd08763234020800b003a10bc6dd8ddb1ae6045c3f187bf0eba0164645825d1a75014e0138c8d00a62a343068cc480a7009c646800b0a2a145c21d8cc50342014c35383c91871053628b851318460f2461d4053991a10ec66284c300a50106013909d008206bc0a641f7858619c20d7cefd0343009c64685170a2610ec6628c00829b009c84e8e650082145428b81a101a208ac0a68bfe834306bc01341398a32144c609412d80160074217842d1bc901060d0802700160f1c0968e650c8e42740fb800d001e010409c868702e619d43658733124a172421e841a82e7009c2b9856d1bd60ff464541398c8e473459981730ae604e447741f78c8e07da0d0c027001604b400e842f034108ae28c85150a2630da0d0c0271cca42740d081af8c8e047484e912d14b21a440b58efd087a10fc3678207031a1aac25641a18a32145406886a71822053621d8cc4825b191c84e8237191a05340078da3038233140294071803a002c01b83f7034100ae14f8dba8017033c00e8027001636740158da10ada18c412f8d2700e2365c21382d70f9e1f2c40387bf00b2364c2c6826b0b6a33fc354869d053e369411786ed200101c63188027002601c40d78da480e315b42e2823919e61aa427f86dd0c7900ae0388d97025a3694138801d045608f43c683fb053e364c67f843b1b3e349c206831704ce0fcc0158d7684571d140388d97025a36940058d9d04e20074115823d84de31d2115c59d004e) (ReplayFast.packedGroup 6 0x33ac240801d1bae124c4338c310952049c2218406803b12040418d1300be00c4005801d0e8a1edc1998b07083e37ac3618dc88077009c15c815d0d62017c038808900f6339c239803a8113017c1fe80830016342c3ee8ddb006a0a4c6e091f31a9d01c624984a280bf020c00180270a2a144c02f807104e631e463280a102ba0ae46418c61090222743db88070a021b4c16740718006002c0388c71011235ea038c05f0106000c013807118f231940ae8c83013a1e1c3b580a1113a0ccc2408c8108d63182050c00318f20574641800b0742107c3618c7c813b0c0c63f40959b5a02846dd408981fe016202fc0830006002c013808902ea364c67f80ff00c2011c02f8d01032e1f4c66d8d770f120b446d040898016009c69a8c748107009c705800a80b300bc02c407b88f64c74425405981fe004c023803f00b1017e00580ff0026011c01f809f00b313f48e288691df9014e08f804500024acc00981c3039226bc0418169040d013e4a187c90141011e03092be8077009c28a851710961ec43c587e108be045c0868cd1255a0c5c191803a805b02248df40058ab600c41e687b30e861ec43f0800b014e1c0428a81e103da1be428b800508be1174003853123ce169c14e8762800b002c0228105265e0a7401e4003804e001432290bb000500a601386451dfa1b7c37284a3002601ea001c003001600b43ee80cf005100b60058003008e03fc01680cf009e365c02f87c10f9a0274991404f8006011c01683f70ac201fc6e493230fa61f2c3c487bf00a6016469b826104ae361c5a78d12805b0014001802d009e011e02383f707f2321a023c0cf028d00b620c800a805304e46d240058006033c002800b1b360fdc1fc8dd7190200ac132803f01fe376c69780590f821f34050932f1b81000e00280cf0052366c0168dc1007a158421080350006342c3ae8269190100f60058105014e376c62c862d008d00d621080a10f92292a016c0050052002c04c802d21be3202016c005019e00a46cd800b0702342c01e8569020a1d743e387410eaa1e243d88a9f18de08ec0b78133198243b46724029819e002c016807118ea00a43e087cd006a02546d28105013a365c1c08cff01a20a4c6a340d1819e002c28b88990ba21d9c693409d8016109499b8d9d1a8e2464074407b8a9601ea04ac00b004e04142b9862d0ade037a038c071001500b6005802d00e303fc036d0df005f024c04a8842805b01b401780270c8a002c33986b10d5e361c0ac8c870f8e00c43aa8c6f005a05bc6758045033901b601780270c8a156c2c1840b0e82209418f8672805f00bc01ac51317dd00be01a840b216200ba01ac0270ada15cc0058deb00fe10ac0918de0805f009c2bd85730a721914005840b0f8e1d043c487b1006a345c54f806d1b9a02648809107005e132421f8481075633bc08181c922f101b6005841f266e37946ab82e7012e33bc18792f521be322a01ac0270af61084215802f053a341a017c40b0e8220943d887c70f121d542c180270af615cc29c800b0dfe07840f586f92452048c88091071a1e131c264843f007a2a7c161802f07424bd46b2923f18dd00be38c84ac800b002c0138d35000a00d40178cda806b00d4002811326361f8c3df80591a4e017c132802b04c631d46d28d7704b205dc67f85631199017e02c8d270a3236841f2825d18e900d6002800b004e144c017803508ee36740368d610c8e01c404e805f18ea034467f83b91aee05dc514409d800a00bc01a802708ee36740368d610c8e01c404e80e999fe03460138013053a17046d2409d804e191c28b85130af619cc2508b5a80e3009c187830519fe0ee46bb406d800a002c017803508ee367408982f90c7e045c3f587e30f421efc170835f06c2351c71b8da500da000448c854680db002c013851700be01c463a405f81fe0b4a017c00508b20f6400582e700da045c3f587e30f121efc02c8d27005e027402f8c74813b009c28b807186361a646d0402f8016146428b8001031e064400d8c751aee33fc02b82f1005e0fa4295823a80db009c28a85170a26358484e8e65198a0344624403b881a332a01ac00b004e34d466d4005800a11cc23d8459006a045c3f587e30f121efc029403587b21c040f081ed0df200d401883f90eba015c3e387410eaa1ec4412803b1f2e180419580768077002c01d82e7004e37846b5856d0fd900ee01385150a2633ac6688ce703ea15b435782371dfa1b7c372887901f6300c209851c806b01c401a87810e821ef4205803a806b01c41ec800b0a26014c3e087410f9a209401a855b07ee160c0368ce701fe115c34782d301f6182466b8225198a22ac2d1406d831e002c07f806c80e3002c63082e7190500d60058027006a08fc01d8c6118da321c022856d0e5d00ee005803b19d6339c015836f19de0284670403b801600fc0c782771be235ba01ac00b004e00d401f80710ada0994665872f1a4100d66308c87007631a2002c0050f621eec3a087e10f124c6c0294005804e146428a8517006a4c6c22f845d00120014003810d0a6614b42988635079a0fa41fb83f90f821f34208809d2176321a04ec00b241a33ac670802b06de33bc5838ce6806b1fac3f187890f7e00d4029c40b00b2014c13b8071801633ac69b805f81fe017a029c0590eba31a4630803b190e)))) (q (q (q (ReplayFast.packedGroup 6 0x26443f3929e80f701ec3334075858a000413a82c9077e09ac12f820d036224e484687e71752288c4c8405980b2004c77e843d0bfe09d416483bf020a0b14135825f09ba1c2403a8097166224e4664848a812f17c438a859d000243ec439844f24be0cb41718613095501d600082c917be2994333834316cd016677e8441087a17fc13a82c9077e041416280f904d61c442f882770b3a375412f84dd0e12313453b8d250002038c1b5884f1d16180c24592d300ea11b40e58403092e1292005c3551c1100161648005231e01b405f882b057e18c439c8621058e1fe402c870f00164bfc31682bf0e7218c441582c900da1884002918f0ff20164197822880171fe4318862d0e72002c20086190ea101664328713150a09ea004c72b10e10016415873923ea02841d78005012e173c7fa40058c5a1ce441591f50c62028400486b1075e00144b38efd038e073422181d10936081a002c82b0e720284318800906ae20ac8fa873901420b2431880090d6218b437980bf000a1e0a004c62d0e7202cc1648059231e01a435c80090ffe0b1c12a837503821fec25080bf09a20ecc35b8971070a105c37a40b38b921e12050c70f0d0a164204fce07053a37da04ec76d0dd5016e02d8448805b02ec0168cdc812b127c221837081270c241d440898492154a041c183031a198c00986d10172018c2a240819dfa104c285407b868212aa038c66b0cd214f4492405f92fe25ea029c10b0a3d013e5088a07068a281200fc647009e14e42bd805305d6007c1458cc10719014e02785392372069c029803d0959017631083ae80a7087415888a11731013e01e91cc808f1b8c36e8573054a19042b98673007b19ac00586dd002600f42f085d90c3900f6399800b0dba00f4009866b03b500f6005866b251100ee0098520802b0acc942400b8cd219ac399801300161b2c8dc82d90d621a7c35781db1ab214f45d488230a9e1f9c10f819880171ccc335800b002a076436f801303b6154477e403585562dcc1c58a24802b0b5400586b1002619a433587330d3e00540008145006a1b7c1d7853d0a42153a01ac0130a3608d404085ad04a209ea00ac69f0016004c33587e70b960e32005ce0b002a1ac40829129002619ac399825f00160b3415b824b0186076a00ac0350d6244a40098015020a19a4335873304f61a741bd82cd0e3a14f436385c90ba5005601a86b10cd219ac01d8013002a03f489490df01261c740058300807703f42a086c721be19ec06b89490a9d00d63588e0b193246bc15780970236437c13d400380062762017c00303dd00ae10e8837044500a602e91be804f0514140401d82be0a0200cc2bf01b5002e358800980121b7c16480130cd6030c3348521001607a401791c52192237c435825d008e068a005c66b002600248ae80c300d2093c009866b0012030c31687390cd214848ae80690b321b2c3878973222a1b7c99f912905923bf44b88571266244cc11488ec801319ac3348739002614841d7868310ca18b4004894921120b2433d862b103e01a2004c6830592232c04b862b21be3d7403440078dba215a002c5c7198200141a8886e800b1ae434382e88007009c002856d0006163435787028007009c001800b000e382c68140078006002c00291591b26009c357856d000e36cc17381f519be12b4014830f02de05046d840078006001401386af0ada001c9408db0800f000c002802b1b76002c8ac8d930856009c357856d06661ec43f08117239a359a002c0030016009c00380051a6a364a002c0830006001c6818db700be002c1fe80090032337c02282e71b6607f400284731b6100660418003000e340c6db805f00f636c400c8db309020c3c3f740198006001c013864500121ac46db805f07fa020c681800b0c76048c6dd80351b5900260418003000e340c6db805f0016009c6bd80091b660b9c66f807b05a236c43c0877f02461ef404a40098006001c6bd8db700be0ff40418d030012337c240860a8013009c004800b232e125c029815a8013000c0038db700be0ff40418d031b6201ec239800519bd001e01d801d0032017c037808302ba01c40038de11bae002401e80891b9100f6005805f1b0e03cc675804508e600c40378027090e0db46b781731cca1f446f882d923990026003803b1bae017c00e801902ba3784239808300de02245f6841f1b91001e038815d0076007400c805f00de020c00583fd0112001c6e1804f0fba3792003c3fd0062146428a8517007a11cc42587ef0f621eec3d987bd0fc21d543a1845f08ba002400385330a6201e42088edb068e35f2044cd9f04f500f66e0804f007901c60ae803b003a017c041800b0a32145428b8d131a16343c1fe807b08e6331c0228bf312aa2fd45fb83ed0876269a01dc01900be01bc041803a803b006402f806f0106033c0ae8d9d003a366c01dc37504f500760678da100be020c67f855d003235dc00e8cdb007604746b082f1022e1fa497a403b819e00646bb808319fe0c0c0678cdb001601146d0805f010633fc00c806f25ea1e043de809f046500761848177022611dc62a401980be020c013801d0d62033c6d08cff02ba0ae46ce8cdb0032366c05987eb0f120c3c97a401982ba009c322849310ce0c4c2348019024e20e44c083f4803b009c28c85170d62057415c803b1bc2) (ReplayFast.packedGroup 6 0x3763458915066e0d145cd40278036063c096827b0f5a050c0a28001059a09fc09a81f90e35006e010818f027219c409681450256000425181610932195c013833104f603dc47a83d7003640cc72590311f62405c762842f0b5100860c7812d0042009c13d87ad09c5009e3ff8161004d00868ad818f025a037409c86710286004c01085b316a6128c35985f902a23bf206ec143028a000400987ad04aa11540c184a30d2e0374140402782860514009806b1c3e1a5c0134139831e08740968001030604e413d808301120b3431682cd01fe1a941c640898026022209cc183025a050c0a280010f5a095407b82cd05aa09fc38541358026112c2a9412d800218c422b41278e622a1a041c0010105048e01886cc808f07ec0f8401f808e007a04bc2c9012d047e1e38688823b05b41d740c1835a0302064c0ad0191046e2e481fe82331fcc1d6411785ea0c3477b411584061d4c17982fe822742ac3ff8068821b11f41b2410385660a2c36383ae81fb1c9494a4019803203f440540ffa39e0b2400f89ac81fb0b1c00cca4300320e4c52d40198032290c05080d9872201d200cca4321f6295a006c00d003212b2006d15b0032003c15f917707a60f44251859711460034008853704a6331431086331dfa11c422440199a4a45dc9a583d722b60f4c00680190e661cec49c80cf96960e4c5934019874a138c00c8596813f027c14d82b48123494c5c38a2b068a29aa047c08f13d2277c154408f95c22b4419d8af280b328441a18aa480ab3bac1488fe08067023c019402982fe00a2003c013000e153a01cc0010296087c4234033a10a03648bb80391d0e00cc77d400380aa1d1c08c83d700b2015431182690baa285406780fd052a3f2400182550121000e14a8d4104d6000c7e640fd852a38b2048c2951f41000e1fe800280b3046402c90d280ab0464316805500b217aa02ac1191d3e03fc08180550c4603f202acebf1d8a3adc3168e9f1d7622c402a802f0122333c74240918b7e024423f889d0f621edc3de882d081e12c42578ebd023e2b342378eaf09761b4c3eb40559d6e3b1445890d50f761e2402a88ad1d09015675b8ebf1d763a7c76288b121aa1ec43de84b11d7a02442df840f095e1edc41687bb00aa0eec75740559afe015487a410381fe18b41da85730ade22c41478e8505aa0ca40ec807481ff0f5c07ec28f1d0903ee860804d088e192a074d0c10ba21fc2073c001044a115a072c0e5072a3e6a072c29d1315037e27b8f5280b7018402d40db8a9a14fc2f440d78dba035a02cc62d00b21b9c374845700020e92068c14b0f5600ba02cc6e70dc218f42b587030d82016405e40cf852a3f1a061c58703c62b1205dc5411abd02e6302844d1e0a0a44789407985ca193c174400fa31e02e403c91731c7a0f5c7ca8ee7001e0a447ef400fa6960f5c03c80b91a4a45dc1e9800f1c7a45cc1e8853922b63d2483d90791cc23e5499687810f160a2415182af080a3ef205cc4930ddd01e61eb918f1c7a0f4429b83d3001a0fd4249829d05423a3203bc3d50a6e42aa02ac25524bd00de2738488805f00bc78f803722e63ca201bc02f1e3e00dc1eb8ef8806f00bc78f829f017500be01b8e73005e3ca402a80771df21ab414a8f1080ef00dc0688e7280ab00bc3168f28806f00bc3ee8f28805f00dc5ec8e0f00aa3c9c1fe80b90f761d543d8878b005e39cc03b80ce80ab09ac06740378baa00bc73980ff018500be0178e0f04d203a2017c0db1e4e10bc01b8561076e334c1fe8f97053e1ec43dd8ef90f161d5406f825501ce0394784822d0b0a1b3402a840d080a366403c81550cfa0a8c07d827d1b2a444c79087950f3202343d1802f0e7e045419040fb814e25f206dc29f01b5000e04693170f761d5c0db87b10f7a1e2c2ad8037085a161402a86cd1cb210341218d99033e1c9c07281550cfa17d400184b30b7a103a079c3f70ef903a677c80d1853e034479440998c620a32024c099009243a206fc2551cb23c2206dc26b1df1035e37183ae81a30a441c18f10818700fc134923512e101de053826b04aa3c9c7848055080a103403b80790422031c0aa817a817315841e583cd0172030c78f842f084239cc7908381019f0a7477c40c384060f5c2bc8ef922ba0a7c73940b98ca602e471e8f2301863c940b88f21085202ea061c653017210c405dd18f1ce502e678f8c2f120610bc2108e7302463c82059c65b0405028619a84ad007a025c00980a11566001c38b40a18026189c4e04097895a0cd401e8733012e16c435187350dda17a204bc03d121d024e590852280fb09cc028407b81562b9203ac097058e2adc55a8075156a0004504807b03360b1454c407b80f628241048097156a028455b872d058a0aec4e191b514e101ee55c81bd156a01f403d8a9880fb2a2c04980a1156e2ad4000807d13850286163809795320e2c53e40078bde17842f18543000e2ce2049c33714f901ee1638ab7000201d64e18c95057629c202ccefd04ea0b241df82c504d601d402c89390002084c2f8859d05922d146ea8b4680b30b1403a82c90bfe25040828277087a09d41df826b0002038c02c820d036a34941b58e8b212a180c484846d01261ff203ac607020a17fc13a82c9077e0b1413587110002097c4a0801300ea1c2402c865f244a01ec30982e3026a)) (q (ReplayFast.packedGroup 6 0x2a65f280a916f901661208bcc802b042400a86b100a1005601282c500020054050839700b100560128733058a036c029800101a2087c01e8765020a03e40908003002a04640438055185e1b6c4974087807a1ccc3b28015082a1c2c3f38dab0e2e047408191a6804b021c01282c5193a2c9a012c025010e033c1a18144819f021c0008018804b0b14454810b01f2041406782c500020b24227914d10be04ac0a9838b073229345f1802517cd053645481a7089d033e04382c5019d05161c98b4a810f0b2404382c5000206c40a28b6b16de0af43ec8adc828b021c15e82c5000206c41648393165e2cc456884f30bea176a043c3990716000416282c9010e2f8c5f38a4d042a3e2c1648be70bea05120a3c5f5057a285a06dcb6d05b602d416487331dfa036c0328001059210741d2407d857a01f20a2c2bd15e904a61648093230e166a06ac37323422bba029c05302124d2c02840538002129415e805307ae0424692814480a74d2c0078efd01aa349400090d902d633140948651095a11bc32a84490992014a0a2c3d107a614dc47b414380fe495201bc489006e133a0a0c00701410116162804482733a647d7842f1f5902ce09980b280b30d0c19c8a88809f235c027834700b104d6082838c82634a640988133150104be0829094820f02fc04f40c3818600ba080d1b30b75038600985af0a6901161ac886107621bdc0708101008a041c0a583b10dee1cec0498abf16aa04bc1ab802f06722e3c15d834b0bea04d441a823f0746077209acb55157e0ec437b812f0f2a1dbc61d815726aa2fe2022c86106b2052c08083b10dee03840498045157e2d540978357005e0ce45c7925f05762fe411f834b00e6329a022c86102020d641d886f701c2024c39691b7235a0112080c04510c2024c4e289fb0202028a083c093057632541a541018bea19ba049c09317aa041c1c88ac0812731040838ac1020227f4055820b014613d415d80930695041e0838bd5026a040406e8c410272311487d834516ad04e60838bd4826b0e4c623412d89e64282093c355236d041e08089fd014602bc15d834b018e041c6238c4104321c9427991c8820f0d2c08089fd0a9e310421b8c448203000452f82c517aa041c162810117a9045e0a5892d005d02e613380b8822b001c897410786862d5a080d0fb18810196316806481ef2cd425a8b6a80430074010929680cb019422b407d95d643ec57b406580ca01f207ac0610b2103c64dc86cb1151038610789511299037622b80cd807a1ccc3168765000a0afc3d688e112ee0e32051cbed0146306c60c872d019a006492188130ebe037407089f506a6031c02240e1858a03760668019178a2c241a18b40819b138c051c0a3019a0b1c5e2839100ea0b6458f40cd858e2f1460e8c1923460d145a040a3858e2f1416489f500320d2460e837907262eb460f80a317120cf458440a38c620d443438d588137026c0518448811f07ec84b4089832620dc04540418a1e1294256804111b9020e6ca929f00b5019e2b192e080cb019436e86e9044e1a845e840658592205a031c1011ddd015617f81150616045a022c2bb0695006e00d80b909020912015c007043a0752013c5bb0d9621042fd898e804300040c581810b2500760e48007008a211c10080f502b5006e24e805505260a7c7534007832200043c7801b0042060c0c78001025a006c003801d05b208740de86a5004e0b5413d864301060e32013c68d0f5a0b3200ec01b05b204b4000801d004e12840158007807a2acc00387168057050c0a2801316b22dac59a8b2315ba2cfc5ae873104360f6c25c8b5116ca1a5c0d4871a804f006c010c12d028605140c781830942022409a806504f6428c015401d8da621b400dc1390042006c013801d030604d4033808f01ba2cec11f800100c62ca44e881e515a219fc2778491018e041c40686bb0df61af435f8777165a2c6415681a91691018e87d821b0e4208fc0a181450002004c19f80f103f61a5c03180e1019a050433f84ef06fa041c5b889ce819b03dc1a580cd169903de10d867f09de0df42488107101a1aec37d877723aa20d456740f18306051410e80130502217c126837d16090376047813900ce1c8400d8183026a009c11f8143028a00040098b6b166a051c34b90fb0502093406e408f8272019c00d8183026a009c00e823f0042000432b80f1011e0e3c5dd40f1978630241a290fa811f023c277838f13c22bac5298219101a041c3bb86fb1069023e1c78bbc80cf006c0c1813500020f0c1548027030604e4338821d00ce018c0474067804e020c19282550719007607b801d004e04e4338808300ce03c433f8ec504aa0a7c7bc40f196aa0e3c5e94067804e03dc00e801b004204e4338806721f62eea033c183026a020c2ea821d0002004c33f84ef205a071416e81cb00ce038407840f7804204e45e180210272302400e90fa811f217c12682550d190076013823f004204e40a181450002004c0478247049a007434b80f7029a049c0a38c0f068a2f0a0a6cb6b17c60d14627414796a2276c56e80cd819a46da07bc139004e023c041824d064a03da0a0c9d513fe0d144f240f78ce21b5c3c8408f804e006c09c800113ba234c457821901ba124440688130eee1d7c0c18135011e031c41e800113ba031c11f8299054d) (ReplayFast.packedGroup 6 0x25c2013c62d004e2a3a01fc15f0006045200ec01d076218b497f818901fe0e2c2ef40378c5a43e44ae401d858e0afc57582c913c200745de8bb9086e2f0200ec2c725fe0b1c0668188800300fc0268037003a00fc08b80010e760074533403f807e00de0258051006e2ab2028c001003a209c5288bbf06862cf2025c04b009b0d64000404b8002021c5df400180022ab40258391177d012e00e804b181a4bec256404b80022ab41cd8b3c8003302c00e8093095a00044f88c070432013401f9129009630344a98b84809b12b400e804d01ce23d2026c4ad0097007410e800702be4be422d401d866a007401fcbbf21f6301a00ec037155a024c03282c5007e01046068a51167a0b3c059801d0cb6099c0be404181ba12b201fc2c513e200dc5568221167a0cd40498359069a301c6058b85043219644a9867d181a13c44248a3f102a214c6024037872e2cf201ac335014205048994033853a0a6c767402f8eea136c4bb84d4805b005422b401b84e6000a005cf731d660a7c8024003801618b413486210c66000c326838d00660afc014818503260e7c0654003801618b4134863101ca000c0be8695009624e400d82a88017002c12e845b0065002e16480bf058e00bc3d682c9005a029c001806f006a011c00288af13ba002c15440358592330403c402f807e0b2491a4003859201b401981931dfa17f401b80330592004c3168041009600bc31882c7010a00d404d917709fa000c21f909500ea253c75c81bb00f5000e2248207000606cc026404b831e00ca020c033031e00dc0198035008201dc0898541009607e41008718809720dc7fa40419dfa00cc009862d02c20fac044917723d203ec84a80c10146142c06140378066021401b80611dfa00cc00985f308861c6201bc033043a001c77e8185006a17f40ec882101d2112201ac62d0f5a258a019c4ad005318c400dd17705921ce405e801b0052142c28886c9058618b438b83ae80530014164802900360374230818f11e5006e0198029000a0b2405e862d031e0614250819301460afc134801b106e0a240b384db0a920b0c4b44033858e00a439c8005059202f477e818f030a12840c98033087e1c6401a811902361c3c34f86830d021fdc04e86c4806b3bf421f843b0cee1fc404080dd08c100ce00286930c5a18240a1909504d200cc745890b009616042c28583022609740338fb9085e3a6a014c739000a3bf4164862d04d200cc7c182c7057e097491980bd0d2618240488029008231ec01a8245006e25ac02a858500a2169446e882903821dac00d811e806b059c432803480ab18b43048245027a03cc01b40418c5a18240418061048a04f401b80f312d500a60488efd059209a416382bf0ef248cc05e806f00aa31ec01480610082016a02ac2c90e7202f431680550586059c002862d0719015616080130d7215fc343868310de1f6c02a891b012e1d7c40980fd0a46478c26c88b31669025e05780ea812318b413480050ccd021e04383911559021e00082d901ba2eac1be8c0c80fb497c0b5800706ed01c600381d280cf160c2c28fb280b3393c82b83fd2005014e0bb83090376120c39e88ac80a30ebc24c80f4809f0afc903404b8aba2652023c0a5005e0c3c17c8f6e8073159c03340258e0e12543cf4015804a005487d802500721d8400a4025809e009416280db0002028402380f111c100e6025804f004a036c02981090002041402880590071013e1628025016a00f400a804f002a0e2c03882c50002009405a803d041a00541648391150617741b982bd14d901c601280b5007a036400a405998a6000c3d4812e809f0e2c54a404ba1f60052023c015004a0b1400080a10722013a01cc14b005e04c442d4015804a011c07c8105043e00541628bd301b6014c0008bc900e200e402580592216213c88c813480b3009400a82c517a6011c03880f90072012c0828001012e087c06d805880e30b241628bdf179217740828001012e2cbc523813301b6014c01789091e6e39ec2168f4f0f5202e2023c2c5002a2cbc0008a4717a604cc1648bdf01b6052c5e484fb0bba041473d401580020054023801880b3072c09a8667010e4b9c1ae4047802a000416282c91492177437b84ed028e3d8a00ac2c501b6000416480151662011c53c814b0f5604149248b26808f0b1400a8b29008e13b45934047858a00540128001012e25d416482c51662177415e8204802b085401280db00a6000400a80590e661a1c03e8071043e025c01e80f90122136429388110ede02a45538153040e1c24023870b06a230ba054c0a30bba04a2048c0db00e2009402c803d0de501c602c80250e66036c162807109b203c4378407180fa016400a8215004a0b1406d8527101a1ddc078839700262384492855100e22a6c06a8a6f052e377203ec2c505922a8c01280590e660b1406d82c9007a1d940544059858a0b2402c8be5248a204442280010122005403e8bdb0462024a03ec2c5059201f407c821f02d6217c054c37f174901f616282c91545016602c8215004a0b1400080a9058a2ee43ec807c80b3085401282c5000202a40928bcd0fb20162054c0a1072e013a02cc2bd15e5005610a82c500020b2400a835d146202a402c926b102620cc06d80530212038c2ee87d91c924054308922f020a04bc09c88990005))) (q (q (ReplayFast.packedGroup 6 0xda000c63100160afc0008c5900220004001c2c701b2009a000c2c70006099c006800b0c12000431880130046009c00c8047003e0a741c98e2300e60102011c003057e099c005863100fe36544c2401180fe365401e400d84e6000a005c00304e6000c318862d001a0b1c013800b04ce3e6c19a934b22b643ec8418f53062a2d12005c00d0c6218b416380270006099c7cd8e690c12000419a88ef21f618cc3108efd00b6110c0398019032a06440118b4506d23d4c62c82fd00150036318862d1cd21824000800d009e18c4316934b22b63d4c318862d07ae463c0318f9b21061824000801120fa05c471e9078802322b43c3862f062a06ec241813b00e601da006c62d0c6241bc734860900020034477905d07ae463c9a5915b00ae3e6c03190831ea600e418a8035011a0f4c77e83d10f0238f400884350a761d043de907908de449c257848d082214bc1f4400d8c5a18c48378003001e413c0a1841f20fa001477e844318b2155400980b6800718c43168609001a000c2cb8001004a010c8178e691dde007c8c7904f11de00c4035859907ea0dd49268499005641e46cf906f083e41f43d281c105ce14348418f53095e05dc186810c8087009430480010006165c006863100fe010c6cf80451245010e012800d0c6218b40248062804b18c4001862d009a39a400686090002010c053805300b218c431683d107a638f429d801120f211bc01284bf00b9014e0538b4320fa0f5c9a5915b1f36420c0298f5280b3050c027c60d11dd01363d68631001a01fc00185970c5a029c0a74043814e18b481792b500fe10c4814817107a60f440219024807b18c431687ad12d500360018efd0c620afc3d6801d001a18b4026803d11de0a74426403d803200f4316804f00d616641fa869102d601740728081065e20bc4b8817711fd013615f87ad003a0134003c5fd0c62003431688ef109a016400388a308920a4c6ca814880b331644af404d8c621eb401e804f00d616641fa807d267e011e31680e4808b182400087ad00060afc318862d231e23bc03f8d95045100f60068068804f00b40138021179e00f41ce8074807b009c0268bb9000a006c01e807300320d6c048403d804e0afc5768bc9009a00845e78725043247bc51d4027805a00f40268bc9179a3824409875f04320afc57680c701da009c00980ab00e9009e0268bc917722f3470488130ebe0864013806f057e2bb406380ed014e18c4406877701120034034823f054e09f43d68556804f01345e48bcd1c12204c3af8219004e03ba01ec04d17922ee45e68e0910261d7c00c8353004f031c0138aec806f00dc016403b806e17745984037807600dc592403b807629e4014cb2f164e00a403380ad09ea49f4063803c807701ec5978067005214a4409875f0076029c8cf802d007b0afc568403b8076008c037809080772cbc014807b00ce2c9c29488130ebe03ac0578066806f2cbc0148067144246dc409875f164e0d4c0148067144201cc01b91b710221dbc0f391c10142024c59a403780ce29e43d580c880531ca439282a900422cd2013c2bf0059008601080870e6600da010c02d0cd219ac01d82c300421ac4070803d058e0f4403487e50d921a7c04a80d300b2009a010c6b1005219ac34f80790e9e0264010804501160974141404584d200f4882807905861b2436586b1008a1ccc04284a104ba282c37e8047012e020a042c02100f219ac34f874f01ae026404a86690e66341412e808480f319a43358078812b19a4335809500f300ec03c8020812b1b7c1614045812a011401e809d07162a7204ec397012b011404a8b28808b0b1c0224097807a266204ac03d072229fa049c7250259024600386b4804b1c54012408f8c5a03fa01bc089139100ae10080948047138c009c35b030e00dc0098efd0056110c3d24013800e087447991db034a004c047802b09b200dc00388f3001e471c0e0801d000e08748a691db058e0cd40da816f0c620d3c1728022811f08740038821141e15243cd80bb006e003c77e802b09b20b1c19a81b502de070421d801d00470bbc04483bd12ea180c484814307fa008c08881370f5a3a2a01bcefd0bfa001c01b809111e6023c29c83d08123463c01bcefd0bfa00ac16386090c62000401b801f0ae2437c26c83350112001c16782fb035603da01bc5fd000e0b1c4798821011e11242e68037029900ae00381d9003e00aa02ec63300b900ae163814d0055022e252835909450226316802c80cb1ad40504051858e01441c58064805f36540174085a4ae021200ac015020d004e009808a810f005406e40858026043a041c0150e09020600a815a80f700540f240798026152a03bc01513a901b600a89da80cf00544e84065802a275a030c0151379017e00a89ca80b700544fb4055802a26fa028c01513cd013600a89e2809700544f54041802a27e201ad25b0475008600a845080030074000401fa67e008400d801f0c5a03fc15f8c990c621eb40e3801d231e3bf401a8407088608a201ac2c90081008600d801f000a073c0e682c92556010200fc62d13621b2408091010d961bcc16482bf07fe1eb405f801f006a09cc12d80211a6a18c431686091f0613a44c3805f0dea1adc09180df05ee261409f8111200900d6164862d017e1eb408089b10d960afc1ff8003006a) (ReplayFast.packedGroup 4 0x285c0088a6f072e00ea006c0af15ea2f8c0638219107a1d7c409852309b226d426f802f00e20b2c0398a4c800b007c002804b15ea2f8c21b8be88013000c005801d057e0e44006801300322c0456580af018e003c0028c4f069200245348335067e00fc5cb400f8026002c006801906f22edc00d8391159600743d6862d001e313c16c8a6900e6027a007c013042e002c0068019000602bc15f800f160100660098217001a0e4400182bf003e008400c8a75015e2b24007c0c7233e00243ac83350eee003a00cc021003600442564013801a0142008c01f00260242006c0190722002c87d83a7101a1ddc006801f071601b2006c335003a1eb400086310c5a004400d800f05420a6c006400f803a0afc3d68621000218b400d809f071a165c1fe827d1b2a08fc15380c5001d004600582bf00be018400d801080331cc4001800b003a0afc3d68621000218b4057918b00320ff487d84eb018a031c011838d1b2a003e224800f004b00cc7434023866a007c0028c591606286c19f803f15cd0066398812680230cd40a08064800f155c0078b1c8007000c16382bf003a002c008801b0f5a004c01f8597240e001a008c0270032004487d839100ea028402081df15f10046013805b185a00841a48c2a801b4944712800f2479002e1c982c70732)) (q (ReplayFast.packedGroup 3 0x2c00e8631057e1eb431082c7000218b400d8005000e0034025800f011e01540588015096e0ff49a58024801f0a1c14285410b76005c1e0809a801b18b431887ad003a006c16382bf0016000c0048005000e02bc006800f12c20a1c14289230a8245c42dd400f857e0024163800f003a18b43d6800b0006006c002800d011e2a844d98028801f0b1c15f8631003a002c0018009000a006c3d6862d000e18b416387ad057e007400580030012006c002800d1b2a003c26c8a1d005e258404789a0801f086400e82c70c5a1eb415f800b0006002400d8005001a02bc0008523101e204c3ea875f233e03ac1fe80730866) (ReplayFast.packedGroup 0 0xb477e80090006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27916 : (runProg 6 (evenMask 217) (s27916,get4 s27916 0) p27916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h44 h84 h86 h88 h90 h100 h102 h104 h106 h108 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27916 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,Z7622,(R u1 Z3 1)⟩,⟨(R u79 Z751 79),(R Z4888 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1873,(R (R Z5775 u100 100) u112 112),Z1873,Z1873⟩,⟨(R u127 Z2847 127),Z6723,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u84 Z175 84),Z4044,Z7851,(R u84 Z175 84)⟩,⟨(R u22 Z1026 22),(R (R Z5111 u90 90) u112 112),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2154,Z6007,Z2154,Z2154⟩,⟨(R u127 Z3045 127),Z6902,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4412 u90 90),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1298,(R Z5505 u112 112),Z1298,Z1298⟩,⟨Z2369,Z6198,Z2369,Z2369⟩,⟨(R u63 Z3244 63),Z7049,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z594,Z4640,Z594,Z594⟩,⟨(R u30 Z1506 30),Z5607,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2594,Z6478,Z2594,Z2594⟩,⟨Z3488,Z7254,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3773,Z7665,(R u65 Z30 65)⟩,⟨(R u79 Z787 79),(R Z4968 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1930,(R Z5802 u102 102),Z1930,Z1930⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6755,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4134 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u30 (R u22 Z1096 22) 30),(R Z5144 u112 112),(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,⟨(R u108 Z2278 108),Z6051,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3101,Z6936,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z446 65),(R Z4478 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R Z5530 u90 90),Z1364,Z1364⟩,⟨(R (R Z2475 u40 40) u44 44),Z6243,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),Z7110,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4708,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5656 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2664,Z6559,Z2664,Z2664⟩,⟨Z3561,Z7295,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3849,Z7746,(R u65 Z63 65)⟩,⟨Z935,(R Z5002 u100 100),Z935,Z935⟩,⟨(R u104 Z2009 104),(R (R Z5847 u106 106) u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2940 113),Z6819,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4188,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u88 Z1216 88),(R Z5175 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2328,Z6098,Z2328,Z2328⟩,⟨(R u63 Z3137 63),Z6979,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z485,(R Z4528 u106 106),Z485,Z485⟩,⟨Z1404,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1404,Z1404⟩,⟨(R u113 Z2530 113),Z6301,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z7149,Z3318,Z3318⟩⟩,⟨⟨Z693,(R Z4758 u100 100),Z693,Z693⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5715 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2727 113),Z6607,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3645,Z7413,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3980,Z7804,(R u65 Z118 65)⟩,⟨(R u84 Z1004 84),(R Z5040 u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2107,Z5959,Z2107,Z2107⟩,⟨Z2988,Z6872,Z2988,Z2988⟩⟩,⟨⟨Z349,Z4368,Z349,Z349⟩,⟨Z1260,Z5432,Z1260,Z1260⟩,⟨Z2352,Z6139,Z2352,Z2352⟩,⟨Z3211,Z7015,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z545 79),(R Z4588 u100 100),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u30 Z1452 30),(R Z5578 u90 90),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2547 49),Z6411,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,Z7192,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z730 15),(R Z4849 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1786,(R Z5748 u112 112),Z1786,Z1786⟩,⟨Z2781,Z6691,Z2781,Z2781⟩,⟨Z3697,Z7484,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3747,Z7632,(R u1 Z12 1)⟩,⟨(R u15 Z759 15),(R Z4912 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1892,(R (R Z5785 u100 100) u112 112),Z1892,Z1892⟩,⟨Z2859,Z6730,Z2859,Z2859⟩⟩,⟨⟨(R Z189 u100 100),Z4064,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1072 u86 86),Z5116,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2158 u44 44),Z6022,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3056 127),Z6908,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4424,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1302,(R (R Z5511 u90 90) u100 100),Z1302,Z1302⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6210,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3250 127),Z7056,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z602,(R (R Z4658 u106 106) u112 112),Z602,Z602⟩,⟨(R u30 Z1510 30),(R (R Z5618 u102 102) u106 106),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u113 Z2621 113),Z6486,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3496,Z7263,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z35,Z3799,Z7682,Z35⟩,⟨(R Z810 u112 112),(R (R Z4975 u90 90) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1934,(R (R Z5811 u102 102) u112 112),Z1934,Z1934⟩,⟨(R u104 Z2899 104),Z6764,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z256,Z4144,Z256,Z256⟩,⟨(R Z1153 u24 24),(R (R Z5148 u100 100) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),Z6063,(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨Z3108,Z6943,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z452 65),Z4496,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1383,(R (R Z5535 u90 90) u106 106),Z1383,Z1383⟩,⟨(R (R Z2479 u40 40) u44 44),Z6258,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3270 63),Z7116,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4724,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5663 u100 100) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2671 u20 20),Z6567,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3617,Z7322,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,Z7763,(R u65 Z68 65)⟩,⟨(R u84 Z949 84),Z5009,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2029,(R Z5853 u112 112),Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z6827,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4322,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5188 u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2339,Z6106,Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z6993,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4542,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1413,(R (R Z5557 u90 90) u102 102),Z1413,Z1413⟩,⟨(R u113 Z2534 113),Z6314,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,Z7161,Z3326,Z3326⟩⟩,⟨⟨Z708,Z4767,Z708,Z708⟩,⟨Z1723,(R (R Z5721 u102 102) u112 112),Z1723,Z1723⟩,⟨(R u113 Z2738 113),Z6619,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3661,Z7426,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4000,Z7812,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5053 u112 112),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z2130 u106 106),Z5967,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2992,Z6881,Z2992,Z2992⟩⟩,⟨⟨(R Z375 u40 40),(R Z4376 u90 90),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1285 u90 90),Z5443,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2357,Z6158,Z2357,Z2357⟩,⟨Z3220,Z7031,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z556 79),(R Z4600 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,(R (R Z5582 u90 90) u112 112),Z1492,Z1492⟩,⟨(R u49 Z2551 49),Z6419,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,Z7199,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z736 15),Z4857,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1791,Z5752,Z1791,Z1791⟩,⟨(R (R Z2802 u86 86) u102 102),Z6702,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3704,Z7588,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,Z7648,(R u65 Z21 65)⟩,⟨(R u15 Z763 15),Z4919,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1897,(R Z5791 u102 102),Z1897,Z1897⟩,⟨(R (R Z2882 u24 24) u40 40),Z6738,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z4076,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1082 22),(R Z5129 u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2214 u44 44),Z6030,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3063 127),Z6914,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4444 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1306 30),(R (R Z5517 u90 90) u112 112),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6222,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3254 127),Z7070,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4672 u106 106),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u30 (R u22 Z1514 22) 30),(R Z5636 u106 106),(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨(R u113 Z2632 113),Z6534,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3506,Z7270,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,Z7686,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4980,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1944,(R Z5817 u106 106),Z1944,Z1944⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6784,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u22 Z267 22),Z4160,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u88 Z1158 88),(R (R Z5158 u102 102) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2300,Z6071,Z2300,Z2300⟩,⟨(R u108 Z3113 108),Z6961,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z472,Z4506,Z472,Z472⟩,⟨Z1392,(R Z5539 u90 90),Z1392,Z1392⟩,⟨(R u49 Z2515 49),Z6278,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),Z7131,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4732,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,(R Z5679 u102 102),Z1606,Z1606⟩,⟨(R u84 Z2688 84),Z6579,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3632,Z7342,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z87,Z3875,Z7767,Z87⟩,⟨(R u84 Z953 84),(R Z5018 u100 100),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),Z5879,(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u113 Z2958 113),Z6846,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4336 u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1236,(R Z5420 u90 90),Z1236,Z1236⟩,⟨Z2343,Z6119,Z2343,Z2343⟩,⟨(R u127 Z3166 127),Z7000,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4556 u100 100) u102 102),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R u84 Z1429 84),(R Z5565 u90 90),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2538 113),Z6334,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,Z7169,Z3352,Z3352⟩⟩,⟨⟨(R Z718 u94 94),(R Z4815 u90 90),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5733 u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2745 113),Z6627,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3668,Z7444,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z150,(R Z4012 u100 100),Z7816,Z150⟩,⟨(R u84 Z1012 84),(R Z5093 u102 102),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2135,Z5983,Z2135,Z2135⟩,⟨(R (R Z3014 u90 90) u106 106),Z6886,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4384 u90 90) u100 100),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1290,(R Z5457 u106 106),Z1290,Z1290⟩,⟨Z2361,Z6166,Z2361,Z2361⟩,⟨(R Z3227 u94 94),Z7035,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z567,(R (R Z4608 u102 102) u112 112),Z567,Z567⟩,⟨(R Z1496 u94 94),(R Z5586 u90 90),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2571 113),Z6442,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3436,Z7217,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z742 79),(R Z4865 u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1813 u100 100),(R (R Z5759 u100 100) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2806,Z6710,Z2806,Z2806⟩,⟨Z3718,Z7595,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,Z7654,(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R Z4959 u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1919 u102 102),(R (R (R Z5798 u102 102) u106 106) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2886,Z6747,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z227 65),Z4112,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1086 22),(R Z5139 u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u108 Z2223 108),Z6038,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3094 u44 44),Z6920,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4468,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R Z5521 u90 90),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6230,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),Z7101,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z612,(R Z4696 u112 112),Z612,Z612⟩,⟨(R u30 (R u22 Z1518 22) 30),Z5650,(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨(R u113 Z2636 113),Z6546,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,Z7288,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,Z7740,(R u1 Z43 1)⟩,⟨Z864,Z4988,Z864,Z864⟩,⟨(R Z2002 u40 40),(R Z5838 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2921 49),Z6810,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4176 u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1181,(R Z5163 u102 102),Z1181,Z1181⟩,⟨Z2318,Z6090,Z2318,Z2318⟩,⟨Z3119,Z6973,Z3119,Z3119⟩⟩,⟨⟨Z481,(R Z4516 u100 100),Z481,Z481⟩,⟨Z1397,(R (R (R Z5544 u90 90) u100 100) u106 106),Z1397,Z1397⟩,⟨(R u113 Z2526 113),Z6286,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3295 127),Z7136,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4744 u106 106),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5708 u100 100) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),Z6594,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3639,Z7368,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,Z7792,(R u1 Z104 1)⟩,⟨(R u84 Z1000 84),(R Z5027 u102 102),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2083,Z5943,Z2083,Z2083⟩,⟨Z2981,Z6855,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z341 79),(R Z4356 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1254,(R (R Z5427 u90 90) u112 112),Z1254,Z1254⟩,⟨Z2348,Z6130,Z2348,Z2348⟩,⟨(R u30 Z3196 30),Z7010,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4574 u100 100) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1439,(R (R Z5571 u90 90) u106 106),Z1439,Z1439⟩,⟨(R u49 Z2543 49),Z6346,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,Z7173,Z3392,Z3392⟩⟩,⟨⟨(R Z722 u94 94),(R Z4824 u90 90),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1765,(R Z5737 u106 106),Z1765,Z1765⟩,⟨Z2767,Z6666,Z2767,Z2767⟩,⟨Z3682,Z7459,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4028,Z7840,(R Z165 u20 20)⟩,⟨(R u84 Z1016 84),(R Z5104 u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2144,Z5995,Z2144,Z2144⟩,⟨Z3018,Z6898,Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4400 u90 90),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u30 Z1294 30),(R Z5480 u102 102),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2365,Z6182,Z2365,Z2365⟩,⟨(R u63 Z3235 63),Z7041,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4624 u106 106),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u30 (R u22 Z1502 22) 30),(R Z5601 u106 106),(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R u113 Z2575 113),Z6458,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,Z7237,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z747 79),(R Z4875 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1822,(R (R (R Z5770 u100 100) u106 106) u112 112),Z1822,Z1822⟩,⟨(R u127 Z2834 127),Z6716,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3735,Z7601,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3743,Z7627,(R u1 Z4 1)⟩,⟨(R u79 Z752 79),(R Z4894 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1874,(R (R Z5779 u100 100) u112 112),Z1874,Z1874⟩,⟨(R u127 Z2849 127),Z6727,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z178,Z4046,Z7852,Z178⟩,⟨Z1065,(R Z5112 u90 90),Z1065,Z1065⟩,⟨Z2155,Z6015,Z2155,Z2155⟩,⟨(R u127 Z3049 127),Z6904,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4418 u90 90),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u30 Z1299 30),Z5508,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2371,Z6199,Z2371,Z2371⟩,⟨(R u63 Z3247 63),Z7050,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4644,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u30 Z1507 30),(R (R Z5613 u100 100) u112 112),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u49 Z2597 49),Z6479,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,Z7255,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3774,Z7674,(R u65 Z31 65)⟩,⟨(R u79 Z789 79),(R (R Z4969 u90 90) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1931,(R (R Z5803 u102 102) u112 112),Z1931,Z1931⟩,⟨Z2896,Z6761,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z239 65),(R Z4136 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,Z5145,Z1129,Z1129⟩,⟨(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112),Z6054,(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112),(R (R u108 (R (R Z2289 u100 100) u106 106) 108) u112 112)⟩,⟨(R u108 Z3105 108),Z6937,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4480 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R Z5531 u90 90),Z1369,Z1369⟩,⟨(R (R Z2476 u40 40) u44 44),Z6246,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3266 63),Z7112,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4712 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5659 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2668,Z6562,Z2668,Z2668⟩,⟨Z3575,Z7297,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,Z7747,(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z5003 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z2010 104),(R (R Z5849 u106 106) u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2943 113),Z6820,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4314 u90 90),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u88 Z1218 88),(R Z5177 u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2329,Z6099,Z2329,Z2329⟩,⟨(R u63 Z3140 63),Z6980,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z486,Z4532,Z486,Z486⟩,⟨Z1406,(R (R Z5554 u90 90) u102 102),Z1406,Z1406⟩,⟨(R u113 Z2531 113),Z6302,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,Z7150,Z3320,Z3320⟩⟩,⟨⟨Z702,(R Z4759 u102 102),Z702,Z702⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5716 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2731 113),Z6615,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3647,Z7414,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3992,Z7805,(R u65 Z126 65)⟩,⟨(R u84 Z1005 84),(R Z5041 u106 106),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2108,Z5962,Z2108,Z2108⟩,⟨Z2989,Z6878,Z2989,Z2989⟩⟩,⟨⟨Z353,(R Z4370 u90 90),Z353,Z353⟩,⟨Z1274,(R Z5436 u106 106),Z1274,Z1274⟩,⟨Z2353,Z6146,Z2353,Z2353⟩,⟨Z3214,Z7023,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z550 79),(R Z4592 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1464,(R Z5579 u90 90),Z1464,Z1464⟩,⟨(R u49 Z2548 49),Z6412,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3399,Z7193,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z731 15),(R Z4850 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1787,(R Z5749 u112 112),Z1787,Z1787⟩,⟨Z2790,Z6694,Z2790,Z2790⟩,⟨Z3699,Z7486,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7643,(R u1 Z18 1)⟩,⟨(R u15 Z760 15),(R Z4914 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1893,(R Z5786 u100 100),Z1893,Z1893⟩,⟨Z2860,Z6731,Z2860,Z2860⟩⟩,⟨⟨(R u1 Z200 1),(R Z4066 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),(R Z5118 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2162 u44 44),Z6023,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3057 127),Z6909,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4432 u100 100),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1303,(R (R Z5512 u90 90) u102 102),Z1303,Z1303⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z6211,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3251 127),Z7058,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z603,(R (R Z4660 u106 106) u112 112),Z603,Z603⟩,⟨(R u30 (R u22 Z1511 22) 30),(R (R Z5621 u102 102) u112 112),(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨(R u113 Z2622 113),Z6487,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3498,Z7264,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3800,Z7683,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4976 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1941,(R (R Z5812 u102 102) u112 112),Z1941,Z1941⟩,⟨(R u88 Z2900 88),Z6780,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u22 Z261 22),Z4146,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1154 u24 24),(R (R Z5153 u100 100) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6066,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u108 Z3109 108),Z6944,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z459,(R Z4500 u112 112),Z459,Z459⟩,⟨Z1388,(R Z5536 u90 90),Z1388,Z1388⟩,⟨(R u49 Z2509 49),Z6263,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),Z7117,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4726,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5669 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2678,Z6570,Z2678,Z2678⟩,⟨Z3618,Z7331,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,Z7764,(R u65 Z69 65)⟩,⟨(R u84 Z950 84),Z5010,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2066 104),(R Z5863 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2953 113),Z6828,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4324,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u88 Z1228 88),(R Z5189 u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2340,Z6107,Z2340,Z2340⟩,⟨(R u127 Z3154 127),Z6997,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4544,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R u84 Z1425 84),(R (R Z5558 u90 90) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2535 113),Z6319,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,Z7162,Z3327,Z3327⟩⟩,⟨⟨Z710,Z4812,Z710,Z710⟩,⟨Z1735,(R Z5722 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2739 113),Z6622,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3663,Z7430,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,Z7813,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),Z5054,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R Z2131 u106 106),Z5970,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3002,Z6882,Z3002,Z3002⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4378 u90 90),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1286 u90 90),(R Z5454 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2358,Z6159,Z2358,Z2358⟩,⟨Z3224,Z7032,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z557 79),(R Z4604 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1493,(R (R Z5583 u90 90) u112 112),Z1493,Z1493⟩,⟨(R u113 Z2568 113),Z6435,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3418,Z7200,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z737 15),Z4858,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1808,(R (R Z5753 u100 100) u102 102),Z1808,Z1808⟩,⟨(R (R Z2803 u86 86) u102 102),Z6703,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3706,Z7589,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,Z7649,(R u65 Z22 65)⟩,⟨(R u15 Z764 15),(R Z4952 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1911,(R (R Z5792 u102 102) u112 112),Z1911,Z1911⟩,⟨(R (R Z2883 u24 24) u40 40),Z6739,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4086 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1083 22),(R Z5134 u112 112),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 Z2217 108),Z6031,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3071,Z6915,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),(R Z4456 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 Z1307 30),(R Z5518 u90 90),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6223,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z7080,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4680 u112 112),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u30 (R u22 Z1515 22) 30),(R Z5643 u112 112),(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨(R u113 Z2633 113),Z6535,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3536,Z7271,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,Z7687,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4981 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1950 u40 40),(R (R Z5819 u106 106) u112 112),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6790,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z269,(R Z4164 u106 106),Z269,Z269⟩,⟨(R u88 Z1159 88),(R Z5160 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2303,Z6078,Z2303,Z2303⟩,⟨(R u108 Z3114 108),Z6968,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z475,Z4508,Z475,Z475⟩,⟨Z1393,(R Z5540 u90 90),Z1393,Z1393⟩,⟨(R u49 Z2518 49),Z6279,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),Z7133,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4733,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1631 u24 24),(R Z5683 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u84 Z2691 84),Z6587,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3633,Z7353,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3878,Z7768,Z88⟩,⟨Z969,(R Z5019 u100 100),Z969,Z969⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5887,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2965,Z6847,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),Z4340,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1241,(R (R Z5422 u90 90) u102 102),Z1241,Z1241⟩,⟨Z2344,Z6121,Z2344,Z2344⟩,⟨Z3177,Z7006,Z3177,Z3177⟩⟩,⟨⟨Z512,(R (R Z4561 u100 100) u106 106),Z512,Z512⟩,⟨Z1430,(R (R Z5567 u90 90) u106 106),Z1430,Z1430⟩,⟨(R u113 Z2540 113),Z6338,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,Z7170,Z3357,Z3357⟩⟩,⟨⟨Z719,(R (R Z4816 u90 90) u100 100),Z719,Z719⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R Z5734 u106 106) u112 112),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨Z2750,Z6659,Z2750,Z2750⟩,⟨Z3670,Z7450,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z159,(R Z4016 u102 102),Z7817,Z159⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5095 u106 106),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2141,Z5990,Z2141,Z2141⟩,⟨(R (R Z3015 u90 90) u106 106),Z6889,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z380,(R Z4392 u90 90),Z380,Z380⟩,⟨Z1291,Z5462,Z1291,Z1291⟩,⟨Z2362,Z6170,Z2362,Z2362⟩,⟨(R Z3228 u94 94),Z7036,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z568,(R Z4612 u102 102),Z568,Z568⟩,⟨(R Z1497 u94 94),Z5596,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2572 113),Z6443,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3437,Z7224,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z743 79),(R Z4866 u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u100 100),(R (R Z5761 u100 100) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2814 63),Z6711,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3719,Z7596,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3765,Z7657,(R u65 Z26 65)⟩,⟨(R u15 Z768 15),Z4965,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1920 u102 102),(R (R Z5799 u102 102) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u104 Z2888 104),Z6749,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z232 65),Z4118,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 (R u22 Z1093 22) 30),Z5140,(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨(R u108 Z2224 108),Z6039,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3096 u44 44),Z6923,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4470,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1344,(R (R Z5522 u90 90) u100 100),Z1344,Z1344⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6231,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),Z7104,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z618,Z4700,Z618,Z618⟩,⟨(R u30 Z1519 30),Z5652,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2645,Z6547,Z2645,Z2645⟩,⟨Z3553,Z7290,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3842,Z7742,(R u1 Z44 1)⟩,⟨(R Z888 u20 20),Z4989,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u104 Z2004 104),(R (R Z5839 u106 106) u112 112),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2927 49),Z6812,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z295 u102 102),Z4180,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5164 u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2319,Z6091,Z2319,Z2319⟩,⟨Z3124,Z6974,Z3124,Z3124⟩⟩,⟨⟨Z482,(R Z4518 u102 102),Z482,Z482⟩,⟨Z1398,(R (R (R Z5547 u90 90) u100 100) u112 112),Z1398,Z1398⟩,⟨(R u113 Z2527 113),Z6287,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3297 127),Z7142,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z689,(R Z4747 u112 112),Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5710 u100 100) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),Z6595,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3641,Z7374,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3884,Z7793,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5028 u102 102),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2084,Z5954,Z2084,Z2084⟩,⟨Z2984,Z6860,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z343 79),Z4360,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1256,(R Z5429 u90 90),Z1256,Z1256⟩,⟨Z2349,Z6131,Z2349,Z2349⟩,⟨Z3198,Z7012,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4576 u100 100) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u84 Z1440 84),(R (R Z5573 u90 90) u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2544 49),Z6347,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3393,Z7186,Z3393,Z3393⟩⟩,⟨⟨(R Z723 u94 94),(R Z4825 u90 90),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1770,Z5740,Z1770,Z1770⟩,⟨(R u22 Z2768 22),Z6667,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3683,Z7465,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4032,Z7842,(R Z166 u20 20)⟩,⟨(R u84 Z1020 84),(R (R Z5105 u90 90) u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2145,Z5998,Z2145,Z2145⟩,⟨(R u63 Z3024 63),Z6899,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z390,(R Z4402 u90 90),Z390,Z390⟩,⟨(R u30 Z1295 30),(R (R Z5490 u106 106) u112 112),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2366,Z6186,Z2366,Z2366⟩,⟨(R u63 Z3238 63),Z7043,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4628,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u30 Z1503 30),(R Z5604 u112 112),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2576 113),Z6459,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3464,Z7248,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4885 u106 106) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1828,(R (R Z5772 u100 100) u106 106),Z1828,Z1828⟩,⟨(R u127 Z2837 127),Z6719,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3738,Z7606,Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,Z7630,(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R Z4907 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1879,(R Z5780 u100 100),Z1879,Z1879⟩,⟨(R u127 Z2850 127),Z6728,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u84 Z181 84),Z4048,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1070 u86 86),(R Z5113 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2156,Z6018,Z2156,Z2156⟩,⟨(R u127 Z3050 127),Z6905,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4420 u90 90),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u30 Z1300 30),(R Z5509 u90 90),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2372,Z6202,Z2372,Z2372⟩,⟨(R u127 Z3248 127),Z7051,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4648,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u30 (R u22 Z1508 22) 30),(R Z5614 u100 100),(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨(R u49 Z2598 49),Z6482,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,Z7256,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3793,Z7675,(R u65 Z32 65)⟩,⟨(R u79 Z790 79),(R (R Z4970 u90 90) u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1932,(R (R Z5807 u102 102) u112 112),Z1932,Z1932⟩,⟨(R u104 Z2897 104),Z6762,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z244,Z4140,Z244,Z244⟩,⟨Z1141,Z5146,Z1141,Z1141⟩,⟨(R (R u108 (R (R Z2290 u100 100) u106 106) 108) u112 112),Z6055,(R (R u108 (R (R Z2290 u100 100) u106 106) 108) u112 112),(R (R u108 (R (R Z2290 u100 100) u106 106) 108) u112 112)⟩,⟨Z3106,Z6940,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z449 65),Z4484,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,(R (R Z5532 u90 90) u100 100),Z1370,Z1370⟩,⟨(R Z2477 u44 44),Z6254,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3267 63),Z7114,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4716 u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5660,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2669 u20 20),Z6563,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3613,Z7298,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,Z7755,(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R Z5005 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2013 104),(R Z5850 u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2946 113),Z6823,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z300,(R Z4316 u90 90),Z300,Z300⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5183 u112 112),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2330,Z6102,Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z6981,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z496,Z4536,Z496,Z496⟩,⟨Z1407,(R (R (R Z5555 u90 90) u102 102) u112 112),Z1407,Z1407⟩,⟨(R u113 Z2532 113),Z6310,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,Z7151,Z3324,Z3324⟩⟩,⟨⟨Z704,(R Z4761 u106 106),Z704,Z704⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5718 u102 102) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2732 113),Z6617,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3649,Z7422,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3994 u90 90),Z7806,(R u65 Z127 65)⟩,⟨(R u84 Z1006 84),(R Z5051 u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2109,Z5963,Z2109,Z2109⟩,⟨Z2990,Z6879,Z2990,Z2990⟩⟩,⟨⟨Z354,(R Z4372 u90 90),Z354,Z354⟩,⟨(R Z1282 u90 90),Z5441,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2355,Z6147,Z2355,Z2355⟩,⟨Z3215,Z7024,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4593 u102 102) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,(R Z5580 u90 90),Z1490,Z1490⟩,⟨(R u49 Z2549 49),Z6414,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3412,Z7196,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z732 15),(R Z4852 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1788,Z5750,Z1788,Z1788⟩,⟨(R Z2800 u102 102),Z6695,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3701,Z7488,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,Z7644,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),(R Z4917 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1894,(R Z5787 u100 100),Z1894,Z1894⟩,⟨Z2870,Z6735,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z201 1),(R Z4068 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1075,Z5127,Z1075,Z1075⟩,⟨Z2189,Z6026,Z2189,Z2189⟩,⟨(R u127 Z3061 127),Z6911,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z406,(R Z4436 u102 102),Z406,Z406⟩,⟨Z1304,(R (R Z5514 u90 90) u106 106),Z1304,Z1304⟩,⟨(R (R Z2398 u102 102) u112 112),Z6218,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3252 127),Z7062,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4664 u106 106),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u30 Z1512 30),(R Z5623 u102 102),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u113 Z2623 113),Z6490,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3503,Z7268,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,Z7684,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4977 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1942,(R (R Z5813 u102 102) u112 112),Z1942,Z1942⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6781,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z262,Z4148,Z262,Z262⟩,⟨Z1155,(R Z5154 u100 100),Z1155,Z1155⟩,⟨(R (R u108 (R (R Z2294 u100 100) u106 106) 108) u112 112),Z6067,(R (R u108 (R (R Z2294 u100 100) u106 106) 108) u112 112),(R (R u108 (R (R Z2294 u100 100) u106 106) 108) u112 112)⟩,⟨Z3110,Z6945,Z3110,Z3110⟩⟩,⟨⟨Z460,Z4502,Z460,Z460⟩,⟨Z1389,(R Z5537 u90 90),Z1389,Z1389⟩,⟨(R u49 Z2511 49),Z6270,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),Z7128,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4728,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5673 u102 102) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u84 Z2682 84),Z6571,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3619,Z7333,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,Z7765,(R u65 Z70 65)⟩,⟨(R u84 Z951 84),Z5011,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R Z5870 u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,⟨(R u113 Z2955 113),Z6840,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4328,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5418 u90 90),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2341,Z6110,Z2341,Z2341⟩,⟨(R u127 Z3162 127),Z6998,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4550,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1426,(R (R Z5559 u90 90) u106 106),Z1426,Z1426⟩,⟨(R u113 Z2536 113),Z6326,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,Z7167,Z3328,Z3328⟩⟩,⟨⟨Z712,(R Z4813 u90 90),Z712,Z712⟩,⟨Z1736,(R Z5723 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2743 113),Z6623,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3665,Z7431,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,Z4004,Z7814,Z139⟩,⟨(R u84 Z1010 84),(R Z5088 u90 90),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2133 u106 106),Z5979,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3012 u106 106),Z6883,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4379 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1287,(R Z5455 u102 102),Z1287,Z1287⟩,⟨Z2359,Z6162,Z2359,Z2359⟩,⟨(R Z3225 u94 94),Z7033,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z562,(R (R Z4605 u102 102) u112 112),Z562,Z562⟩,⟨(R Z1494 u94 94),(R Z5584 u90 90),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2569 113),Z6438,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,Z7201,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4859 u100 100) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1809,(R (R (R Z5754 u100 100) u102 102) u106 106),Z1809,Z1809⟩,⟨(R (R Z2804 u86 86) u102 102),Z6706,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3710,Z7593,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,Z7650,(R u65 Z23 65)⟩,⟨(R u15 Z765 15),Z4954,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1912,(R (R Z5796 u102 102) u106 106),Z1912,Z1912⟩,⟨(R (R Z2884 u24 24) u40 40),Z6745,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4088 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 (R u22 Z1084 22) 30),Z5137,(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,⟨(R u108 Z2218 108),Z6034,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3086,Z6916,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z423 1),Z4460,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1308,(R Z5519 u90 90),Z1308,Z1308⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6226,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),Z7095,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4684,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u30 Z1516 30),(R Z5648 u112 112),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2634 113),Z6538,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3539,Z7281,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z7737,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4982 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R Z5824 u112 112),Z1977,Z1977⟩,⟨Z2912,Z6791,Z2912,Z2912⟩⟩,⟨⟨Z275,Z4168,Z275,Z275⟩,⟨(R u88 Z1161 88),(R (R Z5161 u102 102) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2304,Z6079,Z2304,Z2304⟩,⟨Z3115,Z6970,Z3115,Z3115⟩⟩,⟨⟨Z478,Z4510,Z478,Z478⟩,⟨Z1394,(R Z5541 u90 90),Z1394,Z1394⟩,⟨(R u49 Z2524 49),Z6282,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),Z7134,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z671,(R Z4737 u90 90),Z671,Z671⟩,⟨(R Z1655 u94 94),(R Z5698 u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2694 u100 100),Z6590,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3635,Z7356,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,Z7773,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5022 u102 102) u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z5891,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨Z2977,Z6852,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z335 79),(R Z4344 u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1247,(R (R Z5424 u90 90) u106 106),Z1247,Z1247⟩,⟨Z2345,Z6122,Z2345,Z2345⟩,⟨Z3194,Z7007,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4562 u100 100) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u84 Z1437 84),(R (R (R Z5568 u90 90) u106 106) u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2541,Z6342,Z2541,Z2541⟩,⟨Z3359,Z7171,Z3359,Z3359⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4819 u90 90) u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5735 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2753,Z6662,Z2753,Z2753⟩,⟨Z3672,Z7451,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4020,Z7838,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5098 u112 112),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2142,Z5991,Z2142,Z2142⟩,⟨(R (R Z3016 u90 90) u106 106),Z6891,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4393 u90 90) u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1292,Z5463,Z1292,Z1292⟩,⟨Z2363,Z6171,Z2363,Z2363⟩,⟨(R Z3229 u94 94),Z7038,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z577,(R Z4616 u102 102),Z577,Z577⟩,⟨Z1499,(R Z5598 u100 100),Z1499,Z1499⟩,⟨(R u113 Z2573 113),Z6454,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3439,Z7226,Z3439,Z3439⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4869 u102 102) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1815 u100 100),(R (R Z5768 u100 100) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2815 63),Z6713,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3722,Z7597,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3767,Z7663,(R u65 Z27 65)⟩,⟨(R u79 Z785 79),(R Z4966 u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1922 u102 102),(R (R Z5800 u102 102) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u88 Z2889 88),Z6751,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z233 65),Z4120,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 (R u22 Z1094 22) 30),(R Z5141 u106 106),(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,⟨Z2235,Z6042,Z2235,Z2235⟩,⟨Z3099,Z6930,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z440 65),Z4472,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,(R (R Z5523 u90 90) u102 102),Z1345,Z1345⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6234,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),Z7106,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4704,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u30 (R u22 Z1520 22) 30),(R Z5653 u100 100),(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨Z2647,Z6555,Z2647,Z2647⟩,⟨Z3559,Z7291,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3847,Z7744,(R u1 Z45 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4991,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u104 Z2006 104),(R (R Z5843 u106 106) u112 112),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2930 49),Z6814,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4184,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5173 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2326,Z6094,Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z6976,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z483,(R Z4520 u102 102),Z483,Z483⟩,⟨Z1400,(R (R Z5548 u90 90) u100 100),Z1400,Z1400⟩,⟨(R u113 Z2528 113),Z6290,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3299 127),Z7144,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u30 Z690 30),Z4753,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5713 u100 100) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2717 49),Z6598,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3642,Z7386,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,Z7794,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5038 u106 106) u112 112),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2104,Z5955,Z2104,Z2104⟩,⟨Z2986,Z6861,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z344 79),Z4364,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1257,(R Z5430 u90 90),Z1257,Z1257⟩,⟨Z2350,Z6134,Z2350,Z2350⟩,⟨Z3208,Z7013,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z543 79),(R Z4580 u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1443 u90 90),(R Z5576 u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2545 49),Z6402,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3394,Z7187,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z727 15),Z4827,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1773,Z5746,Z1773,Z1773⟩,⟨(R u22 Z2769 22),Z6670,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3684,Z7466,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4036 u112 112),Z7849,(R Z167 u20 20)⟩,⟨Z1023,(R (R Z5106 u90 90) u102 102),Z1023,Z1023⟩,⟨Z2146,Z5999,Z2146,Z2146⟩,⟨(R u63 Z3025 63),Z6900,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4408 u90 90) u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1296,(R Z5492 u106 106),Z1296,Z1296⟩,⟨Z2367,Z6194,Z2367,Z2367⟩,⟨(R u63 Z3241 63),Z7044,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4632,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u30 Z1504 30),Z5605,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2577 113),Z6463,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3465,Z7249,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z749 79),(R Z4886 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1834,(R (R Z5773 u100 100) u106 106),Z1834,Z1834⟩,⟨(R u127 Z2840 127),Z6721,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3739,Z7609,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,Z7631,(R u1 Z9 1)⟩,⟨(R u79 Z757 79),Z4910,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1880,(R (R Z5783 u100 100) u112 112),Z1880,Z1880⟩,⟨(R u127 Z2852 127),Z6729,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u84 Z184 84),Z4052,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1071 u86 86),(R Z5114 u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2157 u44 44),Z6019,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3051 127),Z6907,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u104 Z397 104),Z4423,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u30 Z1301 30),(R Z5510 u90 90),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2384,Z6203,Z2384,Z2384⟩,⟨(R u127 Z3249 127),Z7052,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4656 u106 106),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u30 (R u22 Z1509 22) 30),(R Z5615 u100 100),(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨(R u49 Z2610 49),Z6483,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,Z7262,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3794,Z7677,(R u65 Z34 65)⟩,⟨(R u79 Z792 79),(R Z4974 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1933,(R Z5810 u102 102),Z1933,Z1933⟩,⟨(R u88 Z2898 88),Z6763,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z247,Z4142,Z247,Z247⟩,⟨(R Z1150 u24 24),Z5147,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),Z6062,(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨(R u108 Z3107 108),Z6942,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4488 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,(R (R Z5533 u90 90) u102 102),Z1371,Z1371⟩,⟨(R Z2478 u40 40),Z6255,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3269 63),Z7115,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4720 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5662,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2670 u20 20),Z6566,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3616,Z7305,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,Z7758,(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R Z5008 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2016,(R Z5851 u106 106),Z2016,Z2016⟩,⟨(R u113 Z2947 113),Z6826,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4320,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5186,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2338,Z6103,Z2338,Z2338⟩,⟨(R u127 Z3152 127),Z6992,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4540 u112 112),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1410,(R (R Z5556 u90 90) u102 102),Z1410,Z1410⟩,⟨(R u113 Z2533 113),Z6311,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,Z7159,Z3325,Z3325⟩⟩,⟨⟨Z706,(R Z4764 u112 112),Z706,Z706⟩,⟨Z1712,(R Z5720 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2733 113),Z6618,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3651,Z7424,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3996 u90 90),Z7807,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5052 u112 112),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2122,Z5966,Z2122,Z2122⟩,⟨Z2991,Z6880,Z2991,Z2991⟩⟩,⟨⟨Z364,(R Z4374 u90 90),Z364,Z364⟩,⟨(R Z1283 u90 90),Z5442,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2356,Z6155,Z2356,Z2356⟩,⟨Z3217,Z7025,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4596 u102 102) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,(R (R Z5581 u90 90) u112 112),Z1491,Z1491⟩,⟨(R u49 Z2550 49),Z6415,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3413,Z7198,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z735 15),(R Z4855 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1789,Z5751,Z1789,Z1789⟩,⟨(R Z2801 u86 86),Z6699,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3703,Z7577,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3759,Z7646,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),Z4918,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1896,(R Z5788 u100 100),Z1896,Z1896⟩,⟨(R Z2880 u40 40),Z6736,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z207 1),Z4074,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u30 (R u22 Z1081 22) 30),(R Z5128 u100 100),(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,⟨(R Z2212 u44 44),Z6027,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3062 127),Z6913,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4440,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1305 30),(R Z5516 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6219,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),Z7067,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4668 u106 106),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u30 Z1513 30),(R (R Z5634 u106 106) u112 112),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u113 Z2624 113),Z6491,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3505,Z7269,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,Z7685,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4979,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1943,(R Z5816 u102 102),Z1943,Z1943⟩,⟨(R u88 Z2903 88),Z6783,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4156 u102 102),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u88 Z1156 88),(R Z5156 u100 100),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2295,Z6070,Z2295,Z2295⟩,⟨(R u108 Z3111 108),Z6959,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z471,Z4504,Z471,Z471⟩,⟨Z1390,(R (R Z5538 u90 90) u112 112),Z1390,Z1390⟩,⟨(R u49 Z2514 49),Z6271,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),Z7129,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4730,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5676 u102 102) u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2684,Z6578,Z2684,Z2684⟩,⟨Z3620,Z7341,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,Z7766,(R u65 Z71 65)⟩,⟨(R u84 Z952 84),(R (R Z5017 u100 100) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R Z5871 u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,⟨(R u113 Z2956 113),Z6844,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4332 u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,(R Z5419 u90 90),Z1235,Z1235⟩,⟨Z2342,Z6118,Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z6999,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4552,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u84 Z1428 84),(R Z5564 u90 90),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2537 113),Z6327,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,Z7168,Z3351,Z3351⟩⟩,⟨⟨Z715,(R Z4814 u90 90),Z715,Z715⟩,⟨Z1737,(R Z5724 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2744 113),Z6626,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3666,Z7432,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,Z4008,Z7815,Z141⟩,⟨(R u84 Z1011 84),Z5091,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z2134 u106 106),Z5982,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3013 u90 90),Z6884,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4380 u90 90),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u30 Z1289 30),Z5456,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2360,Z6163,Z2360,Z2360⟩,⟨(R Z3226 u94 94),Z7034,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z565,(R (R Z4606 u102 102) u112 112),Z565,Z565⟩,⟨(R Z1495 u94 94),(R Z5585 u90 90),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2570 113),Z6439,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3434,Z7215,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4864 u100 100) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1812 u100 100),(R (R (R Z5757 u100 100) u102 102) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6707,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3716,Z7594,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,Z7651,(R u65 Z24 65)⟩,⟨(R u15 Z766 15),Z4955,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1918 u102 102),(R (R Z5797 u102 102) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6746,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4108 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 (R u22 Z1085 22) 30),(R Z5138 u100 100),(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,⟨(R u108 Z2219 108),Z6035,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3092 u44 44),Z6917,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4466,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,(R Z5520 u90 90),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6227,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),Z7097,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4692,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u30 (R u22 Z1517 22) 30),(R Z5649 u112 112),(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨(R u113 Z2635 113),Z6539,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,Z7287,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,Z7739,(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4987 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R Z5828 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2920 49),Z6808,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z284,Z4172,Z284,Z284⟩,⟨(R u88 Z1162 88),(R Z5162 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2312,Z6087,Z2312,Z2312⟩,⟨(R u108 Z3116 108),Z6972,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z480,Z4512,Z480,Z480⟩,⟨Z1395,(R (R (R Z5542 u90 90) u100 100) u102 102),Z1395,Z1395⟩,⟨(R u113 Z2525 113),Z6283,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3294 127),Z7135,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z686,Z4740,Z686,Z686⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5704 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,Z6591,Z2700,Z2700⟩,⟨Z3637,Z7361,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,Z7791,(R u1 Z92 1)⟩,⟨(R u84 Z999 84),(R (R Z5025 u102 102) u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),Z5915,(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,⟨Z2978,Z6854,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z340 79),Z4348,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1248,(R Z5426 u90 90),Z1248,Z1248⟩,⟨Z2347,Z6123,Z2347,Z2347⟩,⟨(R u30 Z3195 30),Z7008,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4572 u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u84 Z1438 84),(R (R Z5569 u90 90) u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2542 49),Z6343,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,Z7172,Z3380,Z3380⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4822 u90 90) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5736 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2761,Z6663,Z2761,Z2761⟩,⟨Z3680,Z7458,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4024 u106 106),Z7839,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5103 u90 90),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2143,Z5994,Z2143,Z2143⟩,⟨(R (R Z3017 u90 90) u106 106),Z6893,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4396 u90 90) u106 106),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u30 Z1293 30),(R (R Z5469 u100 100) u112 112),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2364,Z6174,Z2364,Z2364⟩,⟨(R u63 Z3234 63),Z7040,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z579,(R Z4620 u102 102),Z579,Z579⟩,⟨(R u30 Z1501 30),(R Z5599 u102 102),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u113 Z2574 113),Z6455,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3452,Z7236,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4872 u102 102) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1821,(R (R Z5769 u100 100) u106 106),Z1821,Z1821⟩,⟨(R u63 Z2826 63),Z6714,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3733,Z7599,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3771,Z7664,(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R Z4967 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1929,(R (R Z5801 u102 102) u106 106),Z1929,Z1929⟩,⟨(R u88 Z2892 88),Z6754,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z237 65),Z4130,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1095 22),Z5143,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2241,Z6043,Z2241,Z2241⟩,⟨(R u108 Z3100 108),Z6934,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4476 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1355,(R (R Z5525 u90 90) u106 106),Z1355,Z1355⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6242,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),Z7108,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4706,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1553,(R Z5654 u102 102),Z1553,Z1553⟩,⟨Z2655,Z6558,Z2655,Z2655⟩,⟨Z3560,Z7292,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3848,Z7745,(R u65 Z62 65)⟩,⟨Z917,(R Z4995 u106 106),Z917,Z917⟩,⟨(R u104 Z2007 104),(R Z5846 u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2932 49),Z6817,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4186,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5174 u106 106) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2327,Z6095,Z2327,Z2327⟩,⟨(R u63 Z3128 63),Z6978,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z484,Z4524,Z484,Z484⟩,⟨Z1401,(R (R Z5550 u90 90) u100 100),Z1401,Z1401⟩,⟨(R u113 Z2529 113),Z6298,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,Z7146,Z3317,Z3317⟩⟩,⟨⟨(R u30 Z691 30),Z4757,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5714 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2719 49),Z6599,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3644,Z7387,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3976,Z7795,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5039 u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2105,Z5958,Z2105,Z2105⟩,⟨Z2987,Z6870,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z346 79),Z4366,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1259,Z5431,Z1259,Z1259⟩,⟨Z2351,Z6135,Z2351,Z2351⟩,⟨Z3209,Z7014,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z544 79),(R Z4584 u100 100),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1447,(R (R Z5577 u90 90) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2546 49),Z6410,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,Z7190,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z728 15),Z4836,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1774,(R Z5747 u112 112),Z1774,Z1774⟩,⟨(R u22 Z2773 22),Z6671,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3686,Z7477,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z172,Z4040,Z7850,Z172⟩,⟨(R u22 Z1025 22),(R (R Z5108 u90 90) u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2153,Z6006,Z2153,Z2153⟩,⟨(R u63 Z3037 63),Z6901,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4410 u90 90),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1297,(R Z5493 u106 106),Z1297,Z1297⟩,⟨Z2368,Z6195,Z2368,Z2368⟩,⟨(R u63 Z3242 63),Z7045,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z593,(R Z4636 u112 112),Z593,Z593⟩,⟨(R u30 (R u22 Z1505 22) 30),Z5606,(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨Z2593,Z6470,Z2593,Z2593⟩,⟨Z3467,Z7253,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z750 79),(R Z4887 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1871,(R Z5774 u100 100),Z1871,Z1871⟩,⟨(R u127 Z2846 127),Z6722,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3741,Z7620,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27916 ok27916)
