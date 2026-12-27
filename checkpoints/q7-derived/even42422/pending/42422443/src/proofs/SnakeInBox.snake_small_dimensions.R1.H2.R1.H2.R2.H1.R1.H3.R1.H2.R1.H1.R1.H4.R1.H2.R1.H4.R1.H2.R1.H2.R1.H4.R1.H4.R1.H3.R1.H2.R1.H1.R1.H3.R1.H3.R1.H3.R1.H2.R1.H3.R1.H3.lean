import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s10226 : Store4 := (node (node (node (node (node (lf 155659) (lf 68725987057693) (lf 11677384750) (lf 155659)) (node (lf 10537312403) (lf 141303419347153) (lf 860285395295158292) (lf 10537312403)) (node (lf 1053944579064422562) (lf 8657838145) (lf 936825695286984716) (lf 1053944579064422562)) (node (lf 1053962173196812426) (lf 3228021) (lf 1053962173196812426) (lf 1053962173196812426))) (node (node (lf 172037) (lf 1925349) (lf 12482871354) (lf 172037)) (node (lf 51131384569877) (lf 1675407238955417700) (lf 120959097602084) (lf 51131384569877)) (node (lf 12550824083) (lf 3309861) (lf 114356189265968) (lf 12550824083)) (node (lf 5436465229) (lf 622627) (lf 5436465229) (lf 5436465229))) (node (node (lf 13624254603) (lf 16040911047) (lf 16107044960) (lf 13624254603)) (node (lf 1269903) (lf 16846119099) (lf 990896932791222314) (lf 1269903)) (node (lf 9224227824150620029098) (lf 3408193) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1966289) (lf 16912449552) (lf 1966289) (lf 1966289))) (node (node (lf 11745222795) (lf 138554573168874) (lf 105012755988492) (lf 11745222795)) (node (lf 319523) (lf 2105591) (lf 990896933999181884) (lf 319523)) (node (lf 516151) (lf 3408225) (lf 516151) (lf 516151)) (node (lf 1794139) (lf 16912449560) (lf 1794139) (lf 1794139)))) (node (node (node (lf 1204357) (lf 138553297944732) (lf 113261375242286) (lf 1204357)) (node (lf 1261025489527685140) (lf 140753663525072) (lf 990896931314827284) (lf 1261025489527685140)) (node (lf 1433647) (lf 3293453) (lf 114354578391076) (lf 1433647)) (node (lf 5167996941) (lf 3424633) (lf 5167996941) (lf 5167996941))) (node (node (lf 10000375941) (lf 8929278100447367282850) (lf 13825065024) (lf 10000375941)) (node (lf 103914386137229) (lf 2007269) (lf 105014769303590) (lf 103914386137229)) (node (lf 2007219) (lf 3162411) (lf 891816087292264508) (lf 2007219)) (node (lf 5436465169) (lf 10469212176) (lf 5436465169) (lf 5436465169))) (node (node (lf 1155085) (lf 7315742795) (lf 138554572243056) (lf 1155085)) (node (lf 1318945) (lf 68727329235005) (lf 108864469516336) (lf 1318945)) (node (lf 1548349) (lf 3547567) (lf 1548349) (lf 1548349)) (node (lf 1794259) (lf 131948912148496) (lf 1794259) (lf 1794259))) (node (node (lf 13892968591) (lf 7449927727) (lf 860285394758287372) (lf 13892968591)) (node (lf 1466531) (lf 2056431) (lf 129755190755432) (lf 1466531)) (node (lf 11806492703664705503264) (lf 3514795) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1126020867820241050) (lf 102265050841116) (lf 1126020867820241050) (lf 1126020867820241050)))) (node (node (node (lf 1204359) (lf 12987084341976450695200) (lf 138550143057966) (lf 1204359)) (node (lf 3959660571) (lf 7718199347) (lf 105014769303588) (lf 3959660571)) (node (lf 35737416622097) (lf 3293461) (lf 134148204068900) (lf 35737416622097)) (node (lf 6241755149) (lf 3187075) (lf 6241755149) (lf 6241755149))) (node (node (lf 1097860) (lf 893029) (lf 16912449600) (lf 1097860)) (node (lf 8117414157133615939732) (lf 2023655) (lf 108864469516326) (lf 8117414157133615939732)) (node (lf 2007189) (lf 3227955) (lf 8117504252211544850506) (lf 2007189)) (node (lf 7583965261) (lf 12482723856) (lf 7583965261) (lf 7583965261))) (node (node (lf 85771370446980) (lf 15906726059) (lf 138546787385408) (lf 85771370446980)) (node (lf 2214797329) (lf 139104664527037) (lf 129755190755376) (lf 2214797329)) (node (lf 68723839311901) (lf 3359055) (lf 68723839311901) (lf 68723839311901)) (node (lf 1728661) (lf 85767007469592) (lf 1728661) (lf 1728661))) (node (node (lf 3422724115) (lf 16175194319) (lf 990896930777956364) (lf 3422724115)) (node (lf 1315106069256880132) (lf 1153058960071049406) (lf 990868890009763852) (lf 1315106069256880132)) (node (lf 15503843527) (lf 3309923) (lf 15503843527) (lf 15503843527)) (node (lf 53332555817037) (lf 10469965852) (lf 53332555817037) (lf 53332555817037)))) (node (node (node (lf 7158066364012550996100) (lf 942181) (lf 16107044918) (lf 7158066364012550996100)) (node (lf 14698373275) (lf 16309182643) (lf 108864469516324) (lf 14698373275)) (node (lf 1466419) (lf 3391773) (lf 108858631045168) (lf 1466419)) (node (lf 113813078204559) (lf 3359103) (lf 113813078204559) (lf 113813078204559))) (node (node (lf 5033517067) (lf 827429) (lf 16107044940) (lf 5033517067)) (node (lf 188431) (lf 8389615675) (lf 12818645030) (lf 188431)) (node (lf 11437512784544503480342) (lf 3522871) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7584096337) (lf 14630469648) (lf 7584096337) (lf 7584096337))) (node (node (lf 10470137988) (lf 13429788191944845590604) (lf 131948912312396) (lf 10470137988)) (node (lf 6509830161) (lf 9335178535360133824700) (lf 945860937054306354) (lf 6509830161)) (node (lf 16980091037) (lf 3342675) (lf 16980091037) (lf 16980091037)) (node (lf 134155184259220) (lf 622616) (lf 134155184259220) (lf 134155184259220))) (node (node (lf 14161436819) (lf 1974385) (lf 105013292859412) (lf 14161436819)) (node (lf 58827831894059) (lf 8658034801) (lf 936825693676109836) (lf 58827831894059)) (node (lf 860241) (lf 3285391) (lf 860241) (lf 860241)) (node (lf 51133398229021) (lf 85769960652828) (lf 51133398229021) (lf 51133398229021))))) (node (node (node (node (lf 9518673074317735018500) (lf 68725718491165) (lf 102266258800686) (lf 9518673074317735018500)) (node (lf 10537312389) (lf 140753663541484) (lf 860290892853379092) (lf 10537312389)) (node (lf 1053937981793255562) (lf 17249050865) (lf 846758097833033748) (lf 1053937981793255562)) (node (lf 5436448843) (lf 3277173) (lf 5436448843) (lf 5436448843))) (node (node (lf 303109) (lf 1990885) (lf 12483035194) (lf 303109)) (node (lf 51131384569869) (lf 2007283) (lf 12818645028) (lf 51131384569869)) (node (lf 1089973376418857106) (lf 3326245) (lf 120953259130928) (lf 1089973376418857106)) (node (lf 53331750412365) (lf 196624) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 11476787339) (lf 135255904018630) (lf 983136) (lf 11476787339)) (node (lf 1564827) (lf 2072701) (lf 105014769811498) (lf 1564827)) (node (lf 9224227824150620029082) (lf 3440961) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1728595) (lf 6442975248) (lf 1728595) (lf 1728595))) (node (node (lf 13892706443) (lf 138554371817700) (lf 105012756004876) (lf 13892706443)) (node (lf 352291) (lf 2105583) (lf 105015977771068) (lf 352291)) (node (lf 1564859) (lf 3440993) (lf 1564859) (lf 1564859)) (node (lf 104576584825608357357961242) (lf 6442975256) (lf 104576584825608357357961242) (lf 104576584825608357357961242)))) (node (node (node (lf 1335429) (lf 794719) (lf 11677728814) (lf 1335429)) (node (lf 153933305790484) (lf 1990771) (lf 105013293416468) (lf 153933305790484)) (node (lf 26941189349415) (lf 3457297) (lf 936852081955274788) (lf 26941189349415)) (node (lf 6241787981) (lf 3449251) (lf 6241787981) (lf 6241787981))) (node (node (lf 1171591) (lf 860261) (lf 786496) (lf 1171591)) (node (lf 121508719730829) (lf 8121147447) (lf 12818186278) (lf 121508719730829)) (node (lf 12685041813) (lf 3244331) (lf 936852083566051388) (lf 12685041813)) (node (lf 62128917192783) (lf 85767007469584) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 42333143965709) (lf 7315742763) (lf 16912449656) (lf 42333143965709)) (node (lf 2214830105) (lf 114852675792889672658288700) (lf 111063492804656) (lf 2214830105)) (node (lf 35738222026781) (lf 3260741) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990867) (lf 113256140750864) (lf 1990867) (lf 1990867))) (node (node (lf 10035389081661512728588) (lf 7449731119) (lf 860290892316508172) (lf 10035389081661512728588)) (node (lf 160531180961796) (lf 2056383) (lf 134153237332072) (lf 160531180961796)) (node (lf 1630403) (lf 3539297) (lf 1630403) (lf 1630403)) (node (lf 1126020867820175514) (lf 10469507100) (lf 1126020867820175514) (lf 1126020867820175514)))) (node (node (node (lf 1335431) (lf 106390194929471084095471648) (lf 12482723894) (lf 1335431)) (node (lf 6107144219) (lf 16443662515) (lf 12818186276) (lf 6107144219)) (node (lf 62126769446959) (lf 3326229) (lf 990895278289027120) (lf 62126769446959)) (node (lf 7315496973) (lf 3219847) (lf 7315496973) (lf 7315496973))) (node (node (lf 1138699) (lf 7315693605) (lf 13825065036) (lf 1138699)) (node (lf 8117414155484147122316) (lf 1693423836756623476) (lf 111063492804646) (lf 8117414155484147122316)) (node (lf 134153036513428) (lf 3309875) (lf 936859780147445834) (lf 134153036513428)) (node (lf 5436448785) (lf 524304) (lf 5436448785) (lf 5436448785))) (node (node (lf 9463480452) (lf 15772246187) (lf 113256140750924) (lf 9463480452)) (node (lf 4362346521) (lf 139104127525053) (lf 134153237332016) (lf 4362346521)) (node (lf 1423205656064114716) (lf 3162451) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16443482323) (lf 11677319192) (lf 16443482323) (lf 16443482323))) (node (node (lf 5570207763) (lf 16175194287) (lf 105012756545548) (lf 5570207763)) (node (lf 30239724199943) (lf 8658067577) (lf 8117333081340843999244) (lf 30239724199943)) (node (lf 1035941177349128326) (lf 3342691) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68725987057755) (lf 85767007682588) (lf 68725987057755) (lf 68725987057755)))) (node (node (node (lf 2483134469) (lf 942183) (lf 983094) (lf 2483134469)) (node (lf 1286173) (lf 9224480056519836713138) (lf 111063492804644) (lf 1286173)) (node (lf 63225878470707) (lf 3178789) (lf 936859778536783920) (lf 63225878470707)) (node (lf 1071971074416656582) (lf 3383707) (lf 1071971074416656582) (lf 1071971074416656582))) (node (node (lf 9597722763) (lf 16443613413) (lf 16912449612) (lf 9597722763)) (node (lf 1319067) (lf 16980599027) (lf 129755190755366) (lf 1319067)) (node (lf 33539064487979) (lf 3359035) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510223377) (lf 786448) (lf 6510223377) (lf 6510223377))) (node (node (lf 1171471) (lf 139104396091627) (lf 138546787385420) (lf 1171471)) (node (lf 6510092321) (lf 9445872510601273245884) (lf 990896933328093234) (lf 6510092321)) (node (lf 138551150198940) (lf 3391835) (lf 138551150198940) (lf 138551150198940)) (node (lf 1728711) (lf 786456) (lf 1728711) (lf 1728711))) (node (node (lf 1220629) (lf 62129454063665) (lf 105013292875796) (lf 1220629)) (node (lf 10994736874783047434250) (lf 8658034785) (lf 990868890009862156) (lf 10994736874783047434250)) (node (lf 1663051) (lf 3457393) (lf 1663051) (lf 1663051)) (node (lf 68725718605853) (lf 981870487116922908) (lf 68725718605853) (lf 68725718605853))))) (node (node (node (node (lf 1106053) (lf 14832853149) (lf 11677466670) (lf 1106053)) (node (lf 1286293) (lf 132507124990160) (lf 891817739512496148) (lf 1286293)) (node (lf 1053944578863022218) (lf 3162371) (lf 990873288056373268) (lf 1053944578863022218)) (node (lf 6241755211) (lf 3309941) (lf 6241755211) (lf 6241755211))) (node (node (lf 1155205) (lf 1925351) (lf 138550948364346) (lf 1155205)) (node (lf 85837127663781805736280084) (lf 16980549861) (lf 129755190755364) (lf 85837127663781805736280084)) (node (lf 1548467) (lf 3162407) (lf 7674737350748855124028) (lf 1548467)) (node (lf 6510223439) (lf 4295163920) (lf 6510223439) (lf 6510223439))) (node (node (lf 13624369291) (lf 8121098345) (lf 16912449632) (lf 13624369291)) (node (lf 1237135) (lf 68727329366109) (lf 1098983323848310826) (lf 1237135)) (node (lf 9224227824150619963546) (lf 3506497) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 185825116184594) (lf 113254932774928) (lf 185825116184594) (lf 185825116184594))) (node (node (lf 11745222791) (lf 138554573168868) (lf 860280996711710732) (lf 11745222791)) (node (lf 417827) (lf 2105535) (lf 990907379560972370) (lf 417827)) (node (lf 1564847) (lf 3473761) (lf 1564847) (lf 1564847)) (node (lf 121510733439179) (lf 95667980976156) (lf 121510733439179) (lf 121510733439179)))) (node (node (node (lf 1597573) (lf 778331) (lf 131953073193006) (lf 1597573)) (node (lf 153933775577110) (lf 7852679251) (lf 1062954525352886292) (lf 153933775577110)) (node (lf 130854635823274) (lf 3490065) (lf 990902974870536228) (lf 130854635823274)) (node (lf 5436448781) (lf 3506553) (lf 5436448781) (lf 5436448781))) (node (node (lf 1237127) (lf 7047258149) (lf 16107044928) (lf 1237127)) (node (lf 6936696433977169445004) (lf 7986798647) (lf 105015306240038) (lf 6936696433977169445004)) (node (lf 1548437) (lf 3162419) (lf 990895279094595644) (lf 1548437)) (node (lf 53331750412305) (lf 11677319184) (lf 53331750412305) (lf 53331750412305))) (node (node (lf 9887797112474035109892) (lf 7181262891) (lf 1135002771931004974) (lf 9887797112474035109892)) (node (lf 4362346525) (lf 114852675792889672121417788) (lf 114362027737136) (lf 4362346525)) (node (lf 68723839311931) (lf 3293509) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810643) (lf 131948912312336) (lf 1810643) (lf 1810643))) (node (node (lf 10035389090458612408334) (lf 16175194347) (lf 909832137485139980) (lf 10035389090458612408334)) (node (lf 160535408844834) (lf 2023663) (lf 666609713886167052) (lf 160535408844834)) (node (lf 1663171) (lf 3162467) (lf 1663171) (lf 1663171)) (node (lf 1126020317460381850) (lf 10469605404) (lf 1126020317460381850) (lf 1126020317460381850)))) (node (node (node (lf 1597575) (lf 12987084341976450596896) (lf 524342) (lf 1597575)) (node (lf 12550643867) (lf 16577880243) (lf 105015306240036) (lf 12550643867)) (node (lf 62125695688721) (lf 3424537) (lf 936857579513495600) (lf 62125695688721)) (node (lf 100949364644900102929465358) (lf 3391869) (lf 100949364644900102929465358) (lf 100949364644900102929465358))) (node (node (lf 2885787659) (lf 958565) (lf 14630469708) (lf 2885787659)) (node (lf 8117414157133615890572) (lf 1693423836756623464) (lf 115461539381286) (lf 8117414157133615890572)) (node (lf 65424633258023) (lf 3424567) (lf 990902975675990090) (lf 65424633258023)) (node (lf 62128917192781) (lf 622608) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 10470137994) (lf 1941613) (lf 119853210615884) (lf 10470137994)) (node (lf 6509830169) (lf 9445872513900345131196) (lf 860290894866645042) (lf 6509830169)) (node (lf 12685107357) (lf 3277139) (lf 12685107357) (lf 12685107357)) (node (lf 2007261) (lf 12482723864) (lf 2007261) (lf 2007261))) (node (node (lf 5570453523) (lf 16040911055) (lf 1062954524816015372) (lf 5570453523)) (node (lf 56628540203047) (lf 8658067553) (lf 846753699786522636) (lf 56628540203047)) (node (lf 663623) (lf 3178861) (lf 663623) (lf 663623)) (node (lf 53332555816989) (lf 85768350040092) (lf 53332555816989) (lf 53332555816989)))) (node (node (node (lf 106501) (lf 13060808272824844976162) (lf 16912449590) (lf 106501)) (node (lf 33537050976269) (lf 2007157) (lf 114362027737124) (lf 33537050976269)) (node (lf 11289920813158002606098) (lf 3227941) (lf 990902974870536240) (lf 11289920813158002606098)) (node (lf 1071971074416623758) (lf 1335312) (lf 1071971074416623758) (lf 1071971074416623758))) (node (node (lf 10403029131) (lf 16376496357) (lf 13825212494) (lf 10403029131)) (node (lf 1319055) (lf 16980599019) (lf 134153237332006) (lf 1319055)) (node (lf 94905178124558541550665754) (lf 3277117) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7583965201) (lf 16107044880) (lf 7583965201) (lf 7583965201))) (node (node (lf 3154255887) (lf 139104396091621) (lf 1135026961187078234) (lf 3154255887)) (node (lf 1319068) (lf 115457138689183988937637950) (lf 105015306682418) (lf 1319068)) (node (lf 532543) (lf 3318163) (lf 532543) (lf 532543)) (node (lf 1630359) (lf 16107044888) (lf 1630359) (lf 1630359))) (node (node (lf 1243006692703223812) (lf 111225898279995991999184976) (lf 860280997248581652) (lf 1243006692703223812)) (node (lf 10994736881380117200906) (lf 8658034753) (lf 909804097522712588) (lf 10994736881380117200906)) (node (lf 50033081294923) (lf 3482023) (lf 50033081294923) (lf 50033081294923)) (node (lf 68725987057741) (lf 9298140883638609985564) (lf 68725987057741) (lf 68725987057741))))) (node (node (node (node (lf 1138821) (lf 16980353181) (lf 11677564974) (lf 1138821)) (node (lf 3691192343) (lf 140753663541456) (lf 909832138022010900) (lf 3691192343)) (node (lf 8633913991695749628042) (lf 3285391) (lf 936830093333495828) (lf 8633913991695749628042)) (node (lf 7315497035) (lf 3252619) (lf 7315497035) (lf 7315497035))) (node (node (lf 1220741) (lf 1990891) (lf 622656) (lf 1220741)) (node (lf 85837127663781805736280076) (lf 2072821) (lf 134153237332004) (lf 85837127663781805736280076)) (node (lf 1466517) (lf 3211559) (lf 8117459208518689669180) (lf 1466517)) (node (lf 7583965263) (lf 6442647568) (lf 7583965263) (lf 7583965263))) (node (node (lf 13624500363) (lf 1925227) (lf 16107110512) (lf 13624500363)) (node (lf 855771900466610318) (lf 68727329366077) (lf 105015977410608) (lf 855771900466610318)) (node (lf 9224227823600260169882) (lf 3522881) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1522279352254488594) (lf 6443073552) (lf 1522279352254488594) (lf 1522279352254488594))) (node (node (lf 13892706439) (lf 1957999) (lf 105012756086796) (lf 13892706439)) (node (lf 1400995) (lf 2056439) (lf 120959097700444) (lf 1400995)) (node (lf 11806492703664705601568) (lf 3490145) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 121510733373595) (lf 10469425180) (lf 121510733373595) (lf 121510733373595)))) (node (node (node (lf 1138823) (lf 778319) (lf 11677925422) (lf 1138823)) (node (lf 153933775577108) (lf 7852679219) (lf 12818104356) (lf 153933775577108)) (node (lf 130854635823246) (lf 3277077) (lf 990906273405468708) (lf 130854635823246)) (node (lf 7315628109) (lf 3539321) (lf 7315628109) (lf 7315628109))) (node (node (lf 1630343) (lf 7852630117) (lf 983104) (lf 1630343)) (node (lf 8117288054694580748428) (lf 2023667) (lf 105015977410598) (lf 8117288054694580748428)) (node (lf 2007229) (lf 3195187) (lf 8117477228414757322822) (lf 2007229)) (node (lf 6510223437) (lf 442384) (lf 6510223437) (lf 6510223437))) (node (node (lf 9887797112474236461060) (lf 15906726091) (lf 138546787123254) (lf 9887797112474236461060)) (node (lf 6509830173) (lf 139104664527069) (lf 12818645040) (lf 6509830173)) (node (lf 68723570860061) (lf 3342661) (lf 68723570860061) (lf 68723570860061)) (node (lf 2007251) (lf 10469212184) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 16175194343) (lf 945860934504169484) (lf 1204243)) (node (lf 1315106069256880132) (lf 1958079) (lf 909804095509135372) (lf 1315106069256880132)) (node (lf 178127595208708) (lf 3260771) (lf 178127595208708) (lf 178127595208708)) (node (lf 1810525) (lf 10469769244) (lf 1810525) (lf 1810525)))) (node (node (node (lf 1204363) (lf 843877) (lf 786486) (lf 1204363)) (node (lf 14698127515) (lf 16846315699) (lf 105015977410596) (lf 14698127515)) (node (lf 62126769446929) (lf 3490073) (lf 990900775847247920) (lf 62126769446929)) (node (lf 114912858300615) (lf 3416479) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 5033271307) (lf 7852564517) (lf 786508) (lf 5033271307)) (node (lf 270359) (lf 8389615707) (lf 120959097602086) (lf 270359)) (node (lf 11437512784544503578646) (lf 3506487) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53331750395921) (lf 13825064976) (lf 53331750395921) (lf 53331750395921))) (node (node (lf 85771370446980) (lf 13429734148749317144652) (lf 1135026961187029068) (lf 85771370446980)) (node (lf 4362346513) (lf 9445872513900345000124) (lf 891817741525762098) (lf 4362346513)) (node (lf 16980091067) (lf 3293523) (lf 16980091067) (lf 16980091067)) (node (lf 1810581) (lf 524312) (lf 1810581) (lf 1810581))) (node (node (lf 12013707411) (lf 16040714415) (lf 1098983321835044876) (lf 12013707411)) (node (lf 10847144912193109418018) (lf 8658067521) (lf 909804095509233676) (lf 10847144912193109418018)) (node (lf 860231) (lf 3244397) (lf 860231) (lf 860231)) (node (lf 68725718605901) (lf 1080949679992700956) (lf 68725718605901) (lf 68725718605901)))) (node (node (node (lf 2483200005) (lf 1892581) (lf 12482773050) (lf 2483200005)) (node (lf 51129237020685) (lf 1675405039932162148) (lf 115461539381284) (lf 51129237020685)) (node (lf 11289920815357025861650) (lf 3260709) (lf 990906273405468720) (lf 11289920815357025861650)) (node (lf 1712209) (lf 1597456) (lf 1712209) (lf 1712209))) (node (node (lf 11476770955) (lf 7047274535) (lf 131955220676686) (lf 11476770955)) (node (lf 1564833) (lf 16980598971) (lf 105014769352746) (lf 1564833)) (node (lf 94905178124558541550600218) (lf 3350935) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1712334) (lf 983056) (lf 1712334) (lf 1712334))) (node (node (lf 5301985295) (lf 131957302051044) (lf 860268902083624972) (lf 5301985295)) (node (lf 303139) (lf 2105595) (lf 945860937725395004) (lf 303139)) (node (lf 516155) (lf 3375457) (lf 516155) (lf 516155)) (node (lf 135254024700054) (lf 983064) (lf 135254024700054) (lf 135254024700054))) (node (node (lf 1243008891726479364) (lf 132507192107217) (lf 105013292957716) (lf 1243008891726479364)) (node (lf 837765199679471754) (lf 8657969249) (lf 8117504218126684389388) (lf 837765199679471754)) (node (lf 1053955576127045770) (lf 3178869) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 53332555702301) (lf 1134992876326617116) (lf 53332555702301) (lf 53332555702301))))))
set_option maxRecDepth 524288 in
private def p10226 : Prog := (q (q (ReplayFast.packedGroup 6 0x12b414881d30969013e144822d06360c6418f836f091e007c190831100fe01f407f80fd097a026c0278163025e12bc0a5809d01ca118c25682930246002400b805081fb013c06680fd05420a7c0a882f7095e059c1a18125066a12b408f811c81ff08e424740f98156056a06fc48f01be03fc25e832f01fe12f407e848f046e0a2400f8321063e0c441b780f8845b0e1c24740ff891e007c11c80ff064203ba07fc48f04720a2400f8311069a01fc0b780a1031e12bc25d82d1051503e603f82a105860a2a027c04f097205dc01282ad0961013e23180ff09520a64257848f097208b4027801f01de0c741bb832106120c44144816302ca101420f80f9053a12ec1aa8191096e0b4c0ad809b00fd0d5624784b9045a013c00f80ef06420c2418e8377053212bc07f84a902c6107c0b2840501f20a7425d834d07260e4425e809b05a2056a14ec16303260964119839081ff0a64257848f097208b4027801f01de0c741bb83210612058c0b28395020203fc25d82470066064c02682590467026c1194299809e01ec05f80c302920a640568463013a0faa14cc299073212b214cc299025212f214cc149091e12e4116804f003e03bc18f836f06420c4403d8163053a03f40998257096a0d541508297829e107a145c09b02c602840ad84ae81fb0a3c07e84ac851301cc03884b5095a095e0b1807980f20a6409142338586056a07ec16305160a3409180790969013e23d812d009e049c256404f891e0a2425d8233095e03b418d8329073212ac14484bb095e123c0b1816508c6006c07e8405083e12a4027838b022a095a144c289095d03ae075848e8513058c20f8395052d013e247823305120e2c190831d06120ddc0c9804f029e096212bc48f05120c741bb82330326095a1ccc163083e0b3414b4397881e04441df42cd82c60594166439582c605941174391806a01321c5c16302ca091c1248107008e12ca07ec13b049603f2166c03f01fd0a5e09d84a881cf039c0864295852e0a5215cc2b905990e1e00f80ea84d7017c135430d861a05a21c1c30101b206ec10a436b82320a740994339842a047c19c836a823f021c155811e86fb035404641f1810e0dd202cc05903fa07fc0f883fc86f70214056437585f604f606a813c86e302540aa80ac86db02540a24369807e040e128810280d309dc0344337862e0cda1b0c02700610cee030810e80d301a408742f1817201b2015c0270056006216ec3690a990b2e043808c857b13ec0c284f6855f0abc178417d82fa09ae1358194852b0a5417842b7803a0132156c02f006109a60c881890a39012e0a7804a845f0944080415f81b60c0410a413f81b204f610a838b0119029e0b382b70119029616081ec812307240f6404b857202440af820105ea033c105835f06c20cec15e8371027e04f405280a7059a0b2c117803504960a3c038804b04ae0dd4194831906da03ec08e82ad04d20b721a2c2330512150412c40bb868a02ec10a430d861a0d1209cc36702710de60c684fa856f0c5c1a241e3856e078a1b4c37106c100ae015802d018d0d7617a82010a9908be165822f0599084617d8210869308bc1c34347832615220aec15d0a8d0cb6126832c865f007c1974213845a03ba075c0df01d505a60ae816881f7038c07d416181ae14ea09cc20b0425047e0b0813881ef038407b40ed81be03b2072c0e5023d083e0ae853682cf05740b34195841e065219fc349068d0ce61a48338861b0da4186431786d20c5a191c33f06450c261ae830886af0d741ab437386fa0dea1b8c39707290d6e1cb835a85bb0e6c16e435187360d4219dc39b06750dbe1bc8382867b0de419e436d87220db2001c39100050d4e1c8835285bb0e6416e421d86de08721b6c36d04390c161b9821c841b0dc410e4003860a000a09ec15f027904fe0af813e83c708340f1454d84160842282c0db0a0902d618080b48a9709342a5454382da150a144c23301e105ce0b28288821b059408640ff81ce03fa081c0e7020504060738100828f058c0a3414182c60502082c0e70209048e0748122820f039c083416b82d605ca0bfc16d02fd06060b6818087170d8c18ac38b06290cd61c583348a27096c12e822880c3019403080188a0b082c180821084df1414289809d09f50856105821484db09bc136822887130e2c1c4414382c6050a08ec0e5023905160b18144821f059408740fd81c600d407e4549803a15222a5c0e3007203f22a4c23102dd0d361ae834c86230d741884313867e0c4a2a3c2f702cd151611782c704b10cb601c80fa86330e44196413782c204da05ac15d01690af61cb831885770af415d822880b30fb40fa843480ab015400380588a8701040c04367868a02ee1b48366816b036c0b440b3816602ec05a454186ee0c7229fc2d304410e1e16282a081e3037c00d80f086ef0e1c1bb453d858e0a821c9c235004205ba1aac07300fd0cbe11b80f0861f0de4187432b811a0b6e15a831706d20e32144c273021d0a1614282e305110b6616c82df05b50ca61c88328860f0c1c1aa4327864e0e4c197432587220c92185c387065509961b2826186fa0c2a110c2650442098229dc05d022201b2077c0df01dd14e617282df012a050a1e5c3cb036206e40d384528797068422c81bb079106860d781b303420f2a29bc0db02cd) (q (ReplayFast.packedGroup 6 0x44420683dd04ee10fc0d4844101be111a09cc20102a203e206fc1f10831032e065825501de09dc13383cb01be015c09c80f4820b04142058277034e10f206fc26708560f5c0dc80d501be09142174077810e01da09fc11900ed04e612280db01bd01f6180813900f904f617d80d5067104de0a8841c825703bc09540df85fe037c10a4105836a06ac0828277086504d61558087065504ae1de8129881a044421640cd882a045c1d740b7819a05440ae408f86b60d02004c2e905c60022045c08f016e022a08fc1cd03bd047617e80a6805b00b40ef411b8132051a08ac2ab05b6025a083c2fb01aa0852007c0870279001e003800e820b109c0898406814f034c05340ff81a603da07ec3d7022e0e8a07dc0db01ed03e6282836700f903de18080bb00f903d621780f3822e0efa077c0ef022a044c1d940ef880a045c1d640eb85560ad2072c1270159038e0d6843e81c30f040a683b081bf0d941b9827c81970aa411e400f801e00c2055c02f02d5025e06882ca806706ec09f401d803a00ca02fc05f02f901fe105821080fb0c041074075840a01d203bc2ab026d01d60e4809703d101ce120816a80e3068403883c70352114a038c1bb034a0f12037c06f037606e40d783c880df01bc1e681b1078d01be0de81b308b1011602281e70301015e08b83ba80ab089c1118262809f038c085832c808309440824039843e01f2019c19102dd00a616080990289008613482bc802f093c0bf4009854a0b52001c0090002008c11c80170266000c234845f08d601c4077831b06420c74191831906220ddc03f80a1006611c407281d3052211ba001c0390472008c001848301de01c418d832106a60c441a6807f02de073c0ea84df00421382001c023047203bc190834d02de0c4418d8329064600e400182cd08fa04ec2a5848705d6030c0e781d503d200a40374003854e0c640b2807100fe02840ea81cf09ca0a44072811d0276053c0a584c10006113201cc2390046120426a80ef06420c4401c80a103aa136a01cc07f00e6073c26c402183f200e200bc0090002005c234845f00aa015a00bc009000201d400b804109b9005e09782cd029208e4011801f02ca01c402784c509a6042c0778017080a0c8409a831107a6103c03f80cb05fa059c01082b2809f01c4027407581fa122a037c489031e123200bc017063603bc10c8217023a0c9c07b4017864a0c6400b4057825e11da02ac0710472008c027c28f01de058c190831f06220dbc03f8233054101060bb80eb09ad00e603a8038807f08e407640398522071a019c13b009e119403881650142053c0a58471006611d4167844f089a046c0014033830e092412c4003803e03840b1816501ea03cc1828003048e00cc0834021867e0e3a004c00108c2008424a803908f2002409884a7046a125c01f807503a2127a01fc13b051e0394199833106320d5c185837f05420b1c16484a50942152c24d802903c207940e3849e8073125405f80c300f604cc01c81d5016100e624b82cd092204ec0b183e9083e0a9c0a884248043000424a8461025a04bc23c84a700e200841478039070a0c4403f809b007d00e611a802102c60a84161815b013602ac03f84a1061e0d241a584a502de062c0c2849d0936010412784a302fe05dc01c403f80aa118201cc1970931005e07b821b0239000608f80010252129a000c11f08c20004004c2cd0921000608f8257093e0a341168461000201dc23c81630246002403780170042015c01f84a5005207840e38359062600e201fc11f04ae127c146822d08c2000403b847902c6048c004806f002e00fc15082c301fe0d2407c4057893e0a3401f82a105d6030c24d81ed049a015c1618021061e0c1c03f81c7013607ec10484a080af007c070823f043900fe0108385062200e603f809b00ad000612b849f051a089c01f84910002129406f812b05420dfc1a981c703c2150c24d8039049a03ea095c22704460b0c13140df81be049c23c40fb865200fc24880fb003d0006113803f0922095c24f828d003e092c106800101be11e40958497058e0a841bf832901f708dc07d420d844e00fc248824b04ae127c146825f08f204ac24b82c7054208341c0835706ee071c129854484bf089c12b849f051a097c1c282a105860a2212fc28d04bd0a260b182c7058a03e624b80f90941083600f80e1041a08fe11f84a284bf0d5c1a681c70726094e0f081870a86126a11bc10b092508b608f822b0945047e11c8163038a047c1168476823f049c0e2845f04ae11bc011811e845b0a4c09182258012004401841c5804a00c40a9c00f00a5047e077828d00e60c6c1a981c481ff0a3429e403f82c6059401f40fd804a05dc156848481d70094156404f88ca013c23640df80e201cc24a8257093d02a610f822504bd01de0b18077024501f61128262807f00fc083405182ee1322027c16302ca011e1298047020d00a61278542803f013c25b801f08f6123c175816301860594011807d031e06440c284bb08c612cc12780290082150c08381e90952095c25680eb063e0cf4028809b015212bc09d815302620b2425e407d891e0136011823902de0d3c19180ee806f00dc19083090099013e00f81d708f5007e027828901be12dc116831b06320c7c1b7848f003e0c84188807f00fa03fc07e84bd0252) (ReplayFast.packedGroup 6 0x5bc072800f005d008602a810302660464094802901ae0084059837103de032401e8191031e047404b80ce807b0174070807f06c60c54017815d019900be200841502a60eba010c0a10412013c0b481d90386023c010817501da061c0bb831b027a00f406c402d800e01a4081819f04aa01ec1b0812d024e075c042802d005e0b9c03e8141011602240e0831504f20d8c025811101aa04fc10181348223017408383bb022210aa016c02d06c1025e04b833700ed04f60c484f2826f0ecc1d783bf016e0e8a09ac3cf07de0f9c0f883f080270bec0094125823a06440c7817f002a033a08ec15b085d036603e816100be04f41f381370829025604a80d8821b025408680d10785023e21d83ed084e023c21a410d812a03641f1404b88760fb41da83a10842012c21b40df8882111c06f83dc81b30364086408988220f9420180890815016609a817c809f013c02c83f507fe07dc1fd404f823a013a074c27502490066074801882ff05fc22040a3880a028c205419380120374095419187ae028c1ed418f882a028c20b41718776110408b842a809f013c0b841778a4e05dc296406380c606720c6c04d0a11062e026850a830f14d40bb852e82e3116c0fc845c80cf019c1bc851e80cf06440c584f880c7018c033416d85c605b2092c171024906161fc83d107ee0eac00a83f2830706bc0d983ba83030ed40dd843681ab10c405184448027035400940cf8766028c1dd404b8096033a0bfc0a3085904d60c6813482fb14cc0c48500805b0744016417582ea06140c484f082eb13bc0c8850c823b07fc08e411585fa0452067c0cf06b90486090851b031213e20b0c175085d054e0dd816080f301e409940db8a62143c27f81890099032e12e830301b6032c157414f816e10aa0a1c15307ad02260a7808880fb0f5c1ed814300f9029e0a680a682f702dc02fc05f085505560a183d680fb05541ec81af00f905d61f881510895056e051844282ab0f840fe83d882a70f840a683d480bf017c222414387c205441e7407384e201ca09ac18309f9049615882428237056c092811a824702ac0824121831a060c27b407980f2076208dc2c1023502e6181828281330b7c05c40118412073404c4005800a0042086c0d507490376020810c818f050c29581770a49018600580c1017a0184056401180220032058c0c1017a02c2029c20501ba031a01dc03b00a500660b1812100760062039c073020904760fa820108ad02ee0028152816f021c08e403385ea00ca057c1fd00f9024e06982fd026900a609181250051023e0fd808e805700ac057406780ce0062047c09303c6023c05b400d801a02ea030c00d00c100ae006802a81b7003428940cb801a0aea00cc00d003102e617482868113033c044401d846a0072050c2390171025606d80a081130bd4065403182aa0252009c10701120d8a005c00b002600c20b0c161070502261558087062a0cd41c4808900ee0acc03d836a813f027c13740a38602028a0b6c2e905ad05861328160822b0aac159401585f20452006c015001a00c208ac245022905ae138819a82d3076c0ec416789d2064c239415d810e0df2079c42f01e6111a020c2510081051e142800904c60516181828680870b841768286808301040808043021d04a614a812281af093c0c040b9845604a2052c165080d000609381450001028606980d7074d027e04f84ed014213d2041c16d0476020a04cc0990149020e127822880fb036c03e408182b20b62030c08101060182046c16901720d0c18a808c80db035c186806c811b03440464145809202b2073c15506d902ee073833a80a3014426740a381b602ea04fc09f0146140a072c2fb01c900b6017802c8213109c08483ec80e700bc039414382ea05e4294413f8a4605dc28b40f781ee10aa094c2350a210416082851502ee1482084c14b084104160bc81750a3102ee05d80b481ef0fbc0a5842281cb0bf41798450819708040654095812a03940a1404f840607ec22a403d8652013a01dc03d0076031a07ac187076903be085840681c707f421c405783fe10e2004c05700ba0024066c16f074501761cb842e8013015c07080cd001201741de839f073a09c413683af02ce021c06a814706c60cd409f80f480bb015c07080cd025209c40bf81ad01c6044402e40e381aa051c1b18315012e1002066c0ef00af09cc02b83dd04e6110413b827301c5015e0668057085503d617482ed03960a8c14d40cd81fa03d4084810503e20332070c16b0775032e16e82b880bf05441f7405d83e21052004c05d0776032c02e83a3028a0354138827305d20edc1d683b502ce0efc0a3835f01ee0d440a4826b00be05ec1dc80e104ba0022070c3c101c2054404c83a9040a07aa0a2c3b300bb032c138827302de05740be80cb04e605ac06c8271028a051c1b2826106be0d441b18335030e0ba4133818f022201742148195031201aa0c7c40501fe05240a6815108060f9404a8143023201dc200417d819609cc2078111085d05760be825d02b9061e2138111080d05fe2148111081105f62088111086105be1e9811107ad05ae21581110815059e1db83b503460eea0aec1bf0509051e17d8214828b06b40db843281c7106407181f1088d038e07183bc81d7021c17c81f106fa09ec18b838d01d5032e065842d077a))) (q (q (ReplayFast.packedGroup 5 0xa60bd842a804b105408b84188033009400c402780520a12011c0af07b5005e00b83ae803f0a9c00f4011802210aa010c30304e60a1a00fc159003e021410380b2803f081c0ac8085010202c40b68079057e039c0878368802f0e8c1d98017062a006a00bc3b3002e0f041a18363016a057c004819f028a007a00bc139001a021401083b903e603e4282814906c60cd41c48016804304e40068075010e0bec16080a70761007e095801580d20f2a001c0250005001621783d7085a005420a40018002001200ec0010195006e06982ca802f01dc1b58114800700ec000c0030002005c23384930046084c190834d02f21334007834709a1000e0008003003605e406f8245004d006e0008165000610340b28245081d000e17782e50055000600e84e302c60bbc00f80030082007405f80c302ca133c261810b080a100c09d814b09ba000400640038006005e02480388007059c0108003003a058c0b284c7097e011c265822f059a04042688467048e08c40b18493002e0d140a882968007006c00e801f017e030c0b28003009202b400680ef006d006e00e801b0086124c233803f006a0c8418482b7013600ba01bc03708fd010e00f810b014900860b280f4803b010c02484a3007e0c841a6812f09d6013400e816709ce008429f404388e600e600d8002805f058c0174037813a131a019c095021900ae143800f050500a603481be804f044c2174021801e001417282ef050d006e05d8360802f006c01b80f0801b0fbc00681348023034417e808d00d900361f681b70751001e0438032800b0014037800700d204ac09240078152003c09180a90156001c00b822100de0894007812b001203cc0c980df021e00340ab824500c2009c063850700b2140404e8184800b003c002825b06060974143814700e50016003800f007200140558069002207740108181031900860908067049e035c0cc804500a50046016818301e9001602a8039001e010c003822500160014138806902d60674031810301ae020c06080bd018a009c01481330236047c0154005801e0414003801700e2003c04c8009005a001406e817306c2030405e83710022024402780da801f07140108165033e012c0a4812f025a00b4007805105a605a2025c02102c602fc0618165033e00b4263818f032204741bd81f101ed00be08484c6804307140cf8021025e04c40df82a703aa01a4059802d001e027c05180cf00be054c1f54021801600840df80e9038209fc065402d80ba038401781f1019900860e081bf005a001c0348225033e0a0413f80210292003e09b800f0322063c08e803d83e2053a007c05d01c2) (ReplayFast.packedGroup 3 0xe00183df000e110a007c00307be110c00980090172001e22583bf000e106a001c0030292003c01e83db01f60f5a007c41701f61052001c01302e6004c00180170026002401583030006003c20e81f107c1003e009800300ca031405e805b001200ac18182df0066003c00c810703e20d9420a826102a20534035800d08260124018401985be05540a18031003214e2007c013000600841eb8023004e003c0c5402183e203fc20a4003882e000c1ed4015802606fc010401381e605c401480250026052405b80eb0859004e00a8012804b00941d7402981fa0f72001c00900560c0c0708173017a0314014800300c1)) (q (ReplayFast.packedGroup 2 0x40794003801600060018001033e0022001c001033e000c0164005800a0eca004c033023a033c0c88011020e0d94130800880030a140e28000801701bc092400985e20dd2003c441085a001c00480570019002600f80e30891001e2828363062a0f7400d84188007004c0058009001e000c00e80e90029) (ReplayFast.packedGroup 1 0x60004006800900160014122809280030004003400d800200a2005c0010049001600080048013))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10226 : (runProg 5 (evenMask 217) (s10226,get4 s10226 0) p10226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  intro h22 h34 h36 h68 h72 h84 h86 h88 h90 h92 h100 h102 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u76 := (R u108 (R u92 (R u68 Z611 68) 92) 108)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u84 (R u68 Z1004 68) 84) 92)
  have u82 := (R u92 (R u84 (R u68 Z1010 68) 84) 92)
  have u116 := (R u92 (R u84 (R u68 Z1016 68) 84) 92)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u98 := (R u34 Z1712 34)
  have u44 := (R u108 Z2242 108)
  have u107 := (R (R (R u108 (R (R Z2293 u76 76) u100 100) 108) u112 112) u124 124)
  have u106 := (R (R (R u108 (R (R Z2294 u76 76) u100 100) 108) u112 112) u124 124)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u42 := (R u106 Z2136 106)
  have u43 := (R u107 Z2189 107)
  have u111 := (R u127 (R u107 (R u79 Z2446 79) 107) 127)
  have good : Claims4 f s10226 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z2364,(R (R (R Z5314 u22 22) u86 86) u91 91),(R u1 Z12 1)⟩,⟨(R u90 Z491 90),Z2899,Z6118,(R u90 Z491 90)⟩,⟨(R Z1071 u86 86),(R u63 Z3274 63),(R Z7019 u116 116),(R Z1071 u86 86)⟩,⟨(R Z1922 u102 102),Z3845,(R Z1922 u102 102),(R Z1922 u102 102)⟩⟩,⟨⟨(R u34 (R u1 Z44 1) 34),(R u113 Z2526 113),(R (R (R Z5354 u22 22) u86 86) u102 102),(R u34 (R u1 Z44 1) 34)⟩,⟨Z690,(R (R Z2990 u26 26) u42 42),(R Z6218 u82 82),Z690⟩,⟨(R u90 Z1267 90),Z3495,(R (R Z7549 u88 88) u116 116),(R u90 Z1267 90)⟩,⟨(R u36 Z2031 36),(R (R (R Z4277 u22 22) u86 86) u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩⟩,⟨⟨(R u65 Z227 65),(R u113 Z2632 113),(R (R (R Z5412 u22 22) u86 86) u112 112),(R u65 Z227 65)⟩,⟨(R u79 Z748 79),(R u127 Z3166 127),Z6334,(R u79 Z748 79)⟩,⟨Z1495,Z3615,Z1495,Z1495⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R Z4798 u22 22) u72 72) u86 86),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z2803 u86 86) u102 102),(R Z6034 u82 82),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u127 Z3249 127),Z6518,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z3759,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2295,(R (R (R Z4951 u22 22) u76 76) u86 86),Z2295,Z2295⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z2398 u102 102) u112 112),(R (R Z5319 u22 22) u86 86),(R u65 Z21 65)⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z2911 u88 88) u116 116),Z6154,(R (R Z588 u28 28) u44 44)⟩,⟨Z1129,Z3378,(R (R Z7208 u82 82) u88 88),Z1129⟩,⟨(R u34 Z1931 34),Z3860,(R u34 Z1931 34),(R u34 Z1931 34)⟩⟩,⟨⟨(R u65 Z66 65),(R u113 Z2540 113),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u65 Z66 65)⟩,⟨Z714,(R u106 (R u90 Z3011 90) 106),(R Z6234 u83 83),Z714⟩,⟨(R u92 (R u90 Z1318 90) 92),Z3517,(R Z7702 u116 116),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u36 Z2037 36),(R (R (R Z4752 u22 22) u72 72) u86 86),(R u36 Z2037 36),(R u36 Z2037 36)⟩⟩,⟨⟨Z247,(R u49 Z2706 49),(R (R Z5416 u22 22) u86 86),Z247⟩,⟨Z758,Z3196,(R Z6366 u88 88),Z758⟩,⟨Z1500,Z3620,Z1500,Z1500⟩,⟨(R u107 (R u106 Z2110 106) 107),(R (R Z4873 u72 72) u102 102),(R u107 (R u106 Z2110 106) 107),(R u107 (R u106 Z2110 106) 107)⟩⟩,⟨⟨(R u79 Z346 79),(R u63 Z2824 63),Z6050,(R u79 Z346 79)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u127 Z3254 127),(R Z6702 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1631 u28 28),Z3763,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R Z2344 u111 111),(R (R Z5076 u22 22) u86 86),(R Z2344 u111 111),(R Z2344 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z2477 u44 44),(R (R Z5326 u22 22) u86 86),(R u65 Z25 65)⟩,⟨(R u15 Z621 15),(R u49 Z2932 49),(R Z6174 u82 82),(R u15 Z621 15)⟩,⟨Z1190,Z3418,(R (R Z7291 u82 82) u116 116),Z1190⟩,⟨(R u34 Z1942 34),Z3866,(R u34 Z1942 34),(R u34 Z1942 34)⟩⟩,⟨⟨(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100),(R u49 (R u34 Z2547 34) 49),(R (R (R Z5372 u22 22) u86 86) u96 96),(R (R (R (R u68 Z189 68) u72 72) u76 76) u100 100)⟩,⟨Z720,(R u127 (R u107 Z3061 107) 127),(R Z6258 u83 83),Z720⟩,⟨(R u92 (R u90 Z1330 90) 92),Z3557,Z7799,(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u36 Z2042 36),(R (R (R Z4787 u22 22) u72 72) u86 86),(R u36 Z2042 36),(R u36 Z2042 36)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R u113 Z2733 113),(R (R Z5749 u96 96) u112 112),(R (R Z295 u72 72) u102 102)⟩,⟨(R u15 Z763 15),Z3221,(R Z6394 u88 88),(R u15 Z763 15)⟩,⟨Z1516,Z3680,Z1516,Z1516⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z4912 u76 76) u102 102),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩⟩,⟨⟨(R u1 Z414 1),(R u127 Z2840 127),Z6086,(R u1 Z414 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R u127 (R Z3263 u111 111) 127),(R Z6913 u82 82),(R (R Z889 u22 22) u26 26)⟩,⟨(R u107 Z1808 107),Z3773,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2350,(R (R (R Z5086 u22 22) u86 86) u124 124),Z2350,Z2350⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u49 Z2511 49),(R (R (R Z5349 u22 22) u86 86) u91 91),(R u65 Z34 65)⟩,⟨(R u79 Z660 79),(R u113 Z2958 113),(R Z6198 u82 82),(R u79 Z660 79)⟩,⟨Z1235,Z3452,(R (R Z7536 u88 88) u116 116),Z1235⟩,⟨Z2016,Z3880,Z2016,Z2016⟩⟩,⟨⟨(R u1 Z213 1),(R u49 (R u34 Z2551 34) 49),(R (R (R Z5387 u22 22) u86 86) u102 102),(R u1 Z213 1)⟩,⟨(R u15 Z735 15),(R u63 Z3128 63),(R (R Z6282 u83 83) u116 116),(R u15 Z735 15)⟩,⟨(R Z1366 u28 28),Z3579,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u36 Z2047 36),(R (R (R Z4794 u22 22) u72 72) u86 86),(R u36 Z2047 36),(R u36 Z2047 36)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z2778 u22 22),(R (R Z5811 u102 102) u112 112),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u15 Z767 15),Z3228,Z6426,(R u15 Z767 15)⟩,⟨(R u90 Z1545 90),Z3706,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R (R (R (R Z4943 u22 22) u76 76) u86 86) u102 102),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩⟩,⟨⟨(R u65 Z452 65),Z2859,(R Z6102 u82 82),(R u65 Z452 65)⟩,⟨Z1038,(R u63 Z3269 63),(R Z6952 u88 88),Z1038⟩,⟨(R u36 (R u34 Z1830 34) 36),Z3823,(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨Z2357,(R (R Z5163 u102 102) u124 124),Z2357,Z2357⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z2368,(R (R Z5315 u22 22) u86 86),(R (R u1 Z18 1) u33 33)⟩,⟨(R u90 Z502 90),(R (R Z2907 u88 88) u116 116),Z6126,(R u90 Z502 90)⟩,⟨(R Z1072 u86 86),(R u127 Z3292 127),(R Z7084 u88 88),(R Z1072 u86 86)⟩,⟨(R u34 Z1925 34),Z3847,(R u34 Z1925 34),(R u34 Z1925 34)⟩⟩,⟨⟨(R u34 (R u1 Z45 1) 34),(R u113 Z2527 113),(R (R (R Z5359 u22 22) u86 86) u112 112),(R u34 (R u1 Z45 1) 34)⟩,⟨Z691,(R u106 (R u90 Z3001 90) 106),(R (R Z6222 u82 82) u116 116),Z691⟩,⟨(R Z1287 u91 91),Z3496,(R (R Z7561 u88 88) u116 116),(R Z1287 u91 91)⟩,⟨Z2032,(R (R (R (R Z4735 u22 22) u72 72) u76 76) u86 86),Z2032,Z2032⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2645 u83 83) u116 116),(R (R (R (R Z5413 u22 22) u86 86) u112 112) u124 124),(R u65 Z232 65)⟩,⟨(R u79 Z749 79),Z3177,(R Z6338 u116 116),(R u79 Z749 79)⟩,⟨Z1496,Z3616,Z1496,Z1496⟩,⟨Z2083,(R (R (R Z4855 u72 72) u96 96) u112 112),Z2083,Z2083⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z2804 u86 86) u102 102),(R Z6038 u83 83),(R u79 Z341 79)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u127 Z3250 127),(R Z6522 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z3760,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2318,(R (R (R Z5008 u76 76) u96 96) u112 112),Z2318,Z2318⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u63 (R u15 Z2411 15) 63),(R (R (R Z5323 u22 22) u86 86) u112 112),(R u65 Z22 65)⟩,⟨(R (R (R Z589 u4 4) u28 28) u44 44),Z2912,(R Z6158 u116 116),(R (R (R Z589 u4 4) u28 28) u44 44)⟩,⟨Z1130,Z3395,(R Z7241 u82 82),Z1130⟩,⟨(R u34 Z1935 34),Z3861,(R u34 Z1935 34),(R u34 Z1935 34)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),(R u49 (R u34 Z2544 34) 49),(R (R (R (R Z5369 u22 22) u86 86) u96 96) u112 112),(R u68 (R u65 Z115 65) 68)⟩,⟨Z717,(R u63 Z3025 63),(R (R Z6238 u83 83) u88 88),Z717⟩,⟨(R u90 Z1320 90),Z3521,(R Z7715 u116 116),(R u90 Z1320 90)⟩,⟨Z2038,(R (R Z4759 u72 72) u102 102),Z2038,Z2038⟩⟩,⟨⟨Z262,(R u49 Z2707 49),(R (R (R Z5417 u22 22) u86 86) u124 124),Z262⟩,⟨(R u15 Z759 15),Z3200,(R Z6370 u88 88),(R u15 Z759 15)⟩,⟨Z1503,Z3637,Z1503,Z1503⟩,⟨(R u107 (R u106 Z2112 106) 107),(R (R Z4879 u72 72) u112 112),(R u107 (R u106 Z2112 106) 107),(R u107 (R u106 Z2112 106) 107)⟩⟩,⟨⟨(R Z375 u4 4),(R u63 Z2826 63),Z6058,(R Z375 u4 4)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R u127 Z3256 127),(R Z6706 u116 116),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3764,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2345 u111 111),(R (R (R Z5077 u22 22) u86 86) u96 96),(R Z2345 u111 111),(R Z2345 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2478,(R (R (R Z5340 u22 22) u86 86) u91 91),(R u65 Z26 65)⟩,⟨(R u15 Z622 15),(R u113 Z2947 113),(R (R Z6178 u82 82) u88 88),(R u15 Z622 15)⟩,⟨Z1191,Z3420,(R Z7518 u88 88),Z1191⟩,⟨(R u34 Z1943 34),Z3868,(R u34 Z1943 34),(R u34 Z1943 34)⟩⟩,⟨⟨Z194,(R u49 Z2548 49),(R (R (R Z5382 u22 22) u86 86) u102 102),Z194⟩,⟨Z722,(R (R Z3094 u28 28) u44 44),(R Z6262 u83 83),Z722⟩,⟨(R u90 (R Z1339 u82 82) 90),Z3560,(R Z7800 u116 116),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u36 Z2043 36),(R (R (R (R Z4788 u22 22) u72 72) u86 86) u96 96),(R u36 Z2043 36),(R u36 Z2043 36)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R u113 Z2745 113),(R (R Z5792 u102 102) u112 112),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u15 Z764 15),Z3223,(R Z6398 u88 88),(R u15 Z764 15)⟩,⟨(R (R Z1525 u22 22) u26 26),Z3697,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u106 Z2168 106),(R (R (R Z4937 u22 22) u76 76) u86 86),(R u106 Z2168 106),(R u106 Z2168 106)⟩⟩,⟨⟨(R u1 Z415 1),(R u127 Z2841 127),(R Z6090 u116 116),(R u1 Z415 1)⟩,⟨Z934,(R u63 Z3265 63),Z6942,Z934⟩,⟨(R Z1814 u100 100),Z3774,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2351,(R (R Z5118 u91 91) u102 102),Z2351,Z2351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u49 Z2515 49),(R (R (R (R Z5350 u22 22) u86 86) u91 91) u124 124),(R u1 Z41 1)⟩,⟨Z671,Z2961,(R Z6202 u82 82),Z671⟩,⟨Z1248,Z3488,(R Z7539 u88 88),Z1248⟩,⟨(R Z2024 u111 111),Z3881,(R Z2024 u111 111),(R Z2024 u111 111)⟩⟩,⟨⟨(R u65 Z221 65),(R u113 Z2572 113),(R (R (R Z5389 u22 22) u86 86) u102 102),(R u65 Z221 65)⟩,⟨(R u79 Z742 79),(R u127 Z3151 127),(R Z6286 u83 83),(R u79 Z742 79)⟩,⟨Z1452,Z3589,Z1452,Z1452⟩,⟨(R u36 Z2048 36),(R (R (R (R Z4795 u22 22) u72 72) u86 86) u112 112),(R u36 Z2048 36),(R u36 Z2048 36)⟩⟩,⟨⟨Z300,Z2781,(R (R Z5813 u102 102) u112 112),Z300⟩,⟨(R u15 Z768 15),Z3229,Z6434,(R u15 Z768 15)⟩,⟨(R (R Z1550 u86 86) u96 96),Z3735,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩⟩,⟨⟨Z459,Z2878,(R Z6106 u83 83),Z459⟩,⟨(R Z1046 u22 22),(R u63 Z3270 63),(R Z6955 u88 88),(R Z1046 u22 22)⟩,⟨Z1871,Z3829,Z1871,Z1871⟩,⟨Z2358,(R Z5183 u112 112),Z2358,Z2358⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u106 Z2381 106),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u65 Z19 65)⟩,⟨(R u106 (R u90 Z504 90) 106),(R (R Z2908 u88 88) u116 116),Z6134,(R u106 (R u90 Z504 90) 106)⟩,⟨(R Z1074 u86 86),Z3317,(R Z7091 u88 88),(R Z1074 u86 86)⟩,⟨(R u34 Z1929 34),Z3848,(R u34 Z1929 34),(R u34 Z1929 34)⟩⟩,⟨⟨(R u68 (R u65 Z62 65) 68),(R u113 Z2530 113),(R (R Z5362 u22 22) u86 86),(R u68 (R u65 Z62 65) 68)⟩,⟨Z694,(R u90 Z3009 90),(R Z6226 u82 82),Z694⟩,⟨(R u92 (R u90 Z1315 90) 92),Z3498,Z7698,(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u36 Z2035 36),(R (R (R Z4740 u72 72) u76 76) u96 96),(R u36 Z2035 36),(R u36 Z2035 36)⟩⟩,⟨⟨(R u65 Z238 65),(R u36 Z2664 36),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u65 Z238 65)⟩,⟨(R u79 Z751 79),Z3194,Z6346,(R u79 Z751 79)⟩,⟨Z1497,Z3618,Z1497,Z1497⟩,⟨(R (R (R Z2107 u33 33) u42 42) u43 43),(R (R Z4868 u72 72) u102 102),(R (R (R Z2107 u33 33) u42 42) u43 43),(R (R (R Z2107 u33 33) u42 42) u43 43)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z2805 u86 86) u102 102),Z6042,(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u127 Z3252 127),Z6658,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z3761,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2326,(R (R Z5073 u22 22) u86 86),Z2326,Z2326⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u63 (R u15 Z2417 15) 63),(R (R Z5324 u22 22) u86 86),(R u65 Z23 65)⟩,⟨(R (R (R Z590 u4 4) u28 28) u44 44),(R u49 Z2920 49),Z6162,(R (R (R Z590 u4 4) u28 28) u44 44)⟩,⟨(R (R Z1177 u83 83) u88 88),Z3397,(R Z7268 u82 82),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u34 Z1937 34),Z3863,(R u34 Z1937 34),(R u34 Z1937 34)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),(R u49 Z2545 49),(R (R (R Z5370 u22 22) u86 86) u96 96),(R u68 (R u65 Z116 65) 68)⟩,⟨Z718,(R u63 Z3036 63),(R Z6242 u83 83),Z718⟩,⟨(R u92 (R u90 Z1326 90) 92),Z3553,(R Z7727 u116 116),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2039,(R (R (R Z4784 u22 22) u72 72) u86 86),Z2039,Z2039⟩⟩,⟨⟨(R Z272 u22 22),(R u49 Z2719 49),(R Z5463 u96 96),(R Z272 u22 22)⟩,⟨(R u15 Z761 15),Z3201,(R Z6374 u88 88),(R u15 Z761 15)⟩,⟨Z1504,Z3639,Z1504,Z1504⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z4898 u72 72) u112 112),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩⟩,⟨⟨(R Z378 u4 4),(R u127 Z2834 127),Z6070,(R Z378 u4 4)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R u127 Z3257 127),(R Z6887 u88 88),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3765,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2347 u111 111),(R (R (R Z5079 u22 22) u86 86) u102 102),(R Z2347 u111 111),(R Z2347 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2479 u44 44),(R (R (R (R Z5341 u22 22) u86 86) u91 91) u96 96),(R u65 Z27 65)⟩,⟨(R u79 Z647 79),(R u113 Z2953 113),(R Z6182 u82 82),(R u79 Z647 79)⟩,⟨Z1192,Z3434,(R Z7532 u88 88),Z1192⟩,⟨Z2001,Z3874,Z2001,Z2001⟩⟩,⟨⟨(R u1 Z200 1),(R u49 (R u34 Z2549 34) 49),(R (R (R Z5385 u22 22) u86 86) u102 102),(R u1 Z200 1)⟩,⟨Z723,(R (R Z3096 u28 28) u44 44),(R Z6270 u83 83),Z723⟩,⟨Z1356,Z3575,(R Z7812 u116 116),Z1356⟩,⟨Z2044,(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102),Z2044,Z2044⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z2753,(R (R Z5807 u102 102) u112 112),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u15 Z765 15),Z3225,Z6406,(R u15 Z765 15)⟩,⟨(R u90 Z1532 90),Z3703,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩⟩,⟨⟨(R u1 Z426 1),(R u127 Z2849 127),Z6094,(R u1 Z426 1)⟩,⟨Z935,(R u63 Z3267 63),(R Z6948 u88 88),Z935⟩,⟨(R u36 (R u34 Z1819 34) 36),Z3810,(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨Z2352,(R (R Z5161 u102 102) u112 112),Z2352,Z2352⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R u49 (R Z2524 u33 33) 49),(R (R (R Z5351 u22 22) u86 86) u91 91),(R u34 (R u1 Z42 1) 34)⟩,⟨Z688,Z2965,(R Z6206 u82 82),Z688⟩,⟨(R Z1259 u26 26),Z3491,(R Z7542 u88 88),(R Z1259 u26 26)⟩,⟨(R Z2028 u111 111),(R (R (R Z3986 u22 22) u72 72) u86 86),(R Z2028 u111 111),(R Z2028 u111 111)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z5393 u22 22) u86 86) u112 112),(R u65 Z225 65)⟩,⟨(R u79 Z744 79),(R u127 Z3152 127),(R Z6290 u83 83),(R u79 Z744 79)⟩,⟨Z1470,Z3602,Z1470,Z1470⟩,⟨(R u36 Z2049 36),(R (R (R Z4796 u22 22) u72 72) u86 86),(R u36 Z2049 36),(R u36 Z2049 36)⟩⟩,⟨⟨(R u15 Z308 15),Z2790,(R Z5865 u112 112),(R u15 Z308 15)⟩,⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R u63 Z3247 63),(R Z6438 u116 116),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3756,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z2880,Z6110,(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1048 u22 22),(R u63 Z3271 63),(R Z7013 u116 116),(R Z1048 u22 22)⟩,⟨Z1873,Z3830,Z1873,Z1873⟩,⟨Z2362,Z5186,Z2362,Z2362⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u106 Z2393 106),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u65 Z20 65)⟩,⟨(R u15 Z518 15),(R (R Z2910 u88 88) u116 116),Z6138,(R u15 Z518 15)⟩,⟨Z1075,Z3324,(R Z7155 u116 116),Z1075⟩,⟨(R u34 Z1930 34),Z3854,(R u34 Z1930 34),(R u34 Z1930 34)⟩⟩,⟨⟨(R u68 (R u65 Z63 65) 68),(R u113 Z2534 113),(R (R (R (R Z5364 u22 22) u86 86) u96 96) u102 102),(R u68 (R u65 Z63 65) 68)⟩,⟨Z695,(R u106 (R u90 Z3010 90) 106),(R Z6230 u82 82),Z695⟩,⟨(R u92 (R u90 Z1317 90) 92),Z3500,Z7701,(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u36 Z2036 36),(R (R (R Z4747 u72 72) u76 76) u112 112),(R u36 Z2036 36),(R u36 Z2036 36)⟩⟩,⟨⟨(R u65 Z239 65),Z2700,(R (R (R Z5415 u22 22) u86 86) u124 124),(R u65 Z239 65)⟩,⟨(R (R u79 Z757 79) u111 111),Z3195,(R Z6358 u88 88),(R (R u79 Z757 79) u111 111)⟩,⟨Z1499,Z3619,Z1499,Z1499⟩,⟨(R (R Z2108 u33 33) u42 42),(R (R (R Z4872 u72 72) u102 102) u112 112),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z2806,(R Z6046 u88 88),(R u79 Z344 79)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u127 Z3253 127),(R Z6690 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1629 u28 28),Z3762,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2330,(R (R (R Z5075 u22 22) u86 86) u91 91),Z2330,Z2330⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u63 (R u15 Z2421 15) 63),(R (R (R Z5325 u22 22) u86 86) u124 124),(R u65 Z24 65)⟩,⟨(R (R (R Z591 u4 4) u28 28) u44 44),(R u49 Z2921 49),(R (R Z6170 u82 82) u83 83),(R (R (R Z591 u4 4) u28 28) u44 44)⟩,⟨(R (R Z1180 u83 83) u88 88),Z3417,(R Z7274 u82 82),(R (R Z1180 u83 83) u88 88)⟩,⟨(R u34 Z1941 34),Z3864,(R u34 Z1941 34),(R u34 Z1941 34)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),(R u49 Z2546 49),(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124),(R u68 (R u65 Z118 65) 68)⟩,⟨Z719,(R u127 (R u107 Z3056 107) 127),(R Z6250 u83 83),Z719⟩,⟨(R u92 (R u90 Z1327 90) 92),Z3555,Z7772,(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u36 Z2041 36),(R (R (R (R Z4786 u22 22) u72 72) u86 86) u91 91),(R u36 Z2041 36),(R u36 Z2041 36)⟩⟩,⟨⟨(R Z273 u22 22),(R u113 Z2732 113),(R (R Z5607 u91 91) u96 96),(R Z273 u22 22)⟩,⟨(R u15 Z762 15),Z3220,(R (R Z6390 u88 88) u116 116),(R u15 Z762 15)⟩,⟨Z1510,Z3641,Z1510,Z1510⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩⟩,⟨⟨Z406,(R u127 Z2837 127),Z6078,Z406⟩,⟨(R (R Z887 u20 20) u22 22),(R u127 Z3261 127),(R Z6909 u82 82),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u42 42),Z3771,(R (R u34 (R Z1737 u33 33) 34) u42 42),(R (R u34 (R Z1737 u33 33) 34) u42 42)⟩,⟨Z2348,(R (R (R Z5084 u22 22) u86 86) u112 112),Z2348,Z2348⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u49 Z2509 49),(R (R (R (R Z5348 u22 22) u86 86) u91 91) u112 112),(R u65 Z28 65)⟩,⟨(R u79 Z648 79),(R u113 Z2956 113),(R Z6190 u82 82),(R u79 Z648 79)⟩,⟨Z1202,Z3437,(R Z7535 u88 88),Z1202⟩,⟨Z2004,Z3875,Z2004,Z2004⟩⟩,⟨⟨(R u1 Z201 1),(R u49 Z2550 49),(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112),(R u1 Z201 1)⟩,⟨(R u15 Z727 15),(R u63 Z3127 63),(R Z6278 u83 83),(R u15 Z727 15)⟩,⟨(R Z1364 u28 28),Z3578,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2045,(R (R (R Z4791 u22 22) u72 72) u86 86),Z2045,Z2045⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z2776 u22 22),(R Z5810 u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u15 Z766 15),Z3226,Z6414,(R u15 Z766 15)⟩,⟨(R u90 Z1533 90),Z3704,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩⟩,⟨⟨(R u65 Z440 65),(R u127 Z2852 127),Z6098,(R u65 Z440 65)⟩,⟨(R Z939 u20 20),(R u63 Z3268 63),(R Z6951 u88 88),(R Z939 u20 20)⟩,⟨(R u36 (R u34 Z1821 34) 36),Z3813,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨Z2356,(R Z5162 u102 102),Z2356,Z2356⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 Z2525 113),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u1 Z43 1)⟩,⟨Z689,(R (R Z2989 u26 26) u42 42),(R Z6210 u82 82),Z689⟩,⟨(R Z1260 u26 26),Z3493,(R Z7548 u88 88),(R Z1260 u26 26)⟩,⟨Z2030,(R (R (R Z3988 u22 22) u72 72) u86 86),Z2030,Z2030⟩⟩,⟨⟨(R u65 Z226 65),(R u49 Z2598 49),(R (R Z5394 u22 22) u86 86),(R u65 Z226 65)⟩,⟨(R u79 Z745 79),(R u127 Z3154 127),(R Z6294 u88 88),(R u79 Z745 79)⟩,⟨Z1471,Z3613,Z1471,Z1471⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z4797 u22 22) u72 72) u86 86) u124 124),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z2802 u86 86) u102 102),Z6030,(R u15 Z320 15)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u127 Z3248 127),Z6510,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3758,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z2888,(R Z6114 u88 88),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1070 u86 86),(R u63 Z3272 63),Z7018,(R Z1070 u86 86)⟩,⟨(R Z1920 u102 102),Z3842,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2363,(R Z5189 u112 112),Z2363,Z2363⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10226 ok10226)
