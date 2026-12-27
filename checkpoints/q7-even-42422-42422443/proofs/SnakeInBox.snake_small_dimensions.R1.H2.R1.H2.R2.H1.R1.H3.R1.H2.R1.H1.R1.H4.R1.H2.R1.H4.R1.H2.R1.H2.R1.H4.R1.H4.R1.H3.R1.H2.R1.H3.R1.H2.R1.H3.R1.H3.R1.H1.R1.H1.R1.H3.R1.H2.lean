import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s21345 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1135026963804553306) (lf 90119) (lf 90119)) (node (lf 31338833174537) (lf 1135009369000935482) (lf 31338833174537) (lf 31338833174537)) (node (lf 12765696389844703002650) (lf 8707610877302113878028) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 974959)) (node (node (lf 13624254603) (lf 963856087935942684) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 118757188689940) (lf 64325255864341) (lf 64325255864341)) (node (lf 1876133) (lf 7453313349478921994260) (lf 1876133) (lf 1876133)) (lf 3490079)) (node (node (lf 10182981059645083369476) (lf 112155286732840) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516151) (lf 120959835824202) (lf 516151) (lf 516151)) (node (lf 7584210991) (lf 891802893152731172) (lf 7584210991) (lf 7584210991)) (lf 3473751)) (node (node (lf 14832378013) (lf 131948912214060) (lf 14832378013) (lf 14832378013)) (node (lf 15906611405) (lf 972868788104249352) (lf 15906611405) (lf 15906611405)) (node (lf 16712130775) (lf 120960776028210) (lf 16712130775) (lf 16712130775)) (lf 89620667072540))) (node (node (node (lf 1089541) (lf 112155286634512) (lf 1089541) (lf 1089541)) (node (lf 1053937981793255562) (lf 1117024657037197396) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 139103053766813) (lf 9002839847275296391180) (lf 139103053766813) (lf 139103053766813)) (lf 8658067577)) (node (node (lf 81000834017453136196747268) (lf 1080949679992438812) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135801968418983) (lf 909817291058266148) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047274537) (lf 9002920916466635718676) (lf 7047274537) (lf 7047274537)) (lf 3457325)) (node (node (lf 14563860629) (lf 1080969471201902632) (lf 14563860629) (lf 14563860629)) (node (lf 680003) (lf 14967079016) (lf 680003) (lf 680003)) (node (lf 1657395039200723048) (lf 1062939679261524004) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3309923)) (node (node (lf 1564833) (lf 864786791604420654) (lf 1564833) (lf 1564833)) (node (lf 1687756) (lf 972878683709046792) (lf 1687756) (lf 1687756)) (node (lf 136905775554745) (lf 9002956965054864048184) (lf 136905775554745) (lf 136905775554745)) (lf 136350381572136))) (node (node (node (lf 1351813) (lf 95661001654288) (lf 1351813) (lf 1351813)) (node (lf 11745419407) (lf 1098953083654234120) (lf 11745419407) (lf 11745419407)) (node (lf 1585337444088922144) (lf 120955675148300) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3162371)) (node (node (lf 13892706439) (lf 837755298235498524) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023593) (lf 118760074952742) (lf 66524816023593) (lf 66524816023593)) (node (lf 16040943787) (lf 7748380198661611896868) (lf 16040943787) (lf 16040943787)) (lf 3391803)) (node (node (lf 972878685320429716) (lf 1117024657037197352) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 1035945575865442438) (lf 972854494452875272) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16443662515) (lf 945847188192903206) (lf 16443662515) (lf 16443662515)) (lf 3277173)) (node (node (lf 1319069) (lf 918839882200645684) (lf 1319069) (lf 1319069)) (node (lf 102158438020456222074355730) (lf 1062968268442927112) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 1098997069622706246) (lf 8255135803) (lf 8255135803)) (lf 819750800632234030))) (node (node (node (lf 13355901063) (lf 112155823800336) (lf 13355901063) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 105012756545548) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1990891) (lf 9002749779680795328532) (lf 1990891) (lf 1990891)) (lf 3375377)) (node (node (lf 5570453523) (lf 105557411594280) (lf 5570453523) (lf 5570453523)) (node (lf 16845856923) (lf 122610311954488) (lf 16845856923) (lf 16845856923)) (node (lf 110016824881924623630630956) (lf 972875387053162532) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3293515)) (node (node (lf 8043618171440365453450) (lf 100061195714604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 981897982156300426) (lf 9002677715489687502856) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 112434676557187077582389300) (lf 9003074050948594499626) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3539327)) (node (node (lf 11074289796) (lf 1135026961187029044) (lf 11074289796) (lf 11074289796)) (node (lf 12618104422856248573974) (lf 666609717644263436) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1711438235534524524) (lf 120960776290386) (lf 1711438235534524524) (lf 1711438235534524524)) (lf 927843788759089210)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85764859985936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 9298077853035035983936) (lf 57728185999397) (lf 57728185999397)) (node (lf 138003542139083) (lf 972870987395973132) (lf 138003542139083) (lf 138003542139083)) (lf 2105591)) (node (node (lf 13624500363) (lf 1116978477548240924) (lf 13624500363) (lf 13624500363)) (node (lf 31339772796967) (lf 105013293416468) (lf 31339772796967) (lf 31339772796967)) (node (lf 7047274567) (lf 8707691946493453205524) (lf 7047274567) (lf 7047274567)) (lf 3227941)) (node (node (lf 85771907383428) (lf 119852807651368) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564855) (lf 1098989372571549770) (lf 1564855) (lf 1564855)) (node (lf 16175194319) (lf 909817291662245924) (lf 16175194319) (lf 16175194319)) (lf 3391835)) (node (node (lf 8117288054694580748428) (lf 1117012562409111596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906480269) (lf 6789167505832317108232) (lf 15906480269) (lf 15906480269)) (node (lf 16577781943) (lf 1098999267303784498) (lf 16577781943) (lf 16577781943)) (lf 89620667432988))) (node (node (node (lf 1409392645) (lf 6442778640) (lf 1409392645) (lf 1409392645)) (node (lf 59926403964965) (lf 1004384089891045384) (lf 59926403964965) (lf 59926403964965)) (node (lf 138553297944732) (lf 891789699013197836) (lf 138553297944732) (lf 138553297944732)) (lf 8658034801)) (node (node (lf 85771370446980) (lf 783712102706954268) (lf 85771370446980) (lf 85771370446980)) (node (lf 9076653869361651826838) (lf 122610311790628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8121032745) (lf 1062968269248233492) (lf 8121032745) (lf 8121032745)) (lf 3506479)) (node (node (lf 10805747849) (lf 1117004865827602472) (lf 10805747849) (lf 10805747849)) (node (lf 15302492292) (lf 134155385667700) (lf 15302492292) (lf 15302492292)) (node (lf 17248952557) (lf 765703203097755686) (lf 17248952557) (lf 17248952557)) (lf 3178861)) (node (node (lf 1564827) (lf 95663954755630) (lf 1564827) (lf 1564827)) (node (lf 1966284) (lf 9002839845076273135624) (lf 1966284) (lf 1966284)) (node (lf 136905641107641) (lf 1098997068683182136) (lf 136905641107641) (lf 136905641107641)) (lf 100066497314860))) (node (node (node (lf 2617319431) (lf 112155286732816) (lf 2617319431) (lf 2617319431)) (node (lf 131403384938639) (lf 666609717040283660) (lf 131403384938639) (lf 131403384938639)) (node (lf 876645) (lf 1098955282677825548) (lf 876645) (lf 876645)) (lf 3252619)) (node (node (lf 18143082815497) (lf 9298077833243826683932) (lf 18143082815497) (lf 18143082815497)) (node (lf 16711622839) (lf 1062954526560845862) (lf 16711622839) (lf 16711622839)) (node (lf 1941613) (lf 8707610890496253411364) (lf 1941613) (lf 1941613)) (lf 3473729)) (node (node (lf 1269787) (lf 95663149137964) (lf 1269787) (lf 1269787)) (node (lf 180326886850568) (lf 9002641686692668473352) (lf 180326886850568) (lf 180326886850568)) (node (lf 16846315699) (lf 1098969576328986662) (lf 16846315699) (lf 16846315699)) (lf 3424633)) (node (node (lf 319523) (lf 112156629106740) (lf 319523) (lf 319523)) (node (lf 133055269986450) (lf 1062924286098735112) (lf 133055269986450) (lf 133055269986450)) (node (lf 16980598971) (lf 1098987168515031110) (lf 16980598971) (lf 16980598971)) (lf 95668451147822))) (node (node (node (lf 1140924421) (lf 131948912214032) (lf 1140924421) (lf 1140924421)) (node (lf 1089973376620322978) (lf 860278798225293332) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1876069) (lf 765693307493105684) (lf 1876069) (lf 1876069)) (lf 3522833)) (node (node (lf 14161191059) (lf 117653515894824) (lf 14161191059) (lf 14161191059)) (node (lf 9224227823600260169882) (lf 1004418178912763974) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 110016824881924623227781164) (lf 9002812838871671652388) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3440975)) (node (node (lf 10477894764999764770828) (lf 918839882200645676) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1679437) (lf 6789140484234552836104) (lf 1679437) (lf 1679437)) (node (lf 139104933028069) (lf 8707691962986127622194) (lf 139104933028069) (lf 139104933028069)) (lf 10939072528)) (node (node (lf 30239724216359) (lf 1117024657037197364) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311441649815) (lf 6272631652368769122316) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599005) (lf 1062964968028962898) (lf 16980599005) (lf 16980599005)) (lf 927847087293972544)))) (node (node (node (node (lf 1335429) (lf 85767544340496) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1117004865827668044) (lf 1400875) (lf 1400875)) (node (lf 138003407855771) (lf 6789203536828359393292) (lf 138003407855771) (lf 138003407855771)) (lf 2056439)) (node (node (lf 42332338626571) (lf 837755296490553372) (lf 42332338626571) (lf 42332338626571)) (node (lf 93696104730989123407757334) (lf 1062930883168428052) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16040911047) (lf 990900779605344276) (lf 16040911047) (lf 16040911047)) (lf 3162407)) (node (node (lf 1237127) (lf 138546787024936) (lf 1237127) (lf 1237127)) (node (lf 1441222253865320504) (lf 120960372695122) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16040911055) (lf 9002956954059747770404) (lf 16040911055) (lf 16040911055)) (lf 3408225)) (node (node (lf 778273) (lf 1135039055815114796) (lf 778273) (lf 778273)) (node (lf 13893198023) (lf 7453286321284087955464) (lf 13893198023) (lf 13893198023)) (node (lf 66528440393833) (lf 7748524324844804292664) (lf 66528440393833) (lf 66528440393833)) (lf 3489988643))) (node (node (node (lf 10000343173) (lf 100059182366736) (lf 10000343173) (lf 10000343173)) (node (lf 1351139264859242508) (lf 1004411577682149384) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 778331) (lf 9002920912068589207564) (lf 778331) (lf 778331)) (lf 8657969217)) (node (node (lf 112160656171140) (lf 981870486713958428) (lf 112160656171140) (lf 112160656171140)) (node (lf 31339772813353) (lf 1004396186532397094) (lf 31339772813353) (lf 31339772813353)) (node (lf 8255283307) (lf 1098999265290518548) (lf 8255283307) (lf 8255283307)) (lf 3326259)) (node (node (lf 14563844233) (lf 136347495596072) (lf 14563844233) (lf 14563844233)) (node (lf 5839118407) (lf 5460866824533992112136) (lf 5839118407) (lf 5839118407)) (node (lf 7852679251) (lf 990893084231794726) (lf 7852679251) (lf 7852679251)) (lf 3375473)) (node (node (lf 1826967) (lf 837769590141796404) (lf 1826967) (lf 1826967)) (node (lf 47834460741651) (lf 909801898499457032) (lf 47834460741651) (lf 47834460741651)) (node (lf 9445854497302812229816) (lf 1062950674377801784) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 5637505059))) (node (node (node (lf 4765048839) (lf 6442876944) (lf 4765048839) (lf 4765048839)) (node (lf 1966254) (lf 1004393985764278284) (lf 1966254) (lf 1966254)) (node (lf 106994141370981130044981282) (lf 6567779561946705330196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3318163)) (node (node (lf 1224996691971784716) (lf 1080949679992766492) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11585104751532957909034) (lf 1099000915765919782) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 68726792478765) (lf 7305676355290286866468) (lf 68726792478765) (lf 68726792478765)) (lf 3162439)) (node (node (lf 6107389979) (lf 112155286732844) (lf 6107389979) (lf 6107389979)) (node (lf 50033081278475) (lf 6567707497755597504520) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727329415221) (lf 990893084500230186) (lf 68727329415221) (lf 68727329415221)) (lf 3187075)) (node (node (lf 1368227) (lf 113256140750900) (lf 1368227) (lf 1368227)) (node (lf 186924762046546) (lf 6124985642184786214924) (lf 186924762046546) (lf 186924762046546)) (node (lf 16846119099) (lf 9002956974950468698186) (lf 16846119099) (lf 16846119099)) (lf 105564055535668))) (node (node (node (lf 1006739467) (lf 85764860084252) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 891794096455729172) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852630117) (lf 7305712375291212873748) (lf 7852630117) (lf 7852630117)) (lf 3326229)) (node (node (lf 14161240211) (lf 136347495268392) (lf 14161240211) (lf 14161240211)) (node (lf 16980123805) (lf 1062958370959122502) (lf 16980123805) (lf 16980123805)) (node (lf 1080994218402152652) (lf 990893084097576996) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3277139)) (node (node (lf 1279038238836817932) (lf 1116998268757737516) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14832738507) (lf 972867688592605192) (lf 14832738507) (lf 14832738507)) (node (lf 138554908754148) (lf 972886383109128242) (lf 138554908754148) (lf 138554908754148)) (lf 102265520603152)) (node (node (lf 819750800901554310) (lf 864791189650931766) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 135804116066455) (lf 972867688861040652) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549869) (lf 134155184308340) (lf 16980549869) (lf 16980549869)) (lf 1116998271643877440)))) (node (node (node (node (lf 1204363) (lf 95660598951952) (lf 1204363) (lf 1204363)) (node (lf 102816082649227) (lf 1135020364117213262) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956933029609626) (lf 972878683977482252) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023647)) (node (node (lf 42334217707533) (lf 85767544471580) (lf 42334217707533) (lf 42334217707533)) (node (lf 135802102669491) (lf 860278799299035172) (lf 135802102669491) (lf 135802102669491)) (node (lf 15503777959) (lf 972888580119150612) (lf 15503777959) (lf 15503777959)) (lf 3424553)) (node (node (lf 12282159239) (lf 1080966172666970152) (lf 12282159239) (lf 12282159239)) (node (lf 1581217) (lf 14765719647) (lf 1581217) (lf 1581217)) (node (lf 62129856946281) (lf 1098997067341004836) (lf 62129856946281) (lf 62129856946281)) (lf 3514795)) (node (node (lf 86441664369572614215221262) (lf 1116988373152989230) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893165199) (lf 9002812823478508863496) (lf 13893165199) (lf 13893165199)) (node (lf 113643749955258445950943288) (lf 990902981044551736) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 105564055535656))) (node (node (node (lf 11074117765) (lf 6442811408) (lf 11074117765) (lf 11074117765)) (node (lf 11142328850567594819598) (lf 122610043125768) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1827031) (lf 120960775716876) (lf 1827031) (lf 1827031)) (lf 17249050817)) (node (node (lf 5301985295) (lf 1134992876326256668) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136297) (lf 1004403883113906214) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040960235) (lf 6272640672762163413028) (lf 16040960235) (lf 16040960235)) (lf 3506487)) (node (node (lf 14564139169) (lf 1117012562409111592) (lf 14564139169) (lf 14564139169)) (node (lf 126458200178887) (lf 6789032397843495747592) (lf 126458200178887) (lf 126458200178887)) (node (lf 7718199347) (lf 7748524314949199642662) (lf 7718199347) (lf 7718199347)) (lf 3482023)) (node (node (lf 6509830173) (lf 102261024309300) (lf 6509830173) (lf 6509830173)) (node (lf 102158438020456222141603906) (lf 945830695518486536) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2056315) (lf 945864780378947654) (lf 2056315) (lf 2056315)) (lf 10939531308))) (node (node (node (lf 13355786375) (lf 100061195714576) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 945832893937762316) (lf 1466419) (lf 1466419)) (node (lf 1876131) (lf 972867689397911572) (lf 1876131) (lf 1876131)) (lf 3178765)) (node (node (lf 3422724115) (lf 95660598984744) (lf 3422724115) (lf 3422724115)) (node (lf 12550824091) (lf 122610311905330) (lf 12550824091) (lf 12550824091)) (node (lf 62129722466349) (lf 9002776810074652622884) (lf 62129722466349) (lf 62129722466349)) (lf 3490121)) (node (node (lf 14698127515) (lf 131948911951916) (lf 14698127515) (lf 14698127515)) (node (lf 99740291233317385788735498) (lf 972858892499451912) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727329300565) (lf 1062968270724628522) (lf 68727329300565) (lf 68727329300565)) (lf 3416479)) (node (node (lf 29140078370853) (lf 6443139124) (lf 29140078370853) (lf 29140078370853)) (node (lf 1761367) (lf 7305577262904345001996) (lf 1761367) (lf 1761367)) (node (lf 70926889558125) (lf 1098999268914397258) (lf 70926889558125) (lf 70926889558125)) (lf 927841589735833654))) (node (node (node (lf 5033517067) (lf 864776894657396764) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412517) (lf 909808494965243924) (lf 64324987412517) (lf 64324987412517)) (node (lf 1941733) (lf 801722104512135188) (lf 1941733) (lf 1941733)) (lf 3490077)) (node (node (lf 29139004465171) (lf 1116988373152940072) (lf 29139004465171) (lf 29139004465171)) (node (lf 16912957596) (lf 1098987168514957382) (lf 16912957596) (lf 16912957596)) (node (lf 1957999) (lf 7453376408669798318116) (lf 1957999) (lf 1957999)) (lf 3424597)) (node (node (lf 10537361549) (lf 113255335444524) (lf 10537361549) (lf 10537361549)) (node (lf 13758980237) (lf 9002749773083725561864) (lf 13758980237) (lf 13758980237)) (node (lf 8121147447) (lf 972888582132416562) (lf 8121147447) (lf 8121147447)) (lf 10939531280)) (node (node (lf 8486322024707295297670) (lf 1080963973643927606) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16711885015) (lf 9002749775282748817420) (lf 16711885015) (lf 16711885015)) (node (lf 1056891) (lf 1099008066215379052) (lf 1056891) (lf 1056891)) (lf 113260637192270))))) (node (node (node (node (node (lf 155655) (lf 131952334995552) (lf 155655) (lf 155655)) (node (lf 57728185999399) (lf 918839882737614912) (lf 57728185999399) (lf 57728185999399)) (node (lf 12765696389844702937114) (lf 9002758782482003574796) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 909407)) (node (node (lf 11476787339) (lf 981870486713860124) (lf 11476787339) (lf 11476787339)) (node (lf 64324987297813) (lf 120956211945492) (lf 64324987297813) (lf 64324987297813)) (node (lf 1892455) (lf 7748461254658811691028) (lf 1892455) (lf 1892455)) (lf 3522847)) (node (node (lf 83418980840616371454885892) (lf 113254932578344) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516143) (lf 122610312101962) (lf 516143) (lf 516143)) (node (lf 7449731119) (lf 8707755005684329529380) (lf 7449731119) (lf 7449731119)) (lf 3490135)) (node (node (lf 10537312397) (lf 136347495596076) (lf 10537312397) (lf 10537312397)) (node (lf 15906480269) (lf 747672311913824264) (lf 15906480269) (lf 15906480269)) (node (lf 16712130743) (lf 118759202029618) (lf 16712130743) (lf 16712130743)) (lf 819744752848519196))) (node (node (node (lf 872488965) (lf 113254932480016) (lf 872488965) (lf 872488965)) (node (lf 1053944578863022218) (lf 1135039055815114836) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 139103053652125) (lf 7748524300655548481548) (lf 139103053652125) (lf 139103053652125)) (lf 8658067569)) (node (node (lf 81000834017453136398098436) (lf 1116978477548273692) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7010591510958326464662) (lf 945846088077295652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8121098345) (lf 945837292588253204) (lf 8121098345) (lf 8121098345)) (lf 3506477)) (node (node (lf 12416376969) (lf 1116998268757737512) (lf 12416376969) (lf 12416376969)) (node (lf 15369609349) (lf 129757136912479) (lf 15369609349) (lf 15369609349)) (node (lf 1657395039200706664) (lf 1098968476817358884) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3342691)) (node (node (lf 1826977) (lf 918829987132964910) (lf 1826977) (lf 1826977)) (node (lf 16107815116) (lf 990893082218528776) (lf 16107815116) (lf 16107815116)) (node (lf 136905775325369) (lf 120960776077368) (lf 136905775325369) (lf 136905775325369)) (lf 138549404860456))) (node (node (node (lf 1105927) (lf 95663149137936) (lf 1105927) (lf 1105927)) (node (lf 16040452263) (lf 1098983321566609416) (lf 16040452263) (lf 16040452263)) (node (lf 1585337444088922144) (lf 1062970467734618124) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3187075)) (node (node (lf 13892968591) (lf 7527136358968959959068) (lf 13892968591) (lf 13892968591)) (node (lf 11511308769138242388008) (lf 122610043371558) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 16846250155) (lf 972868789983297572) (lf 16846250155) (lf 16846250155)) (lf 3506491)) (node (node (lf 972878684649324680) (lf 1135039055815114792) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 7047012361) (lf 990868892962357256) (lf 7047012361) (lf 7047012361)) (node (lf 16577880275) (lf 118758396723238) (lf 16577880275) (lf 16577880275)) (lf 3309941)) (node (node (lf 12953329821) (lf 105558753935412) (lf 12953329821) (lf 12953329821)) (node (lf 133605361344659) (lf 1098997065461956616) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980599027) (lf 120959567462470) (lf 16980599027) (lf 16980599027)) (lf 837765199141748782))) (node (node (node (lf 13356032135) (lf 112156629106704) (lf 13356032135) (lf 13356032135)) (node (lf 92487031319405306755432466) (lf 76972794044428) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1925283) (lf 747678908983590932) (lf 1925283) (lf 1925283)) (lf 3408145)) (node (node (lf 10134659219) (lf 112155286667304) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 909835982755938374) (lf 102816351084699) (lf 102816351084699)) (node (lf 110016382146554406048989228) (lf 990889785562644516) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3342667)) (node (node (lf 1286173) (lf 1116992771199516716) (lf 1286173) (lf 1286173)) (node (lf 1053955576194228362) (lf 6125057697579801018376) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 112434528969722038816768052) (lf 972878686527619122) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 10939293712)) (node (node (lf 125355399856260) (lf 131948912312372) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311441748167) (lf 8707529812508821061644) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067245805) (lf 118761349513298) (lf 139105067245805) (lf 139105067245805)) (lf 102265520816186)))) (node (node (node (node (lf 1106053) (lf 85765396856848) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 1080969471202066496) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510733373595) (lf 990885385905455116) (lf 121510733373595) (lf 121510733373595)) (lf 2105583)) (node (node (lf 7453250302387237781643) (lf 783712100156801052) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339772796951) (lf 81370840555540) (lf 31339772796951) (lf 31339772796951)) (node (lf 7047274535) (lf 9002839851673342902292) (lf 7047274535) (lf 7047274535)) (lf 3260709)) (node (node (lf 1237015) (lf 6442876968) (lf 1237015) (lf 1237015)) (node (lf 1564847) (lf 1098989367538212938) (lf 1564847) (lf 1564847)) (node (lf 16175194287) (lf 9002920925262728740900) (lf 16175194287) (lf 16175194287)) (lf 3490139)) (node (node (lf 270363) (lf 131948912312364) (lf 270363) (lf 270363)) (node (lf 1695823) (lf 8707628889501600137224) (lf 1695823) (lf 1695823)) (node (lf 16577650871) (lf 1062947375842918450) (lf 16577650871) (lf 16577650871)) (lf 1134996726765027356))) (node (node (node (lf 2483134469) (lf 131948911853584) (lf 2483134469) (lf 2483134469)) (node (lf 59926403964941) (lf 738665112055087112) (lf 59926403964941) (lf 59926403964941)) (node (lf 1135028616763637916) (lf 8707754992490189996044) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 8658034785)) (node (node (lf 918820095354028164) (lf 837755296490618908) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653868811560468630) (lf 90166933577764) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 108807751488355205487820840) (lf 1098997066267262996) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162419)) (node (node (lf 12416458901) (lf 1117005965339246632) (lf 12416458901) (lf 12416458901)) (node (lf 1867908) (lf 129749620686943) (lf 1867908) (lf 1867908)) (node (lf 1974509) (lf 6789203551122010554406) (lf 1974509) (lf 1974509)) (lf 3244397)) (node (node (lf 1826971) (lf 1080959575597416494) (lf 1826971) (lf 1826971)) (node (lf 1728595) (lf 8707754990291166740488) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 120958627938360) (lf 141303956054201) (lf 141303956054201)) (lf 102265520603180))) (node (node (node (lf 4764803079) (lf 113254932578320) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 1004384090159480844) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 876647) (lf 9003074034455920082956) (lf 876647) (lf 876647)) (lf 3260675)) (node (node (lf 10035172900632860393480) (lf 927827291588378652) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711688377) (lf 1062972118746890278) (lf 16711688377) (lf 16711688377)) (node (lf 68727060930667) (lf 9002758795676143108132) (lf 68727060930667) (lf 68727060930667)) (lf 3506497)) (node (node (lf 3959660571) (lf 100059182432300) (lf 3959660571) (lf 3959660571)) (node (lf 22012559368) (lf 6051198663690790535176) (lf 22012559368) (lf 22012559368)) (node (lf 16309182643) (lf 9003074048749571244070) (lf 16309182643) (lf 16309182643)) (lf 3449251)) (node (node (lf 352291) (lf 1080976068271767604) (lf 352291) (lf 352291)) (node (lf 133055538421906) (lf 1098953083654569992) (lf 133055538421906) (lf 133055538421906)) (node (lf 16846315739) (lf 9003074066341757288518) (lf 16846315739) (lf 16846315739)) (lf 1135002774548742190))) (node (node (node (lf 2751602697) (lf 138546787287056) (lf 2751602697) (lf 2751602697)) (node (lf 1089971177395601554) (lf 1004393986301149204) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 7315726437) (lf 8707628896098669903892) (lf 7315726437) (lf 7315726437)) (lf 3178773)) (node (node (lf 12013723795) (lf 119852807585832) (lf 12013723795) (lf 12013723795)) (node (lf 12953542813) (lf 122610043633734) (lf 12953542813) (lf 12953542813)) (node (lf 139104127639757) (lf 7305739405685070168100) (lf 139104127639757) (lf 139104127639757)) (lf 3457359)) (node (node (lf 10477894764999764770828) (lf 927847081589604396) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 59928551710733) (lf 7305649318299359805448) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135043461982863588) (lf 9002839868166017318962) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 10939105296)) (node (node (lf 88859811084653856798556166) (lf 1135039055815114804) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 135804250415255) (lf 6567779557548658819084) (lf 135804250415255) (lf 135804250415255)) (node (lf 141304224719069) (lf 1098993765584797778) (lf 141304224719069) (lf 141304224719069)) (lf 981890282822516800)))) (node (node (node (node (lf 1138823) (lf 85768349646864) (lf 1138823) (lf 1138823)) (node (lf 32438747504683) (lf 1135019264605585484) (lf 32438747504683) (lf 32438747504683)) (node (lf 9224371956933029675210) (lf 801717706465624076) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056431)) (node (node (lf 42332338626565) (lf 864776894657429532) (lf 42332338626565) (lf 42332338626565)) (node (lf 93696104730988573316399126) (lf 1062972117538930708) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16040911015) (lf 891794097059708948) (lf 16040911015) (lf 16040911015)) (lf 3211559)) (node (node (lf 1499287) (lf 864791188308672552) (lf 1499287) (lf 1499287)) (node (lf 11806492703664705568800) (lf 122610312167506) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040911023) (lf 120960775913508) (lf 16040911023) (lf 16040911023)) (lf 3440993)) (node (node (lf 221207) (lf 1135043453861691436) (lf 221207) (lf 221207)) (node (lf 16040714443) (lf 7748434226463977652232) (lf 16040714443) (lf 16040714443)) (node (lf 70926621122665) (lf 972886383511781432) (lf 70926621122665) (lf 70926621122665)) (lf 4496719912))) (node (node (node (lf 11074084997) (lf 102258474057744) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 909801897895477256) (lf 1433647) (lf 1433647)) (node (lf 778327) (lf 990907376138338316) (lf 778327) (lf 778327)) (lf 8657838145)) (node (node (lf 1171471) (lf 85768349843484) (lf 1171471) (lf 1171471)) (node (lf 66524279136309) (lf 860285396503117862) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315742795) (lf 1062930883168501780) (lf 7315742795) (lf 7315742795)) (lf 3424565)) (node (node (lf 14564139157) (lf 138546787287080) (lf 14564139157) (lf 14564139157)) (node (lf 6912925767) (lf 6051162634893771505672) (lf 6912925767) (lf 6912925767)) (node (lf 7852679219) (lf 828753597881057318) (lf 7852679219) (lf 7852679219)) (lf 3408241)) (node (node (lf 8191210140627507527822) (lf 864791188308672564) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 63228026200147) (lf 8707773004689676255240) (lf 63228026200147) (lf 63228026200147)) (node (lf 1121531563521802424) (lf 1098979471933636664) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 5637693484))) (node (node (node (lf 9597689991) (lf 131948911951888) (lf 9597689991) (lf 9597689991)) (node (lf 16107700398) (lf 891789698409218060) (lf 16107700398) (lf 16107700398)) (node (lf 1892581) (lf 6789140490831622602772) (lf 1892581) (lf 1892581)) (lf 3326211)) (node (node (lf 1224996691971784712) (lf 1134992876326518812) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11585104751532957909018) (lf 1004411579963850794) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68727060930661) (lf 972870989006585892) (lf 68727060930661) (lf 68727060930661)) (lf 3293511)) (node (node (lf 10537361555) (lf 113254932578348) (lf 10537361555) (lf 10537361555)) (node (lf 99739700883462732043010058) (lf 6789068426640514777096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68727597867093) (lf 8707691958588081111082) (lf 68727597867093) (lf 68727597867093)) (lf 3219847)) (node (node (lf 1400995) (lf 1080977167783411764) (lf 1400995) (lf 1400995)) (node (lf 186922681647124) (lf 6272559594774731063308) (lf 186922681647124) (lf 186922681647124)) (node (lf 9298289549712696230074) (lf 118760812642378) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 113260637044788))) (node (node (node (lf 1812045835) (lf 783712100156768284) (lf 1812045835) (lf 1812045835)) (node (lf 31339638579221) (lf 1004411578487455764) (lf 31339638579221) (lf 31339638579221)) (node (lf 7315693605) (lf 7453286327881157722132) (lf 7315693605) (lf 7315693605)) (lf 3375389)) (node (node (lf 14161436819) (lf 138546786959400) (lf 14161436819) (lf 14161436819)) (node (lf 12886425756) (lf 1062972120894373958) (lf 12886425756) (lf 12886425756)) (node (lf 1135039063399416012) (lf 828752498369429540) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3293523)) (node (node (lf 1279039888305586188) (lf 1135012667535654956) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 15906480331) (lf 990882087102087176) (lf 15906480331) (lf 15906480331)) (node (lf 138555110105316) (lf 990900781618610226) (lf 138555110105316) (lf 138555110105316)) (lf 105564055535632)) (node (node (lf 1035927981531652258) (lf 9150449851752004452406) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 9076798002144061571222) (lf 990882087370522636) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549853) (lf 129756868477032) (lf 16980549853) (lf 16980549853)) (lf 1135012670153392192)))) (node (node (node (node (lf 1335435) (lf 3489988624) (lf 1335435) (lf 1335435)) (node (lf 129205167055019) (lf 1080983764853276756) (lf 129205167055019) (lf 129205167055019)) (node (lf 9224371956382669815962) (lf 990893082486964236) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023615)) (node (node (lf 42334217805837) (lf 963856087935975452) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 1004393987374891044) (lf 101717107859607) (lf 101717107859607)) (node (lf 7584161895) (lf 990902978628632596) (lf 7584161895) (lf 7584161895)) (lf 3162411)) (node (node (lf 14429905047) (lf 1116994970222805032) (lf 14429905047) (lf 14429905047)) (node (lf 2105537) (lf 14967079128) (lf 2105537) (lf 2105537)) (node (lf 70926084186217) (lf 120957285761060) (lf 70926084186217) (lf 70926084186217)) (lf 3539297)) (node (node (lf 1319067) (lf 1135002771930906670) (lf 1319067) (lf 1319067)) (node (lf 8781650092016033906830) (lf 7305739390291907379208) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13872528070710259515448) (lf 9002920936257845018680) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 113260637044776))) (node (node (node (lf 1155205) (lf 131948911886352) (lf 1155205) (lf 1155205)) (node (lf 11745452199) (lf 120955406639112) (lf 11745452199) (lf 11745452199)) (node (lf 1827023) (lf 118756651892748) (lf 1827023) (lf 1827023)) (lf 17249018097)) (node (node (lf 11745222795) (lf 819740899725983772) (lf 11745222795) (lf 11745222795)) (node (lf 35737953542185) (lf 1004411579695415334) (lf 35737953542185) (lf 35737953542185)) (node (lf 16846266603) (lf 6567788577942053109796) (lf 16846266603) (lf 16846266603)) (lf 3522871)) (node (node (lf 14564139145) (lf 131948912312360) (lf 14564139145) (lf 14564139145)) (node (lf 117661570228358) (lf 7305541231908302716936) (lf 117661570228358) (lf 117661570228358)) (node (lf 16577896691) (lf 972886382303821862) (lf 16577896691) (lf 16577896691)) (lf 3506545)) (node (node (lf 4362346513) (lf 1080966172666970164) (lf 4362346513) (lf 4362346513)) (node (lf 102157552558725185994768402) (lf 8707809033486695284744) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615723) (lf 8707809067571555745862) (lf 8389615723) (lf 8389615723)) (lf 136350381572140))) (node (node (node (lf 11208351879) (lf 102260219002896) (lf 11208351879) (lf 11208351879)) (node (lf 32439284441139) (lf 118756651819020) (lf 32439284441139) (lf 32439284441139)) (node (lf 1925351) (lf 990882087907393556) (lf 1925351) (lf 1925351)) (lf 3244301)) (node (node (lf 5570207763) (lf 3490021416) (lf 5570207763) (lf 5570207763)) (node (lf 16845856947) (lf 1098983324385181746) (lf 16845856947) (lf 16845856947)) (node (lf 68726792429645) (lf 6789203550022498926628) (lf 68726792429645) (lf 68726792429645)) (lf 3162443)) (node (node (lf 14698111123) (lf 136347495333932) (lf 14698111123) (lf 14698111123)) (node (lf 120410416455883) (lf 990873291008933896) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727329300533) (lf 1062970469747884074) (lf 68727329300533) (lf 68727329300533)) (lf 3359103)) (node (node (lf 88255274378863047984037892) (lf 131948912214068) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 65426781003847) (lf 7453151215494289850380) (lf 65426781003847) (lf 65426781003847)) (node (lf 1711438235534573684) (lf 1062960569982451786) (lf 1711438235534573684) (lf 1711438235534573684)) (lf 981884785264377910))) (node (node (node (lf 9597722763) (lf 918820090991149084) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 1004413777510744084) (lf 64324987412501) (lf 64324987412501)) (node (lf 15906676901) (lf 8707664924895688933396) (lf 15906676901) (lf 15906676901)) (lf 3522845)) (node (node (lf 29139004465157) (lf 100059182432296) (lf 29139004465157) (lf 29139004465157)) (node (lf 16913006748) (lf 1099000917913403462) (lf 16913006748) (lf 16913006748)) (node (lf 7584211051) (lf 7748524313849688014884) (lf 7584211051) (lf 7584211051)) (lf 3359063)) (node (node (lf 14832345243) (lf 1117005965339246636) (lf 14832345243) (lf 14832345243)) (node (lf 1810637) (lf 6272640657369000624136) (lf 1810637) (lf 1810637)) (node (lf 7986667575) (lf 909824988243640370) (lf 7986667575) (lf 7986667575)) (lf 138549404860432)) (node (node (lf 31338833174565) (lf 1135007169977679926) (lf 31338833174565) (lf 31338833174565)) (node (lf 16644776150) (lf 6272640659568023879692) (lf 16644776150) (lf 16644776150)) (node (lf 1056879) (lf 1099008059235991656) (lf 1056879) (lf 1056879)) (lf 1117005968225271886))))) (node (node (node (node (node (lf 155659) (lf 138549404860512) (lf 155659) (lf 155659)) (node (lf 57727112241161) (lf 918839883542921280) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510733439179) (lf 6789167508031340363788) (lf 121510733439179) (lf 121510733439179)) (lf 115457138689183988937637950)) (node (node (lf 13624270987) (lf 85768349745180) (lf 13624270987) (lf 13624270987)) (node (lf 11363716797751741530148) (lf 122610311659540) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 7449944167) (lf 990893083023835156) (lf 7449944167) (lf 7449944167)) (lf 3178789)) (node (node (lf 10537312403) (lf 5637570600) (lf 10537312403) (lf 10537312403)) (node (lf 1581247) (lf 111063493050442) (lf 1581247) (lf 1581247)) (node (lf 16175194347) (lf 9002902910864219226148) (lf 16175194347) (lf 16175194347)) (lf 3539287)) (node (node (lf 14832345237) (lf 138546787287084) (lf 14832345237) (lf 14832345237)) (node (lf 15906611405) (lf 8707610875103090622472) (lf 15906611405) (lf 15906611405)) (node (lf 16577880279) (lf 1098997068280528946) (lf 16577880279) (lf 16577880279)) (lf 837759151358033948))) (node (node (node (lf 1409359877) (lf 5637472272) (lf 1409359877) (lf 1409359877)) (node (lf 8633913991695749628042) (lf 630578720997998600) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 138553297944780) (lf 972886380558991372) (lf 138553297944780) (lf 138553297944780)) (lf 8658067553)) (node (node (lf 112710479093899) (lf 1134992876326191132) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653869361651925158) (lf 118758262431780) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66528037642281) (lf 120960775782420) (lf 66528037642281) (lf 66528037642281)) (lf 3359023)) (node (node (lf 14563860617) (lf 112155823800360) (lf 14563860617) (lf 14563860617)) (node (lf 1867980) (lf 129757339156588) (lf 1867980) (lf 1867980)) (node (lf 16175194349) (lf 9003074047650059616292) (lf 16175194349) (lf 16175194349)) (lf 3178857)) (node (node (lf 1269911) (lf 927837186387722286) (lf 1269911) (lf 1269911)) (node (lf 16107815116) (lf 828737105206640648) (lf 16107815116) (lf 16107815116)) (node (lf 141303956283609) (lf 118759604682808) (lf 141303956283609) (lf 141303956283609)) (lf 95668450738220))) (node (node (node (lf 1006706695) (lf 102258474123280) (lf 1006706695) (lf 1006706695)) (node (lf 16040452239) (lf 1098953083654496264) (lf 16040452239) (lf 16040452239)) (node (lf 1585337444088922144) (lf 1098999264753647628) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3195139)) (node (node (lf 927837190347636870) (lf 864776896805077020) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12953526455) (lf 122610311807014) (lf 12953526455) (lf 12953526455)) (node (lf 15772246187) (lf 990883188492779556) (lf 15772246187) (lf 15772246187)) (lf 3350935)) (node (node (lf 972878685320429704) (lf 1135043453861691432) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 22012559430) (lf 630578721601978376) (lf 22012559430) (lf 22012559430)) (node (lf 16577880243) (lf 120957419978790) (lf 16577880243) (lf 16577880243)) (lf 3252619)) (node (node (lf 1581217) (lf 105559559241780) (lf 1581217) (lf 1581217)) (node (lf 133055538446547) (lf 120955406712840) (lf 133055538446547) (lf 133055538446547)) (node (lf 16980599019) (lf 1098999268645961798) (lf 16980599019) (lf 16980599019)) (lf 864786796906020910))) (node (node (node (lf 1122313) (lf 1117004865827602448) (lf 1122313) (lf 1122313)) (node (lf 133603213631667) (lf 1098955282677751820) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990819) (lf 8707610881700160389140) (lf 1990819) (lf 1990819)) (lf 3457297)) (node (node (lf 10403094675) (lf 113254932512808) (lf 10403094675) (lf 10403094675)) (node (lf 138001260109995) (lf 1004413780866187334) (lf 138001260109995) (lf 138001260109995)) (node (lf 110016824881924623630434348) (lf 801730900605157412) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3391821)) (node (node (lf 15944730714125) (lf 102260219002924) (lf 15944730714125) (lf 15944730714125)) (node (lf 1053962173263995018) (lf 6272631650169745866760) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 112434676543674628493180980) (lf 990893085037101106) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 10939293740)) (node (node (lf 125355399856260) (lf 136347495694388) (lf 125355399856260) (lf 125355399856260)) (node (lf 135804250415315) (lf 9002677717688710758412) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245789) (lf 120960372768850) (lf 139105067245789) (lf 139105067245789)) (lf 102265520914490)))) (node (node (node (node (lf 1138821) (lf 864776894657298448) (lf 1138821) (lf 1138821)) (node (lf 57728185999369) (lf 112156629172300) (lf 57728185999369) (lf 57728185999369)) (node (lf 138003542139035) (lf 765688909446594572) (lf 138003542139035) (lf 138003542139035)) (lf 2105567)) (node (node (lf 1155085) (lf 85765396987932) (lf 1155085) (lf 1155085)) (node (lf 65424767508531) (lf 122605479460884) (lf 65424767508531) (lf 65424767508531)) (node (lf 7986798663) (lf 7453376399873705295892) (lf 7986798663) (lf 7986798663)) (lf 3309861)) (node (node (lf 5838921751) (lf 131948911951912) (lf 5838921751) (lf 5838921751)) (node (lf 1581121) (lf 1099000918181838922) (lf 1581121) (lf 1581121)) (node (lf 16040943823) (lf 990907377748951076) (lf 16040943823) (lf 16040943823)) (lf 3318163)) (node (node (lf 270359) (lf 136347495694380) (lf 270359) (lf 270359)) (node (lf 12322920488879339945998) (lf 9002776794681489833992) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9150697582724241866934) (lf 1098976173398753330) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 10939105320))) (node (node (node (lf 2483200005) (lf 136347495235600) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 860278797419986952) (lf 59926403915789) (lf 59926403915789)) (node (lf 138553297830044) (lf 9002902897670079692812) (lf 138553297830044) (lf 138553297830044)) (lf 8658034753)) (node (node (lf 112159649513604) (lf 927827290380206108) (lf 112159649513604) (lf 112159649513604)) (node (lf 1515577) (lf 1098968476817285156) (lf 1515577) (lf 1515577)) (node (lf 1925227) (lf 120956212019220) (lf 1925227) (lf 1925227)) (lf 3277107)) (node (node (lf 14563942549) (lf 6443139112) (lf 14563942549) (lf 14563942549)) (node (lf 15302492292) (lf 134148204068959) (lf 15302492292) (lf 15302492292)) (node (lf 2105585) (lf 9002812839971183280166) (lf 2105585) (lf 2105585)) (lf 3342701)) (node (node (lf 1237135) (lf 1116988373153251374) (lf 1237135) (lf 1237135)) (node (lf 50033618231379) (lf 9002902895471056437256) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058410315284696) (lf 1062970470687408184) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 105564055535660))) (node (node (node (lf 4764852231) (lf 5637570576) (lf 4764852231) (lf 4764852231)) (node (lf 16174817455) (lf 738667311078342668) (lf 16174817455) (lf 16174817455)) (node (lf 942183) (lf 6125057704176870785044) (lf 942183) (lf 942183)) (lf 3285391)) (node (node (lf 10035172900632860393480) (lf 963856087936303132) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 136352328261814) (lf 1098983323579875366) (lf 136352328261814) (lf 136352328261814)) (node (lf 62129722712141) (lf 6567806592340562624548) (lf 62129722712141) (lf 62129722712141)) (lf 3522881)) (node (node (lf 6107144219) (lf 102258474123308) (lf 6107144219) (lf 6107144219)) (node (lf 1663051) (lf 6124985639985762959368) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 9002812842170206535722) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3473785)) (node (node (lf 417827) (lf 1117004865827602484) (lf 417827) (lf 417827)) (node (lf 1089990970954113170) (lf 9003074032256896827400) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16846315707) (lf 990907380299087946) (lf 16846315707) (lf 16846315707)) (lf 100066497314868))) (node (node (node (lf 9740061023700435124228) (lf 1117024657037197328) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1089973376418857106) (lf 891794094777950228) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7852597349) (lf 9002776801278559600660) (lf 7852597349) (lf 7852597349)) (lf 3277077)) (node (node (lf 14161207443) (lf 6442811432) (lf 14161207443) (lf 14161207443)) (node (lf 16980123835) (lf 120959567388742) (lf 16980123835) (lf 16980123835)) (node (lf 139104127590605) (lf 7748461263454904713252) (lf 139104127590605) (lf 139104127590605)) (lf 3162451)) (node (node (lf 1279039888305635348) (lf 105559559241772) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 182526178598924) (lf 7453223270889304653832) (lf 182526178598924) (lf 182526178598924)) (node (lf 138555110105330) (lf 7453376416366379712562) (lf 138555110105330) (lf 138555110105330)) (lf 10939170832)) (node (node (lf 88859811120682653817520134) (lf 1135043453861691444) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 135804116164807) (lf 6789140486433576091660) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050869) (lf 14765719656) (lf 17249050869) (lf 17249050869)) (lf 105564055797824)))) (node (node (node (node (lf 1204359) (lf 1116978477548142608) (lf 1204359) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 1117004865827766348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8191345281055680184474) (lf 9002812825677532119052) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056383)) (node (node (lf 24740957921293) (lf 918820090991181852) (lf 24740957921293) (lf 24740957921293)) (node (lf 101717107957927) (lf 1098983322371915796) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577781959) (lf 8707754996888236507156) (lf 16577781959) (lf 16577781959)) (lf 3309863)) (node (node (lf 1761431) (lf 100061195714600) (lf 1761431) (lf 1761431)) (node (lf 1441222253865320480) (lf 115455701016658) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040714415) (lf 118758262505508) (lf 16040714415) (lf 16040714415)) (lf 3473761)) (node (node (lf 221199) (lf 819750793317351470) (lf 221199) (lf 221199)) (node (lf 13893197967) (lf 972875385174114312) (lf 13893197967) (lf 13893197967)) (node (lf 66528306077753) (lf 9002902921859335503928) (lf 66528306077753) (lf 66528306077753)) (lf 100066497314856))) (node (node (node (lf 1122437) (lf 105557411594256) (lf 1122437) (lf 1122437)) (node (lf 11142112669538808283150) (lf 945830694914506760) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 778319) (lf 945832894541742092) (lf 778319) (lf 778319)) (lf 17249050873)) (node (node (lf 3154255887) (lf 1080949679992504348) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558569) (lf 1004400584578973734) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315742763) (lf 1098959680724336660) (lf 7315742763) (lf 7315742763)) (lf 3359031)) (node (node (lf 12416458889) (lf 117654187327528) (lf 12416458889) (lf 12416458889)) (node (lf 5839052807) (lf 6124949611188743929864) (lf 5839052807) (lf 5839052807)) (node (lf 7986896979) (lf 8707691956389057855526) (lf 7986896979) (lf 7986896979)) (lf 3441009)) (node (node (lf 2214830097) (lf 918834384642424884) (lf 2214830097) (lf 2214830097)) (node (lf 50033483997203) (lf 9002920909869565952008) (lf 50033483997203) (lf 50033483997203)) (node (lf 1153058410315055288) (lf 9003074058645175894072) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 117658683621420))) (node (node (node (lf 10134560903) (lf 136347495333904) (lf 10134560903) (lf 10134560903)) (node (lf 16107700398) (lf 1004411577950584844) (lf 16107700398) (lf 16107700398)) (node (lf 1925349) (lf 7305649324896429572116) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 1224996691971768328) (lf 9150666010240467468316) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11585104751532957843482) (lf 122610311839786) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68727060930637) (lf 990885387516067876) (lf 68727060930637) (lf 68727060930637)) (lf 3424585)) (node (node (lf 10537361547) (lf 5637570604) (lf 10537361547) (lf 10537361547)) (node (lf 99740291179273090748661770) (lf 7305577260705321746440) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727597867061) (lf 8707755008982864412714) (lf 68727597867061) (lf 68727597867061)) (lf 3375485)) (node (node (lf 1466531) (lf 1117005965339246644) (lf 1466531) (lf 1466531)) (node (lf 1531287650685304852) (lf 6567707499954620760076) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2072701) (lf 1098997069891141706) (lf 2072701) (lf 2072701)) (lf 10939531316))) (node (node (node (lf 2885787659) (lf 85765396955164) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864371) (lf 909808493555867668) (lf 64325255864371) (lf 64325255864371)) (node (lf 7852564517) (lf 972875385979420692) (lf 7852564517) (lf 7852564517)) (lf 3391773)) (node (node (lf 7748434236364146507923) (lf 95661001654312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16913006778) (lf 1098987168514752575) (lf 16913006778) (lf 16913006778)) (node (lf 1135037413930598604) (lf 8707691955289546227748) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3342675)) (node (node (lf 86322065875085) (lf 112156629106732) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758980237) (lf 738665112659066888) (lf 13758980237) (lf 13758980237)) (node (lf 2023543) (lf 9002902918560800620594) (lf 2023543) (lf 2023543)) (lf 113260637044752)) (node (node (lf 1035923583015338118) (lf 918834385179476022) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 9076798002144061472918) (lf 738667311682322444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980484317) (lf 134154915053672) (lf 16980484317) (lf 16980484317)) (lf 112155823800355)))) (node (node (node (node (lf 1335443) (lf 100059182333968) (lf 1335443) (lf 1335443)) (node (lf 837765199679471754) (lf 131948912312404) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 139103053766861) (lf 828739304229896204) (lf 139103053766861) (lf 139103053766861)) (lf 9445859000902036996286)) (node (node (lf 80999653353768227677749252) (lf 981870486713892892) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135802102669479) (lf 891802892548751396) (lf 135802102669479) (lf 135802102669479)) (node (lf 8121032807) (lf 909808495569223700) (lf 8121032807) (lf 8121032807)) (lf 3309867)) (node (node (lf 10134659209) (lf 918839882200645672) (lf 10134659209) (lf 10134659209)) (node (lf 581699) (lf 129756868477023) (lf 581699) (lf 581699)) (node (lf 1657386792662171752) (lf 1062970469345230884) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3162467)) (node (node (lf 1319063) (lf 819750795330633774) (lf 1319063) (lf 1319063)) (node (lf 16174932173) (lf 7453313342881852227592) (lf 16174932173) (lf 16174932173)) (node (lf 13872528070710259417144) (lf 972892980581646392) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 10939531304))) (node (node (node (lf 11074183301) (lf 136347495268368) (lf 11074183301) (lf 11074183301)) (node (lf 11745452175) (lf 122610311561224) (lf 11745452175) (lf 11745452175)) (node (lf 193522637217886) (lf 1062968268711362572) (lf 193522637217886) (lf 193522637217886)) (lf 17249018049)) (node (node (lf 13892706443) (lf 819740900531290140) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023605) (lf 1004413778718703654) (lf 66524816023605) (lf 66524816023605)) (node (lf 15906726091) (lf 6789149506826970382372) (lf 15906726091) (lf 15906726091)) (lf 3211577)) (node (node (lf 828750302433935496) (lf 136347495694376) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 126457663250566) (lf 7453115184498247565320) (lf 126457663250566) (lf 126457663250566)) (node (lf 16846332147) (lf 9002902911963730853926) (lf 16846332147) (lf 16846332147)) (lf 3539313)) (node (node (lf 6509830161) (lf 1116994970222805044) (lf 6509830161) (lf 6509830161)) (node (lf 102158438002440724053245970) (lf 9002956938666584981512) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615707) (lf 9002956972751445442630) (lf 8389615707) (lf 8389615707)) (lf 138549404860460))) (node (node (node (lf 13355835527) (lf 918839882200645648) (lf 13355835527) (lf 13355835527)) (node (lf 32439150206995) (lf 120955675074572) (lf 32439150206995) (lf 32439150206995)) (node (lf 1990887) (lf 738671709728833556) (lf 1990887) (lf 1990887)) (lf 3293453)) (node (node (lf 5570224147) (lf 100059182366760) (lf 5570224147) (lf 5570224147)) (node (lf 12550758555) (lf 1004411580903374904) (lf 12550758555) (lf 12550758555)) (node (lf 68726792429613) (lf 7305712384087305895972) (lf 68726792429613) (lf 68726792429613)) (lf 3244363)) (node (node (lf 12550627467) (lf 138546787024940) (lf 12550627467) (lf 12550627467)) (node (lf 113813212455051) (lf 666607518621007880) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727329169461) (lf 1062942977796407338) (lf 68727329169461) (lf 68727329169461)) (lf 3383707)) (node (node (lf 88255274414891845003001860) (lf 138546787287092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 47834326425623) (lf 972858892767887372) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711438235534573676) (lf 1098989367538286666) (lf 1711438235534573676) (lf 1711438235534573676)) (lf 100066497658934))) (node (node (node (lf 10403029131) (lf 927827290380107804) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 945837291984273428) (lf 31339638464533) (lf 31339638464533)) (node (lf 2007269) (lf 9002812830075578630164) (lf 2007269) (lf 2007269)) (lf 3359007)) (node (node (lf 46732801187861) (lf 102258474123304) (lf 46732801187861) (lf 46732801187861)) (node (lf 532543) (lf 945866978798223434) (lf 532543) (lf 532543)) (node (lf 7584211047) (lf 972886382169604132) (lf 7584211047) (lf 7584211047)) (lf 3408215)) (node (node (lf 10805813397) (lf 117653516222508) (lf 10805813397) (lf 10805813397)) (node (lf 1941709) (lf 6789149491433807593480) (lf 1941709) (lf 1941709)) (node (lf 16712130803) (lf 9002920932959310135346) (lf 16712130803) (lf 16712130803)) (lf 89620666974236)) (node (node (lf 22542605918217) (lf 102261024522298) (lf 22542605918217) (lf 22542605918217)) (node (lf 1794139) (lf 6789149493632830849036) (lf 1794139) (lf 1794139)) (lf 1056863) (lf 1135020366734786638))))) (node (node (node (node (node (lf 286739) (lf 85764591550480) (lf 286739) (lf 286739)) (node (lf 31338833158153) (lf 9150503900445091135552) (lf 31338833158153) (lf 31338833158153)) (node (lf 138003542139091) (lf 7305676342096147333132) (lf 138003542139091) (lf 138003542139091)) (lf 2105595)) (node (node (lf 11476885643) (lf 1080949679992406044) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 81370840293396) (lf 1499191) (lf 1499191)) (node (lf 7986815079) (lf 828743702276407316) (lf 7986815079) (lf 7986815079)) (lf 3195173)) (node (node (lf 10537312389) (lf 117653515960360) (lf 10537312389) (lf 10537312389)) (node (lf 1564859) (lf 111057654505546) (lf 1564859) (lf 1564859)) (node (lf 16175194343) (lf 972888581192892452) (lf 16175194343) (lf 16175194343)) (lf 3359067)) (node (node (lf 14832345229) (lf 117654187327532) (lf 14832345229) (lf 14832345229)) (node (lf 14832738445) (lf 9002758780282980319240) (lf 14832738445) (lf 14832738445)) (node (lf 16577880247) (lf 120958225285170) (lf 16577880247) (lf 16577880247)) (lf 864780749122306076))) (node (node (node (lf 2483101701) (lf 117653515862032) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 860268901815189512) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510666272924) (lf 990900779068473356) (lf 121510666272924) (lf 121510666272924)) (lf 8658067521)) (node (node (lf 112710479093893) (lf 7527055294175667142684) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 120957285687332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7584161833) (lf 118757188763668) (lf 7584161833) (lf 7584161833)) (lf 3408175)) (node (node (lf 14564139159) (lf 112156629106728) (lf 14564139159) (lf 14564139159)) (node (lf 1671300) (lf 134155183489119) (lf 1671300) (lf 1671300)) (node (lf 1974511) (lf 6789167522324991524902) (lf 1974511) (lf 1974511)) (lf 3211625)) (node (node (lf 1269903) (lf 963865983540953134) (lf 1269903) (lf 1269903)) (node (lf 1966286) (lf 8707691939896383438856) (lf 1966286) (lf 1966286)) (node (lf 141303956283577) (lf 1062968271664152632) (lf 141303956283577) (lf 141303956283577)) (lf 10939170860))) (node (node (node (lf 1543577607) (lf 105557411659792) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971407) (lf 1099000913752653832) (lf 131403384971407) (lf 131403384971407)) (node (lf 843877) (lf 1062926485121990668) (lf 843877) (lf 843877)) (lf 3219847)) (node (node (lf 9346855575561) (lf 918820092333621276) (lf 9346855575561) (lf 9346855575561)) (node (lf 136902151184567) (lf 105014501376038) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224444023324234301610) (lf 747687705076613156) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408193)) (node (node (lf 972878685320413320) (lf 95661001654316) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 22012280840) (lf 8707493781512778776584) (lf 22012280840) (lf 22012280840)) (node (lf 16846315731) (lf 1062940778773151782) (lf 16846315731) (lf 16846315731)) (lf 3375481)) (node (node (lf 303139) (lf 1116998268757737524) (lf 303139) (lf 303139)) (node (lf 119861130453138) (lf 1098999264485212168) (lf 119861130453138) (lf 119861130453138)) (node (lf 16980599003) (lf 1062958370959196230) (lf 16980599003) (lf 16980599003)) (lf 95668451049518))) (node (node (node (lf 1140924423) (lf 6443139088) (lf 1140924423) (lf 1140924423)) (node (lf 837769598262853778) (lf 1004392886789505044) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1089999768121016482) (lf 9002758786880050085908) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3490065)) (node (node (lf 12013707411) (lf 5637505064) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109979) (lf 945864779774967878) (lf 138001260109979) (lf 138001260109979)) (node (lf 110016824868412175078228012) (lf 8707664933691781955620) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3359055)) (node (node (lf 18143888187405) (lf 1080966172666970156) (lf 18143888187405) (lf 18143888187405)) (node (lf 1053962173398212746) (lf 6567779555349635563528) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 139104933028083) (lf 828760194950823986) (lf 139104933028083) (lf 139104933028083)) (lf 89620666875920)) (node (node (lf 1368103) (lf 138546787385396) (lf 1368103) (lf 1368103)) (node (lf 135804250415303) (lf 6125057699778824273932) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980599029) (lf 1062970472432238674) (lf 16980599029) (lf 16980599029)) (lf 1135009371618508858)))) (node (node (node (node (lf 1204357) (lf 918820090991050768) (lf 1204357) (lf 1204357)) (node (lf 10920940888539839889416) (lf 1080976068271833164) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 138003407855819) (lf 9002776796880513089548) (lf 138003407855819) (lf 138003407855819)) (lf 2105535)) (node (node (lf 24740152582155) (lf 819740897712635932) (lf 24740152582155) (lf 24740152582155)) (node (lf 93696104730989123407855638) (lf 1062930883168165908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6912794663) (lf 972886381095862292) (lf 6912794663) (lf 6912794663)) (lf 3326245)) (node (node (lf 1237139) (lf 136347495333928) (lf 1237139) (lf 1237139)) (node (lf 1441187619047669792) (lf 118761349439570) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16040943791) (lf 945846088681275428) (lf 16040943791) (lf 16040943791)) (lf 3375457)) (node (node (lf 270351) (lf 138546787385388) (lf 270351) (lf 270351)) (node (lf 12322920488879339913230) (lf 6789203534629336137736) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2039929) (lf 9003074055346641010738) (lf 2039929) (lf 2039929)) (lf 95668450738216))) (node (node (node (lf 9463472261) (lf 3490021392) (lf 9463472261) (lf 9463472261)) (node (lf 1351104630041640972) (lf 1004393985495842824) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 794719) (lf 909804097522712588) (lf 794719) (lf 794719)) (lf 8657969249)) (node (node (lf 112160656171146) (lf 85767544537116) (lf 112160656171146) (lf 112160656171146)) (node (lf 35737953558581) (lf 860280998456541222) (lf 35737953558581) (lf 35737953558581)) (node (lf 7449976939) (lf 1062970468271489044) (lf 7449976939) (lf 7449976939)) (lf 3309875)) (node (node (lf 12416360585) (lf 131948912214056) (lf 12416360585) (lf 12416360585)) (node (lf 1630279) (lf 1099008059235991647) (lf 1630279) (lf 1630279)) (node (lf 7986913395) (lf 972878685722312742) (lf 7986913395) (lf 7986913395)) (lf 3285391)) (node (node (lf 1564823) (lf 1135002771931168814) (lf 1564823) (lf 1564823)) (node (lf 63227757764691) (lf 972888579313844232) (lf 63227757764691) (lf 63227757764691)) (node (lf 1153058410315284664) (lf 1098999267706437688) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 113260637044780))) (node (node (node (lf 4764917767) (lf 119852807651344) (lf 4764917767) (lf 4764917767)) (node (lf 1573038) (lf 860278797688422412) (lf 1573038) (lf 1573038)) (node (lf 942187) (lf 6272631656766815633428) (lf 942187) (lf 942187)) (lf 3293443)) (node (node (lf 1224988445433233416) (lf 85768350105628) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1531963) (lf 1098969576328912934) (lf 1531963) (lf 1531963)) (node (lf 68726792478797) (lf 6789167521225479897124) (lf 68726792478797) (lf 68726792478797)) (lf 3547567)) (node (node (lf 3959644171) (lf 105557411659820) (lf 3959644171) (lf 3959644171)) (node (lf 58829979623499) (lf 6272559592575707807752) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007157) (lf 972878685990748202) (lf 2007157) (lf 2007157)) (lf 3539321)) (node (node (lf 1351843) (lf 1135019264605519924) (lf 1351843) (lf 1351843)) (node (lf 64327135158293) (lf 6051198665889813790732) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846250171) (lf 945866979402203210) (lf 16846250171) (lf 16846250171)) (lf 102265520603188))) (node (node (node (lf 9195012228) (lf 1135043453861691408) (lf 9195012228) (lf 9195012228)) (node (lf 8929061901273685835922) (lf 891817739512496148) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7047258149) (lf 6789203541226405904404) (lf 7047258149) (lf 7047258149)) (lf 3293461)) (node (node (lf 12013756563) (lf 131948911886376) (lf 12013756563) (lf 12013756563)) (node (lf 16980074653) (lf 122610312069190) (lf 16980074653) (lf 16980074653)) (node (lf 1135039063399416036) (lf 972878685588095012) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3227987)) (node (node (lf 1279039888305635340) (lf 1080969471201902636) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1679563) (lf 7748371176069194350600) (lf 1679563) (lf 1679563)) (node (lf 136355885498596) (lf 7748524321546269409330) (lf 136355885498596) (lf 136355885498596)) (lf 100066497314832)) (node (node (lf 127005875364007) (lf 7527136373262611120182) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211661586583) (lf 7305649320498383061004) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050845) (lf 129757137797228) (lf 17249050845) (lf 17249050845)) (lf 1080969474624847936)))) (node (node (node (node (lf 1335431) (lf 2953117712) (lf 1335431) (lf 1335431)) (node (lf 90068884532266470469812234) (lf 113256140800078) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 9224371956933029675162) (lf 7748461250260765179916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023663)) (node (node (lf 42333143965709) (lf 927827290380140572) (lf 42333143965709) (lf 42333143965709)) (node (lf 101717107957911) (lf 1099000914557960212) (lf 101717107957911) (lf 101717107957911)) (node (lf 16577781927) (lf 9002902902068126203924) (lf 16577781927) (lf 16577781927)) (lf 3326247)) (node (node (lf 12282159251) (lf 1116992771199516712) (lf 12282159251) (lf 12282159251)) (node (lf 1581241) (lf 1062964968028889170) (lf 1581241) (lf 1581241)) (node (lf 1974385) (lf 1062968270321975332) (lf 1974385) (lf 1974385)) (lf 3490145)) (node (node (lf 778255) (lf 95663149187118) (lf 778255) (lf 778255)) (node (lf 16040714439) (lf 990889783683596296) (lf 16040714439) (lf 16040714439)) (node (lf 13872528070710259515496) (lf 972888582535069752) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 102265520603176))) (node (node (node (lf 10000375941) (lf 5637505040) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594852366) (lf 1004418174752014344) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827035) (lf 9002956940865608237068) (lf 1827035) (lf 1827035)) (lf 17249050865)) (node (node (lf 5301739535) (lf 1116978477548339228) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023607) (lf 860288695038050342) (lf 66524816023607) (lf 66524816023607)) (node (lf 7181262891) (lf 9003074038853966594068) (lf 7181262891) (lf 7181262891)) (lf 3424567)) (node (node (lf 14563942537) (lf 119853210615848) (lf 14563942537) (lf 14563942537)) (node (lf 98531217821735768159698950) (lf 6272523563778688778248) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255332435) (lf 9002839861568947552294) (lf 8255332435) (lf 8255332435)) (lf 3457393)) (node (node (lf 4362346525) (lf 100061195714612) (lf 4362346525) (lf 4362346525)) (node (lf 63228026183699) (lf 990907375869902856) (lf 63228026183699) (lf 63228026183699)) (node (lf 1153058410180837560) (lf 9002920943954426413126) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 119857706909740))) (node (node (node (lf 11208302727) (lf 138546787024912) (lf 11208302727) (lf 11208302727)) (node (lf 1966272) (lf 945860934504169484) (lf 1966272) (lf 1966272)) (node (lf 1990885) (lf 7453223277486374420500) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 1204243) (lf 9298275991627431346204) (lf 1204243) (lf 1204243)) (node (lf 12550824107) (lf 1004411580500721714) (lf 12550824107) (lf 12550824107)) (node (lf 68727060930605) (lf 765702103586127908) (lf 68727060930605) (lf 68727060930605)) (lf 3457353)) (node (node (lf 12550643867) (lf 6442876972) (lf 12550643867) (lf 12550643867)) (node (lf 99740291233316286277107722) (lf 7453151213295266594824) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528305913909) (lf 9002902914162754109482) (lf 66528305913909) (lf 66528305913909)) (lf 3391869)) (node (node (lf 1351717) (lf 1135020364117164084) (lf 1351717) (lf 1351717)) (node (lf 186924762046484) (lf 6789068428839538032652) (lf 186924762046484) (lf 186924762046484)) (node (lf 68727732084845) (lf 120959835897930) (lf 68727732084845) (lf 68727732084845)) (lf 837769597188259894))) (node (node (node (lf 5033271307) (lf 819740897712603164) (lf 5033271307) (lf 5033271307)) (node (lf 29140480991253) (lf 909832138022010900) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443613413) (lf 990889784488902676) (lf 16443613413) (lf 16443613413)) (lf 3473693)) (node (node (lf 1220629) (lf 95663149137960) (lf 1220629) (lf 1220629)) (node (lf 138551351525532) (lf 1098987173548294214) (lf 138551351525532) (lf 138551351525532)) (node (lf 1135039063399366860) (lf 9002839860469435924516) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3375445)) (node (node (lf 10537361557) (lf 1117004865827602476) (lf 10537361557) (lf 10537361557)) (node (lf 14832738507) (lf 8707601867903835865096) (lf 14832738507) (lf 14832738507)) (node (lf 8121147479) (lf 7748542335944778924082) (lf 8121147479) (lf 8121147479)) (lf 119857706909712)) (node (node (lf 1035927981061849222) (lf 100062001266742) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9076798001593970114710) (lf 8707601870102859120652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131228) (lf 1099008065946943596) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 963883580894396494)))) (node (node (node (node (lf 729663413244969092) (lf 105557411561488) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1053944579064422562) (lf 138546787385428) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121510733389981) (lf 8707691942095406694412) (lf 121510733389981) (lf 121510733389981)) (lf 2105473)) (node (node (lf 81000834017446539126980612) (lf 85768349777948) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100617327796375) (lf 1004411579561197604) (lf 100617327796375) (lf 100617327796375)) (node (lf 66527500754985) (lf 8707773011286746021908) (lf 66527500754985) (lf 66527500754985)) (lf 3326251)) (node (node (lf 12416376981) (lf 105558753935400) (lf 12416376981) (lf 12416376981)) (node (lf 614467) (lf 14764802143) (lf 614467) (lf 614467)) (node (lf 1657395039200723052) (lf 1098999266364260388) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3260771)) (node (node (lf 1319055) (lf 837765193840148526) (lf 1319055) (lf 1319055)) (node (lf 16107815116) (lf 7748461248061741924360) (lf 16107815116) (lf 16107815116)) (node (lf 136905775554777) (lf 945857083797553208) (lf 136905775554777) (lf 136905775554777)) (lf 131952334995496))) (node (node (node (lf 1220741) (lf 138546786959376) (lf 1220741) (lf 1220741)) (node (lf 16040452267) (lf 1062924286098661384) (lf 16040452267) (lf 16040452267)) (node (lf 193520556818464) (lf 1098997065730392076) (lf 193520556818464) (lf 193520556818464)) (lf 17248952513)) (node (node (lf 11745222791) (lf 7527109337371195686940) (lf 11745222791) (lf 11745222791)) (node (lf 66524279119913) (lf 1004418176765280294) (lf 66524279119913) (lf 66524279119913)) (node (lf 15906726059) (lf 7305658340891777351716) (lf 15906726059) (lf 15906726059)) (lf 3359035)) (node (node (lf 972865490509791368) (lf 138546787385384) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 126458200121478) (lf 7748263089678137262088) (lf 126458200121478) (lf 126458200121478)) (node (lf 16443662547) (lf 9002920926362240368678) (lf 16443662547) (lf 16443662547)) (lf 3178869)) (node (node (lf 6510092321) (lf 1135009369000722484) (lf 6510092321) (lf 6510092321)) (node (lf 102158438020455122562727954) (lf 118756383457288) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8389615675) (lf 118760544206918) (lf 8389615675) (lf 8389615675)) (lf 95668450787374))) (node (node (node (lf 11208417415) (lf 105559559241744) (lf 11208417415) (lf 11208417415)) (node (lf 63225878454323) (lf 122610311593996) (lf 63225878454323) (lf 63225878454323)) (node (lf 1892515) (lf 8707601874500905631764) (lf 1892515) (lf 1892515)) (lf 3326221)) (node (node (lf 5570256915) (lf 102258474057768) (lf 5570256915) (lf 5570256915)) (node (lf 16845856939) (lf 120958627602488) (lf 16845856939) (lf 16845856939)) (node (lf 68726792233005) (lf 7453286336677250744356) (lf 68726792233005) (lf 68726792233005)) (lf 3260747)) (node (node (lf 14698373275) (lf 864791188308672556) (lf 14698373275) (lf 14698373275)) (node (lf 1053962173398221003) (lf 8707529810309797806088) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 112434676557187077582389332) (lf 1098971775352242218) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3506559)) (node (node (lf 88255274414894044026257412) (lf 1080983764853276724) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12618104422856248672278) (lf 990873291277369356) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1711436586065756268) (lf 9003074068540780544074) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 864793393975787578))) (node (node (node (lf 11476770955) (lf 85767544438812) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 1004418175557320724) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443547813) (lf 7305739396888977145876) (lf 16443547813) (lf 16443547813)) (lf 3473695)) (node (node (lf 10182836931262867980292) (lf 105557411659816) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 516155) (lf 118760812568650) (lf 516155) (lf 516155)) (node (lf 7584211023) (lf 990900780679086116) (lf 7584211023) (lf 7584211023)) (lf 3424599)) (node (node (lf 10805813389) (lf 6443139116) (lf 10805813389) (lf 10805813389)) (node (lf 1679501) (lf 7748380183268449107976) (lf 1679501) (lf 1679501)) (node (lf 16712130791) (lf 945853785262669874) (lf 16712130791) (lf 16712130791)) (lf 783715955829489692)) (node (node (lf 57727112241189) (lf 1080966172667183162) (lf 57727112241189) (lf 57727112241189)) (node (lf 67626072694859) (lf 747674510937079820) (lf 67626072694859) (lf 67626072694859)) (lf 1007727) (lf 119857706958938))))))
set_option maxRecDepth 524288 in
private def p21345 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ec1cd421d83a60872110c1d30441087e0e9821e882710dc20942a586120a92154c30905510aae18482aa85d30c1c17441f783a207da0f9c1d103e507e60e881f88447074c111426783aa099a135c1d504d507c60e881f087ef10e41fb43f588720fd21f9c43907e50a8e18482a2854f0c24153426f83aa09ba134c1d504d109b60ea826c844b074c112441b886e106a20bc437082d105621b8414883310dc20c4eb585923ad2741c1d31d05051e23f81469c5710e4715469183aa1a42722c3091c893af601f8e1483eb12640fa4ebb82ee06ca34cc74b0d311c0e35c87190e051ade3a586b69d7308f404182209d6f19bc3a14727892e16ba1a0c4790e4d092630e8249036502fe0318499068102ee05f80bb003d3ad6184858302260a9a759c42f0c661102758c62b0cf73a840dc871b02da1b3c33d4eaf837e3a5a756c1510b820eb4200416b812a365c0b54445885e1112755c03506553aa621c83fa9d4f141c28284669d4b0c2408982a29d471c4c3a4c74b0e913a8621781b908813a7e11d821e9d3b12047354e9b8c1218442fb4e998a9603cc1e44e97885e18cc2208d9306293a5601b84e89c6300ec7184e938336069409e469f8d8a1a7a0d1c1a3036204f2748c04106593a3e7448e8d80ae07da745c43708720f12744c49709261872130c1cd04c13a1e0e0813c8e5718dc39546578e1a195a11cc0b504713a1622881ed0caa1c8a741c4c50112088a740c6210aaa176a0f2c1cf08fe079273fc5130a1e119a10bc1cb00ea085a70dc22b00ea0dac70d4e7d8c22181c2da4e7b8c46176a73cc3070a7a15041744e1b863e12dc70d8e749cef066c0d2813e9ceb072c03c82169ce7066c0d281449ce3036c0168283079e38b4737ce29020119be386866e83c300e40f04e6d8be615b2338c6c50ce139ae0208e0c976f2edc1e78bc68ba7116c22e85d28eab12643aa4e6981fa05b2399c7570eb21cca733c42f0c5e110a732c473096a072c03a8e55042a398e34d86849cc302c431a861c9cbb10ec21c83409cb7092c04280c306c51aae03c821483c71d443554147839e00f40f14143828606740a34e5981e60f32147c301051d37f617e8dfc83eb0744031824303e91a963ae86a49ca710bc221816b1c971c4471ec7590ce938ee0e28115028902c62e285c308cd02be057800d0161368e0e881f48eab07443aa4d97832a03426c9c6cb0e2f1c6438b4d638b8205441694d4f860e173c395c5050c391b6e21b83070ba21872194c03f06511a462a580f304d5192623781dc81cb03946d2464381ce076e01b81830211039623c8da70c9211e46d38e5917420394697804909161204677820b038e392c22c8455045238f46a781db04421a1411986430d2207aa324ce5917420394697804909161204677820b038e11f47258d931b2e36a4234845908ae380c34286430d221c740f68e5d050e14cc72d826b1ac5039672c8ba1090233bc1058e4b08d211e46d380e51c061a24324872b0cb61a1432186db1b26365c259831f1c76353c03c8e610baa368c1c38c1906d60d5c05083fd02c6394a1c3c03b070e0c9a730c4b309ce0da41b58da31832061e01d81869c77116422a823b1c760882072c45908aa08a471e80e51a9d16de2e4861c8b6716dc30485b29c97009c7254d9d8c6e17da6c9cd9d1cb22e8422a836f06c60e441a18d929c87391c3444e3f8416380a6cece591742020460c80230112353c72181cb0032004c23e8da908d2114c240847919de369c10584b51c061a14321871d1b4639846ce83210a6211442448e3e9cc3115c7204187830e02c272fc4530679397618f84b308a1396e29885331b3a03cc6b14e599c72395e01a83269cab071c015822d03bd394e1bd842a9ca312cc2714e4f805e02b2726c1830151391e3a2872a83b7072423e8da908d2116422a848108f233bc6d381ff03b6077411482791c8e353a725c48119dd0de61bc80ac9c9307040e282f29c8f088c16b8d629c8b162c08d82a69c8708ac1138da708f633ba720c405079538fe6c98391067938f6114822d1a9e01fc60c4e3b801a0c9c71cc37b1b4538de009800d00dd38d6094811d036538ce22b8e31870e0cb2717c5490ba209b2081c3cf01b6040a716c4750506077a715c58b02360fca714c68b0cdb1cbc3364e278b8e105a274c07f015113960e781d316c91126274844909c93896262808906c5388e03f80e584760882071c0e501c606ca34bc43b0a2a0e6a32ac6550d2d1b4e38686d29c431d4436d46d18c861b4234dc7510d35387e1be847906591bc608a81b28c9b19343784727870a0cb2323c6470e4d1ab632686ac9c3b1b743a286ee9c370d54328869c9c33139c36d87510e511a4e3a986929c2f0dfc70ac47d0659384e0e781e08dc3039c08446518ca21b82350c6a10e7219da708c48117e9383e3a886909c1b073c0f24e0b81d20422332c71509ef1ce433244f389ee115427941178232045c00f4e098222043c00f49f38b8e056420b4917816a034a3aac06303ed15ce35f875d0ea90c5617e83148adb15cc22b856c9227244c15e82af0576245a489c91313e60ac4491491385660afc4894e078382044c0a24e0582aa05641b24e03838e076a700c05b00be06ca6ffcdff1c02008c0138bce9c0337fc5a5802b166137fe0128029005a2cca6fec1bf0625) (ReplayFast.packedGroup 6 0x12fc1104edb837e3b6a79fc6bf05a93c162e08f049e7b05347344759836a199c33c87588c8b1d4412fc66501a1097612f825d0c8a19341df46758cea034277bc1bd1ded399601780a882d339940b44f3b809207b279cc4c304453cde0dc87509e6b1bac38a4f338546161c1364d6384b6358a798c0e704cd3cbe08a83f48ec3111435dc7610bb5181635d86049b2f18946cb4f2d8af60a3a4f4c623036a135c04a873c8dd327a43744f2b89ae3b82785cf0b06ad3ca6325869c9e4f00c402a801e9e4b125419f4f2382260502790c45508c215ba78fc47f1cd53c7638487109e3702dc0684f198df61c3c22246ad8d5a19120a9c15302aa007a78bc4a700d6147433480d48ceb13dc33a47318dce1cc428f4e8f894e01ac7474f1588fa15ba789c5850c393c462a2861c9e1f140c11b4f0d8c8e1a1a702ce0507353c2e328867c9e1302d40684f0788fa0caa378c4390de11b1e39086c69dbb1b5c38a4ec5820e041400f4c0984260b524f4c6ff07c12796756851e93ab00ec19349cd8d4a19824e3c1ad027926f605c838e9333174420d495b8372025476186a10e2a065427b80d0921f0cc445bc57b021a0f8242ac113054d0e3627f838c8197243c4f489e51d8a273406582f1138e06fc76d86cb0cce275442a467782a2170416a422f981208b46ac40cb93ca22dc0dc8e97138e21544f281b913d23b14117890f05da09344ad89bd133202540a580b5042605bc33986770d4a13dc11a81fd0195273676289e51dba273476289e513d222dc0dc8e97138e0bb4126895b137a21544cc809b029602d40b78e5301a13c160a884029e07067c0d6813e9e03044c1544eff80ae368a77ec35b08293bee0358ef9816e3bde06984f70e2a111277ac62509be365a779c47906493bc676783149ddf189c18a4eed9ca6032a23dc47b1cd53bae03580d29dd3126419f49ed8b7a100a4f4c9ed13d23b9e178825693d322dc4f489c7036e3a5c4f24ee59c86139a4f4c8b713d227b4176895b137a052c4f28855012a1a860dc86a093db27a44f689e512b6135c42a8ee18c463b84761452382be174420c451d8a4617ec28e4edd85e23b72770c7110e2a1c843918ee09dc718c418a4ee18bba17fc28f49d580d6034c05b839d13a93b7e10982369d9f199c365422f9d8a08bc1788ece9dbb3abc4e34edb8c660c52117c8b713ca06e476288551d2e271c176822f12b626f44f4809502961a867618e4b02dd08be176824d12b626f44cc80950296084c0b786a1045d3b660a1811305990e3605b838c9daf3ab42904ed58e461482769c14b02dd3b460b78e4b08893b167628ecf938e3abc4f24ec59d8a27b448782eb12b626f42df89e50c4a215403581bd088a1c3c38887150d7e1c8427b85dd01a60354115819505a93b3602a806e9d9705342de8ec9875a1002763c4ff0a413b1645b89ed121e279431281b910aa01ac222895b0e2a025427b80d49d5b111474fc7170e753a3e06986690a4139c60b78e6581aa394e27b86769c5b1ccc2ee4e23835a05126cbc4450bba1d8639087108ebf3b0c33280d28ebb1a7c33f405580a601540d9475b8c9619f23accd9702dd1cf6068851f0cd319a439e4757816e034a3a9c0331c251d4631284448e972d2c1e78b788e8b03cc2a5826c8e83002c00a810884930c2c124416b836a05aa39cc1d11d1d1cde0dc8e52888318ac220472f88623ab2395c5c50e551c660e88e9e84730c0c11c470d838e39c2385c22d1cc91aae25b86aa8d9f00b47164649838e19221acc1d31c4508de1818236842b072c10a4355863e0d62180c1bb122d0a46180829083db07240f641eb839207aa11ac30304690c4e18f835485270c0414942d185fe0b420eec1c703b9077e0e381de84c7073413142fd85fa0c4a188c2fd06210c3e17e830e877b0c841de4337863a0cda1dcc32107710f0619083c087770c841dd44038862100a1c6c4350719194e36786528d9b1b3c36646bb8d9e1aea334c6cf0cd1066638c81988cf31c6433c46d98e321c2a333c7190ccd1b1638c86d880131b14004468f8d8a1a3a32fc6c50cbd1ac636286b08c971c34325465d8e1a1972379c70d0de51c8e39c87368dd71ce437546d78e721b5a37cc74b0df11ace3a586b28dff1d2c37f46d58e961b52390c7590ead1c263ac87088dcb1d6437246c18eb21b02341c75d0d05193e3ae864e8e0f1d7438346fb8eba1bea373c75d0dcd1afe3ae86be8d6b1d7435a471f8e5e1d0236ec7450db9196e3a2865a8d7b1d4c35e46818ea21a02221c75108851bb63a886ec8c0b1d84302471d8ebe1812341c75b0c09114638f84508d031c74228467f8e46114233ec72108a1066634081988ceb19fc0cc46538d060662327c67d0331002632980088c97193c00446458c960022320c6450011110e320800882db06e421784430e221d6433a814b02da1d5c2df85db0e1e1d7435f827b05a70bfc16942d585fe0b52200c43108010f7e21983de87c310cc1f0438f886a0e3a1a9c31f06a50d5e18f8356877f0c841df443d885e10f221fc42f087d3ae60e98eb89d6706fc7594e27886e389a746c1d11d1907860e781e09d8706f47334dfd8c6637f273ac4b71ce939662a58e589cab11cc72a4e2f83aa38ba6b1c2ff1ac538ce01d8e3293e710844f94ec1807a384a75fc03f064d092e185824a8737)) (q (ReplayFast.packedGroup 6 0x9845f481e30d6212d439f867f093e158a320c53101b60404335866d0dda1a2c1de864907770f6419f834317dd07b606d845708d2114c010800f00160eec5fc8b49041607b460a853904ee077434286ed077a0f6419f8343185907b606d8bf904163cc46108c4b041609ac1368287052a0b5c6018c0f0916012411481ed1f2a380a1ddc0db08ae00840078321077634945e681c704163cc46da8a691b1e09ac1368287052a0b5c6a58d610916012403a81ed0d261902534c20b004229a21ddc45708d2008400783bb16f22e1c5bc822d12a92e1e1168277173234f41368b87059e0b5c0ff8e63171934f613e826b052a2ea2680c07706d6110c033809e8777115c22a846908a6003c00583bb1a020dac685cd0b1f2e0d0c6824d0181b60d0c682833d067e0e441c583d91a1601dc25983130dbe19341de853919d20e2c13682cf05ae336470d83911a150eee06d8021001e003400581c7045a082c7018f310d0a38843768e6f04ee34040008049009634f419e833f07160f641de83bb089e0ff41b28d3f1aaf0dac1894d3d9b2a35d46ab8d3c9a7f366c6be8d3f1aaf0a541354d018dda383c010800f001a002c190844300ea01dc680826b04da0a1c1a18d57067e0f641de83bb089a0ff40f683651a7e0a546cd4d5785ae355a680c00d001635f41b283fd07760f6419f83431ae930be22b84690042003c1908f9d01b630bc6fd8d2318922f2c1168d011b8f071c010800f04ee09f47cc8d8d1b660a541368d4905ae07f40248d5f1eaa380a680c0db004239bc72a4c2f81b611a40108531185e37cc68a8c3b038e08b41418f290d9e0efc346868b07fa19bc38f81030aca058c2ea842b1bd930be06d845508a60084007800d001630bc6908bc9188e0a0c7d0853101b60084006800b077a0efc1ec83fd067e0d946e38ddb009601dc6844c2f8a62036c22b845508d2114c1908d011c22071c1418f29077a0efc1ec83fd067e0d946148c2f06660fec2c784b31eee1142794c2831f41342614181c701b60c84221866b0201340606d83210e1a2dd4680827b05023394679826b04da0a5416782d7198e335c0e48049096a08ac03a8f29042d34063868b750a62036c68083bd0dea1bb4338873f020615940b185d5085a346a680c70d0a62036c19083d9067e34040258fa30fea0ccc7d083bf07fa0d94684807709661d6a7d1c0db06d634241b283fd077e3e8637a8f9f8ce20402386c22d0e193e766598cb518ba2d745f085311f363954345871f0ac63e742c783d907f6329a7cdc22d04f209fc7cd8c79190e09b414a82cf05ae318c63481fd1cc712d47018e63042d3e762988e550d0a1a2c376871f077215941fe85d5084a32b27cdc27904d631e27ccc27704d636327a6c58b1e993e5e22a845307220cf400983629c3301dc259836b1c320c4a7c7cf8f03b93e5634986869f2700640564f9188ea14cc0ee82611f1f078c3424f8d81c214e41df4f8b88ee15c23a7c6cd0e9d3e2613186b10cfd15ae22a856a9f0f383c0f54f85896a138a7c1c01301593e062ca85629efb08b47014e439c86138a145c28b06120c2c7be4f7f8016114c1954f7d83e6114c0f88f7b80160caa7bcc27f03b939d625b875d1ce93dde38f85629eeb058c2164f738b2a032a2b5c4610ad53d5603a8f549ee317c42b84f0d9e1a12aa7b2cf6507793dbe01382790c913db625a86809ed7002c1964f6988b60d8a534c0d904ee29a27b3c38b0a2e0e8a7b2c6f30d193d56325868c9e6300b413e8a689e330e447124eb780b20cfa718c47d158d38a603b80a09c1b0c742448680959311f47184ac786f60c92560c0350659196e32d809e956f0e241964ab3856a21c2557c30b060a093a54cc1011d6e158a32dc65b0d1129a60808e290c91293e2718a2d889612aa4e1c479070a0c924d8c02d132b040471481dc8e07077c2b1871f0d150a2e74e8a991ece0c24185828b132a0c1c4d88e9d1532252c1098aaf043e087425f807f159208b4527447f8cde0402180c47d1d550a2e560828b055a3a7454c8a6908fe04ec1fc8ac7145a082c1a189070af604347aa870307c10a3648282b513850a2e55b8e9d15320a2c1048ac685172adc184830706023cc4559828d05162b04182847f11fe29a409883f9158e28b4483890b037e18cc1a18f1907c10c0623f8ab71d3a2a640d781a1027a2b1c104890b060a23fc319830b11ea019440d83010cca3d5a566c60f0c3616ba534c47f06120c1406582cd156e0adc15c88fe88ff183c184861b060a3d945598f67153211fc566827b04ea29a455b8e0d05993d9e7b28ab306120c141388279156e2b3416685a91581383609985ac88ff3d9455981af03420c24182814708fe29a4706827300662adc16685a9027d079601981e49ecb0c1c184826904ce3cc422b8541001e29a47068acd05062a627b1c30906163c4602b81f08ec3152478845dd8b7e1772380c19501a51bee2de862503721d82375c0b70e021bec375870f071e17ec7ab4f618e2611127afc15f0ba2105a7aec6250ec13b3e76782fc9eb716fc1694f598b120aaa78dc1bd1e353d5e0de84449eab15ec08682909ea71a3c33f4f5189fe147a7a7c1b9029a3b42763c4a51d8d3d3608d83f69e9716f46cb4f498aee166a7a3c0f101da06ca7a2c4a706913d0e183815703653cb60868f2c9e83) (q (ReplayFast.packedGroup 6 0x32dc62f8531038e0d3c34281e3052212dc635835718f609e4070826308860b3c024822504763192148c34f0d161c7c3428e2103c632bc0e3853115222a3c03b83210d02121c24284890916325419e838b06aa0ff41da83ff0886011c21285d50522127c63d429184f209842b085950b261814148434f8416157c7b78c7a800f0d3c630853118b60d4c37186df1c42194432f864d0686315419f83d90e520dac25980770642001c33e848b189a10ac27380a10baa3dd2215c22b189e08ec1104007800e07341e08c5107fa127a1a9c47f07160cf41de434f86d612cc105822d1c061a143448e211c8e0c4e23f8f6709c5001622a846908a62f8c5e78be5069e1a143448bdf1c8e00141a18bd8800b383c215833d067e0f64002839117b500161c586ed1c4214c4259831307fa0d5400283c0862710942ea84e1042f145c1d441ed88ae115423484530042003c006800b064230bc0f6821706262f8c5e78be5038e14c41a786850dda11445ed84b30d0212245ec833f07b20d4c1dc8bd507fa127c5ef445186ca0ff41dc834307b20cfc5ec442b841608a45e98221046608ec5e8848b009207aa1a7c20b08ae11a47b78e0317aa08a41ab8bd28627115c22a846908a60c4c65b8c5f069e0d0c64a434f841614c419e833f07160f641a98c7b0abe0d3c3428c9f0dda11441b24353841614c40708f651edd0d3e03b820b038e14c4190855f0d0a1a2c71086ed0e3e0d4c1dc834f07fa1a04657848b18ca10ac13f826b052a3222215c42b0ac90d4e1a983fd093e32ba2afce03044e31ac1abc2d704d90c4e22b845508d2114c190831306ae3184298834318aa0cf419f8f9707160f6462b84b306d611fc3fa86df0ca21c7c326867d077212741fe855f18b610ae2ea842486af10ac1ab864199420d8c1c885638686325a1abc20b045a380c3448e470d1a19743428e21038e0c8403b84b306d6340432083b706ad10ae105822d1c061a247238685038e0c84298842b0c820d0c2b1464189660dac340849b09c5158e298820b045a380c34286ed191a0cfc1ec83b907fa326c24fc425084e0bbc136442b8a62082c1168e030d161c7c34286ed06ca0ff41dc83d9067e0d0c64783fb0b1e158c13f826b059231fa189c45508d2114c21586850626082c7be431398c2314429880e10626315c1b18391077b0d0c62a431380ee12cc1b5834318aa0cf419f838b07b20c4c70e83bc8857115422983210dda10ac6308c510a6207340708f8d077a0ff41ec8365067e315c62a80770096110a215c6ed08aa11a419081c7041608b4701868d0cba10ac63e80e11f1a34041fe8365194110ae2348e2108aa10ac13c849f068631c224fc453067a3e5c1c58c7308ff01dc2598d56885714c4116820b1c061a2c38f868d0cba071c37685650ac617542c7842b18ea31dc1fd842507b211461fe83b888571bb419080e11f1a0ef468083fd07b20d941fd8c98842f115c22a846906422d7c5a58b61166208b429883bb1caa1a14346868b0d361bb432e871f0aca17545ad821716a23e341fe836508562d5c0b1807706d6028210bc26d059e0b5c10b8b4e8777071c22b846904f209fc5a88b5304d609b414a82cf05ae2d345a7848b096a1d7410b41ed88ae115423484530042003c006800b01b607b429883bb08a22ddc599847f0dea1bb4338869f0e7e127c13d8b6704da0b3c16b821716c9127e29881030aca058c2ea842d16e511fe19083bd077e0f641fe833f06ca2dac5b6848900ee12cc1b587f5066a1d6a228c53101b60c840e3828308fe2d1c24f83bd077e0f641fe833f06ca2cec59e8489096611445a1871f0cda159408185d502c610aa24fc283038e1bd432686ed0d1e1cfc32486cf0aca158c24f84d108a111fe141853108fe1bd4376868f0e7e1924254856288ff1c3429880db077a0efc1ec83fd067e0d945d58bb300ee0cd468443bb81b6115c234845307761954320853101b611a4229847f0d3a09ec349866f0de6040c0b1834319fd1a7622a84530d621bbc36e8b8d06d6337c1b183910d392e36229834319ba0cf47cb838b19be01dc25983128d630ef41ec833f0d3b0d0c66e46938e862fda23fc53101b6339c13d847f0e862fa223fc0db08fd195623484530d26195410682050d3a33d45c68cc88d3b14c406d845708aa11a422986b10d3a09b2358c45704d51a76102820d06860c8465f869d0de60ef41df83d907fa0cfc1b286b0997f0b3c10b8d3f052a368c11d8cce8cab114c23486930a62036c22b8455064234f4140826b04da195437a83bd077e0f641fe833f06ca0d0c358c2cf19d6340c67c829505ae0dac65f8cd10fea122c1158e748cab0b3c143869f0caa1ac469f829519ea085c16b8cce9a7f0b3c664821705ae32e210bc4b50456085a67fc3bd077e0f641fe833f084e33fa69ec0db1a7a11fc3a14d3d88a611a43498bf78a62036c5f4c5630b1e3e8429880db077a0f6419f83fb14d30d0c67e469381b619061418a68877714c406d83210c821a4c1dd8a69841626521ddca6907752e3614a81f6877714c406d86f507760ef2534c3210a621a4c06d8f9e8d63122c79d469385060a04135826d17ee2fb4143829505ae2f9c5f481c90916081402484b51d091906320827b05062faa320c53101b60c84320820504162f9c5f58bf703ee368c0e682870476) (ReplayFast.packedGroup 6 0x113429a83af0a6e011c5da836307220e2c5d68337009e013407f816302ce059421681990baa01ca001ce550d0e191c3448e470d1a19bc34286ed1c42071c1168a431482291c52280db0642011c5da836506c610241c8839307fa2eb41e0848907ba0f6c1ec868107f612bc258858f01fe058c0b38165085a18d430e85a31752082425583350a36110c38e807103310006005800d001e008400283cf000e000462583ab079e11a45fc820b08aa000c7018685068630b4229833d1c42115c022844f076614e460a838b08aa3e5c618835500f2303c11182e505c6106c4754045988a082c0018e030d0a0d0c616833f07b21bb406d83c107fa011424f8c14808b071c06d82770dda078c34d832104c6098416782870446303c25a86810912122c6168c03067e07e41ec823307821aac1fe83651861000e06d8229181e088c16782d7008a3052000c00b001a003c0108005079e001c06d8455064200046928d1f000608ac66c822304420b5c119823b19d2332c0e6848b040a01240f586950cae192c047806c800711a468584b306d6000c32c865f1c421cb4189400386d601dc0508163074210b41c585d51c310006005800d001e008400283cf000e115423484530002000c6ef836306860e446e540458a7209dc7c782628007071c06d83cf0042003419080770006089c6b0822304420b3c16b823b1b1e352c29c827700921ab4131400380ee0f3c6fc820b038e036c010800b0642380c342868d1c421bb422186570cba012c6e5833d067e0f641c5807700ce02740b1842707fa000c22783548003002c006800f004200141e7800708d2114c0008343041600841168e030d12391c3428e210016011c5868b091baa37646db833d067e0e641f4804502f60ed2063c217095501160058044808f12cc1b58312808b2c345848dd51bb236dc19e833f072e109c21683e70bde171c30e400184160084234822d1c061a24723868d0cba195c33786850dda036c1e7845708aa003c006836506c610dc1a180011f2e0e4c57b8dc508120ea428b852d0c3a011407f8163012e10b42ea8448808b09dc13e8d751b2a0a64135400188aa00341b1836501b60f3c010800101fe01b40b1816702ca01240238045051610dc1fe84691f2e0e4c57c8af51b8a194c0cc84090e0a10b42ea85ef0c3a15d41f083c1089e14dc039c4e10a36146438e400181fa01b4000809c800f036c22b845508d2114c1908dfb1a4631245e5822d1b8e002c0398e550d0a1bb470781c701b600840068321000e3524024844300ea01dc6af8ddd06ca0ff4063823303d6113424783c11b920f6419f40c7801a0882003c00b000d01ce0fe8d49000f368c119823b0e16357a002c45708aa11a42298005196632d462e8b5d17c23e6c0e3822d1caa32b4342868d0d12388432b8e47000e32741b28363081610241fe807303fa318c6d1823304761c2c634407387162f847108007193a1bb4368853115162a1c5448a8d08d20c847cb839507260ea46498517009601b406380c90a5a18742ba807301ba110c1e0809107ba112427181990bb2175c257871c81bb15d46538be115162a1c5448a8d01c203741d88c790332194c19b86b90e36112c247843f09c6318c1498291012e0a8445e40738642037c0398442800f0d4c23f400588a60c840028b5f16962d8459881c7045a14c41dd8b5916b63954342868b0d121a1c710871f1c8e191c1a780070a2e0e7c1c5847f044a2d5a003c45508d2001c1b58b5706ca0d8c2058138869f07fc5a68da3046608ec3858b4e844b11a47cb8b5509121a0426584a30ac104e65148a2708d23e5c1ca8b55091212ac2ca8b53014704e409381b2800f112427185531459001622b845508d2114c0028007044a190422a846908a6028c62b8f970779028e0e3820b045a380c342868d0d121a1c32b865d1c8e191c1a78c9b19321bb429883210686323419e833f072e0e641ec83e907ce0d5c1f58003084e058c05184cd09361a02001c3fd0782000c03643ff884a056421643eb993629dc53d83ab07d6187430f83ff09c21754215c425085a10360ac841a87ff29dc53d8a7914ea14c422584af096212ac2ca83fe87d7326c53b8a7b14f229d429885b907d6138422584af095616542c983ff8b22320438e81390db201b40d980030292100c1e04357993629dc53d80c701920ea428b852d0c3a16e41f584e1089612ac033835687d729dc53d85d5084a10b420683b5830206ca1abcc9914ee29ec53c8a750a620c842ca85930b2212742a98c810d02112409c84af012206cc38e8443029203740cc435387160e821a7c20b045a380c345871f0d1a197434286ed0a620d941b183fd086e0d0c1a78001000601241e0828b07b20cfc6478c9108120e4c1fd8353085a058c033809c86a7163c2ea86350ac2187413f85a318fd0d3e105822d1c061a141a183fd0dda071c2988321069e110c1e083d9067e323c105822d1c061a1c32386891c8e1a3432b83fb0b1e01b404883a90a2e293a1a7c20b045a380c1a184370d0e191c3448e470d1a195c06e80df07620e44648840b08120e541c9806d1922323c5368a6f14e2031c06483a90c9e066428b852d0e1e187421f8575052210b42ea84e1089612bc25884ab0b261c72148c1c103660fac4c34225993e0d8c1a183911929001e1908077000e)))) (q (q (ReplayFast.packedGroup 6 0xa1e0c18e9483cb079423e83dd09cd079607b83fc83b7015c037419984760872080c28d136d03a618b82cc804b009407484571d1611f4080855f0331068e1bd832681d33aac0128439086e03a40cc83c7001e113a0ccc0f7068628dc1e78a4707fa28e2074c0f7163603a41fe810196520f3c58940e9887210dc26683c681431b4c3464025804a3a7421c843b0a69009605084e7004a03a42704025814205940cc83290b6e11bc0e3802506420a1c257853103ca2aec0d186810d0a16440ed8100834712b41b381a315c907960508439087602fc0f28165033211e41c4844a83cb0a1c2578531064202840b28199065216dc013846f038e009456583410d021a140f28538868312b4259836715790a1e05084e702ca12840cc41e58142139c0b28199006e2b2c11485651561028619485b7004e082c237843908760f340f284e1079e12bc050847d1ef60cea050caef09e22b241cf8369070a06645728af3045a3df403b84b3014107960f28439086e39640f583c71d160404257800f002a117413c8f911cba2bbc1438abb1c6607e41a08199046608ec579870b15a50f360f283290b6e009c105846f079a26520f2c0db01b20794270854b02010f36258828304fa12bc1f58592865304e455d829580ae098601a806e83cb10e421b80d701b60f3427041a3896e0d64569409d83c607343408263095a0272080c43908760792012c489091612c401284890916120c2ec81a30b26098413e810084c30094244848b02ca0ca427381990a6e09c43218ad68347181424185d9004a122424581a3095e16a423e856f0a822b5c13b81008347009414181019d3a14da012c4890916068c258813b0b6e1814244848b0c1a12bc24185d91576068c223844d087210dc0128e9d0a6e187c342868d03c619bc130810109c20a541e3410181b60f3c080461f84160772306c48901ee122c1fe84b0852b00540fb4261850e0a5456b80d904c1181609984e689430dfc75e41a38912122c0d184b083cb2b5c05f8ab48347079425080f70345138621c843b157e02fc57444a1891612240ed860483cb18141b1848902722ba409884e10c3e183406d848b0b26111c080866d0cde1a2c3a18641095e12840ee81e50a6d1906223844d1f01187e244848b079e0c04257460d9d3a00b429b46058c0a06c430c82a70912122c24181a302723a3455d46058916122407b816505ca06622ecc43908760ce22dbc439087628c405f8a2e83b7139c073816503b606622c9c43908762b7405f8ab88b23082c7b74565830613a20ccc4390876066229bc439087614da2b0c52b04a10e9623b8f7087070e0c21d852b0749139e0b282e514950d9e21b843b01020d9a1dbc1cb08d63db2194cec106510d5e13582e8865305940f08a4a82cb0594189832906ae29cc1db8a848653059421b843b09ce0d7c22a832889cf0dbc0b243b39c4211fa050c4370d1a1a2432e8e470142139c0b183b28abf0dec72b453988de38fa213c46f1c050f6e018806e82cb05941ed8437030a109a29bc48b091214d654d80bf153d13d60df863305fa364c759416587b605941db831289e310dc2f98424876f0dec1a18e571451059653d83db062629cc0b283b7152611e41c2844b887210ec7b5833a876f10ec21c80bf14d604e45148049040a008c2258a7f039201dc18f84e108d612cc1db86851efa299c271c4810082113a1dbc443076e1a020b2ca73087610e405f8a6b039201dc18f831309c210dc225837b14fe10940b285f315262a5c23584b306d614c4785442786f6109a1edc3db1509138621c843b0916122453580bf14e51336007832a899702dc77b44b1887210ec56180bf15d512be21c843b15a202fc57d43db893a0f6a255ca3d02722bba1edcb1b0c1a18641ed449f958a02fc577449d87c22a12033c5f100cd0ff623e8eab07f9126e237802b03bd121e073826c890b10dc2f9837b08490b961bf82e488a300ec23c8ab6889f0dec196444b887210dc1e38e8b002a117472e44499d461672205c45504450ff60d183eb8b523aa21f0c47d07bb00fc1954139887210ec09c43db826616bc75443c1886e10ec04484c506cd0ef607383bb8a8209b21cfc377073d0ed61b7839e87671754214439f886e10ec1b0835f001a11541964363887210dc72c4357887210dc21d83390676116c009836686ab0b5c179435381723c3a1a7c1b91dad0c4e172837b16410b9621d83a0852718bc76182919d3e1482112c31704ad085e36385da81d310e421b80e883d714fc74540e981d20f1a0ccca55017e29420b2c4370bea109209cc059067503fe0318ee881bf18ec2da40dd8c6e16da064cf47079102761678222811f08b43674079844e2e2a039c07304f209ec5a5407396a20a0c5b34045806a0114038837b178d0116038837d00e600d40208021001a002c03c8b7717920a0c1e780db1cde011203cc0730e1a01c401a804106f62dca039c07106f600fc01a8b5a80e3000c192406d8b8e104a033c4bf09e9013e25f84f0809b08ec7a040458506071c3678649044e07fc5c58b8504760884003c45b1b4500162628364800700ec01a8041007e0084007800d00160eac234845508ae11f423c832303da00141e780db000e00045e68bb70e9629145a48a4117862e1c1168e550d0a1a3434486d11c4219bc7238003089e) (q (ReplayFast.packedGroup 6 0x1c0a2a3c5530db1150e2a385430c3916162c2861d0a8e0fda2b9c5730bb52d7629e853b0c3905be0da809502dd2d6e2e482e88d7706ec775443d8c4a15742df86bb08792d6628181e904712d5e2bf857d08cd2d460dd8b5096ab0b247804b519d9e034a5a7c6350bed2d360a0803115c92d263148f570e261c543a487230b2e2d1e3008520846307641184b3d87de018419f43f58b020fd21e1c3c308352cee28080b51d1d2cde19c8a0f166b125430e4a2788aa118451349318e0a24c2598ce7703112c860838105061602ec0d981551d89289e2e28a269263032c498855d12892c36251890c961307441254afb8022005c0374af79d06092a02ec05d06752bd60dd8314946f18a451b4af3822604f2575c0ff04952ba677880d495cb01640374a398c5228e21a7c62f069d2b766fa83431b811476253851c937b140c4de4565804e159229cc4730a711aae2c586aa8cb3126432c425d8642097256bc1cd1f110a461488e6695a7369467781ff1a5d2b4656882090406330a568cd1503f6350a565c22d199d2b26101820919892b0e69b81ff19ed2afe6988dab03fe33c2528cd2114a2311a55ec08705c603bc0b04abb88f23aaa549c05714ed08be1178a9294d729ac5584a97892607ca535cccf04562fb252aca6714aa2a5c5354ab9968a080c59a4ab7956e2f241018b84956f08341008d46956b2adc67a8ab516ed2ade55b8ab503f62e1255bcba703fa34d255ac20704023322558ccf5183e089c6a94a55845a295254fcbbf170207fc5b84a9784562a2a533ca9714cd29560fe8a54845f08bc669822b17e12a6e27a8926952f08ac1168b649527356461e82271a2d2a1e5438d471a4207f45e44a87950e2ddc0ff8b84950f082c5434a9191c213d44764a8f97ea07f45ff475b80a21d6a546cb3503fe2d12545cbf5040a2f9a544cd0d18b60f3c68f4a87999208146904a7f94fe29cc5ba8b6304062da2539ca73041207ec5c14a7394e62e9253fca7f041a08041038cc694ff29ec65e820519e529ee10581fd1a6529de2498da294eb124c1218da294e707fc5be4a719a6a08a4693438983720e22537c3fb022a0fda536ceaf11c129ae5358205041632e2535ccd703fa34a2533cb3704522cca52ac22917f529461138d5c80f32d1c03c8b76845f08a41174a4f9c1205122a5c22d1dc903ce2a580f294972e241148b68948f0adc27a42918c5e0a42521c13d028604541fd4a419b6208b467943c79e8e0f1a51cce6709460a4251bc4a30a41279674f851c8c1b18bc4f243858c5618341c242d3834a06b40458e08851f0a3c0c982d2946330fc1b58dd4945f1d147a640f381e60f2a516c62509c128a60de86708dbb30941a18c3a8c63184c30b86dc85fb18c417e46478c8e0d22513c56f0bed284e2a0826a941f124419c49f399fa2dc41a18d1480fb122c69d407b80fa01ec0d949b781de0b641334995898208824c3c25b1e59260e04381b28fd7074c0ea87eb0cda1f7a274c4c1043d00e601c84e8917b0bb44b347f58662111479a89bc8f770a9c15281191b451d760a58e688e9f07440ea82a4889b1444226474b8ace17da3a1c7bb08cd1cfe3058617022a0fe42d6853f07e51ce613d8ce0880317040a88400821b02dc086472d8a7e15ba38fc11507f20fd2386c1590311187e06281b2889306e440643d58aba03f41ea418d8af2187c12d84490e8e063435a828e8e0b155c2aa893287130e2421f46ef81060882374c3c908351b7620d81a507ed0e3e05c810d821a0e3a36cc55d01950b462df82d0871f0cc42bd838e8da7394c0b846cf8032005406242ab82360aaa257c4a1095e0d0c03946c59c961b12363c10d07bd1a4e16385ae8cab18ac4a044a189421a4c3638d228713392c1c4407380e61952363c27b050633921c7c6e9071d1b160dc8ed28d731064209815b07911ac6317843c8d27128462e44af895e1a4a2ebc5d70d051ab65e48bb106d62d121f5c45907d51aae08d82a88d3f3e1c342469d8d8a1cea066c66501991886077862082e73d1c1e5407383ae01cc5b08277173105c60b8818b02e51a560168e0282db18940b646939a0a315413d8cdc8d17283c26b8a128ce318ac224466f883a17da336c15f05d119660318da28c93017c32446578ad20bea32ac07316f1167617e874f0b39194e0af815905f1194603083e9067d188616c826c8b3718842aa859a8c9f09ec65d4649853607da323cedd0889190e16e82228c8325544c285551305112622484448c3f15e42ce460d9d461112302c07f015917662ae8557132516de0098220819307ac06445939ec61ce22c8c30b1cb5120607784808acb11bc30f453980563df206ec30701b9023e0e3808e888310bc22042158456085229bc0270a71072e0e586aa8a6b071c367451f886e27ca10ac075096a0852278c40506c9139e0718108851f15e414744e1888a3cd41c744cd84fa0a045bc44b780c20cea0cec1a5033a0622258c05d036512be257827904ee325a257cc71050635d2250c4a11b1a0a0c63c44a184f209dc65a44859d1238040fb4481835606a4227c76104d9113628684668897135c311851e888f01fc11143fd89fe0a4a1f5ce0902790f360a68388873f06f43a84389837205ba1c2c62b1e910d9e2408e9083cb07942428b1a868300ec70b4329858a0502146c27d11b5) (ReplayFast.packedGroup 6 0x1efc175877f08ca007422c80110f8e15c408480fd0aba0c5c0ea8c7d03a2319c75287c10512322a4f2c15f13c9143e287824a8bc316047978115038a0b2c5a68e3a8bbf17842fc85de94bf08141058cc28b3f167c2d2861c8c33186478040d78a16035a188c6170c1616b210bc627042e0c42525c63316a128f61028cc0945f1d9c035877c94531e8c035877a90bf030c165824e836f06e40db81b510bd27960ea81d30ba20ba24d9c2cb04ad260e5258ba68d7b15ec4c1407994ce01e2343c6bd0d0d26c631e863b04a51bf64c186fd0e5d260e1d686c6921f12a415c8a288feb140c3fa475f858213d23adc1a502811d1e0a6867a835706ac30e4719845a3062152c58305491a063408ec283bf071c23984b31ea6077a066c1bd019a10fa386c02708e6390c70147098c4a3b42375c30d04ad1b6604c80ce8d6b06f412fc25f08891abe0dc86251d963c74222469f9516082c54743cd9ca60f322eec4d70bb91a5e68f8ce304ea33c2340c71509ee3c6a335c1bd0ebd0cc619886eb121d194e78d89cd06a506c6061869682330b1c2c18309054e0a940d8811914ea1872325c9d516c9191e1648f228c3f07047a1440f83821c321b0c61d081e0d82170c65305c2174a30cc4950b163ada2dbc2c51d4914060a5809b176d13c671a8188897718bc2518646897306e46cb44ad892a160475b436386de0d8a255c4b90976187224fc07b0c3d12766558c5904f231d2241c6350b6902160418085098d110630b860b0b6910e62b3856908cd040e31e8102813f01dc04f407180e20c9a1f9c1150b020fe41f94437857226ca201ce670e261b547a243b5837a1102155c58b05550e3e0e28af2831b128c0c643838b3e0fea1b0c54307950d66042839506c100061b48ebf000231e41b5836906b20d0c000836b06d20e0c1b18ebf18e10e0e75f8c7286c73e5c1c8832d001600347b4833c80030da400081ed801e0c9a000c38306c601941b4836701ee0dac264808d00020e3c1928bb1064e07b41da8d76878311f42b8400187060d8c1b5838f06c60da407b836b099202340008325076b0da47cb8327000635fc1a18d6e800301941b38d77064a2ec40008326871f0f241da83e3071e361c7208d7a876b35e47208d80871f0d0c6b98e411ad90e0e1b4845706490d8e1b4836b06b10d7e1b48e5686b30c9472b832708aa2e5c5c8800d000613c45c9431d8b062d52189c1bb012a2ba2172ca2f1c890a1e22a84610ae1098e1bd8ebe83d710e478940db8a62036c54c418f8482368a06ac0e30212048475d40078476001c1ac40cf819e063c06a418d8c5e06320f2c4451e3a100a0f1c45308ba15c20e4c1f303e2116c2db419993ca3b0a0b9c0c30a8605ca0b2c21d0106260a09cc2c11bf9040e16385830b690386280829281af185c54982a8817f136426f8a22813b074c584407588e6390c29c40678a060e3a012c0251d3a2aa2026c1c90eb500961728a5f005601340f28067147a10dc21d8025160601d41af8455158101d6012836f16050096012846f0625009652f807700ce28f409c8aef063a00ac02681c71c061a340b2869f0c960144012830100ea2ca2012c025062501d634f82831361019e03383b51605019e0338b2908ea297c015804d03ca01dc18f8075005601340e38e030d0a110c34f816480cf019c03ac43908760124025849e80cf297c05f8b0307822b5403a847d03d62c4c190806701ae1a7c070809d150902fe52f831f00ee019c34f849c813b2b6401f83bd0a820424177857080cf00ac02681c70c961a3429b8312809b013423e809d14be08b41138b2515aa0df4033409d868201360268ad50452089c1c1404d96520f045818287013a297c1168077164a12fc141802d0d3e0f04581831f0d6a11d40e381b10872186421d81990d0a07741b18ac5017e1c6411d804d15de0b5c08180130d5e07c432582a7009628f409d8b1a83330f04581831f03c6110c0818719158a014402484aa82070b3c16b826315b10276594828705061a7c1e08b03063e1ad423a807f02062b6425681e3013a098c2418709059e066456244ad850600b423a868503ba12b41b18359158912b623a8283005a1a140ee845b06c62b1411d8eff147a082c189436383fe0c4a081c07f050600b41e08b03063e1ad423a81c706c60b5c5898223043a12b422d823b158a1c24340866b0d0a040c0ee816303fa1b62384c4390876123c19c8aee850f2a140b2828714bd1b667328a3c8707297c1c18b248d3f036c06c869e83cb0c4c104820b03fe2b8451e81e516521ad43848025050612a436c4709825e2a1235ac5330a621a7e56c836316250efe06d83cf0a620efa2cdc69f1c050a3e159825b0af216fc14787470b350a3e35a86bf051d0bf67618d9305f91bf638486fc978f0c2c289861c976f06e47684bb5822a2ece0e0813e976311f41924bad88fa0cac008846697570b2c12a4b8d835a0fda4ccc15f13312e2e11d86588a4b149430e4b878c7616042d64b85806a2b925c1c2091ef12e060e58b7d846609422b2c2830ac90ee621884330a620ee21fac3f907e92dde2b385690899126618485830c390016044800480c7018c24c4b758b0216ba5b6c00f1f252dae70081f896cb3afc0c44b63827604cc257449989320cf25afc2df1e711c0e3b0826880e701ac03946d988ea))) (q (ReplayFast.packedGroup 6 0x2c72f41738a2a10ec1858172831b15ec363418b8a5214920b8cc4b044e35820b7c4eb09da2d5a0a7c691133104fe11b85ff181103ee04a864481f32fb46108279182102e61418c6e813b171c337401b999a08ac673401784563492008c01b002e1164008839d065901ce159818c809b18bc290401b96fa007200bc0730036005c02680f9013a3abc3c3409d837a007404e80b9012a3c2427b87150d923cdc76d87f30fbe17243f5409d813a0b1a07cc0f900390136039801b002e007402680f98f721f943c4809513ca06d478487ff0cc6053471e816e809b005c00e8073016a006c0de804d0f0a0bb43c5839f0e2a13dc51780d2809b06f400e804d01720254784866309ee38f438a8f3701f21f8432982a50b6e05c207cc9e505da200205cc7ab13ca1eda026c1bd085e007405a8303029a02743d587af0eca0bb428187bd0f4e3cdc3128f4b0b7a28b437d870f0cea19ec25986830ab6013204ec1bd003a02541e68f0880e7006c00b801d06061d9c3ba87630ef21dc40dc84350172140c4f28777029a1dac09f82ed0ef61db479b86251e9616f451686fb0e1e19d433d84dd09a21a0c026c551039e0d4407d80f9091a013200dc01b002e00743b387750ef21dac0dc814b04260d4c35486a70e2e1b0460485f90889006e00b801d00361fe43dc8789042606d404a8353139a3c2200dc0170ede01cc00d878c80e706f400e82130ca60d4c04a86a90cce28bc3ab4017803a1dcc17582f1002e1dec3de87e70ffa201410981bd06a61aa43338a290ead005e3b982eb003a062c00b87f90f721f943ea821306a61a9c36082d104b601cc3ee401785d6005c00d8796802f18940de801d016a005c22f85bf013a1ebc3e98213067a0a3c3fb8445087a1c4c38787150dfe1a9435f84f7046e08d416a82d101a2034c300819302a2053c0118049039a0f7a147c1d503a20aac3ec828f07ea1fea04ec5bf0c4a10bc00e830303aa0744281877f0d521c741a98213013a1ed415587a916b21e3204ec46508b2118c22f85770af61d0c04e87a88eff18943bec7171ead062e00e87750ef21dac3b886250b7e084c1a986a90d4e1c5c3608c09031611123b7c01b0f3512c603084b08e13025c3ac44c582a60622044c089098a0882375c0c1003d19d60a681b903c9193e17280630d55182e30b860b0b5d12462488b348b6f03f43f141cf83aa073c0e882830c9d006e00e8233049e16dc00d87a7056219d423281d508b2074418b877f1a56096c13c87ab1a6e0bb42b845db8aba176a33ac01d03d216de00d81d503a21ea43be8ea489cb0c5c127401b803a08cc0ea81cf003607440e980110e121df4752824f09ca07a42db867505d602a4375876d0f0202545f38bfb04523002375c1d90efd19d63e781d90dd516de00b8011059e1bac037867489cb007400b80110f9a07642db87d7042601bc27245b7803a1dbc05a801b0022279417587db01521e0c2db81b5012a05340328eed02dd1dfe00e81cf03a207a41588cbc8d772f9c35d8cc88efb0c5c3b9c01d0ed308cc1274709803a08cc2b046eb803a07a40e781d103a632f465c82b1054913960e781d103a6139465c45b7839e074455a867503a61e942db820117ce1aee1158cb881b303642998ad689cb073c0e98ccf0402139233ac1cf03a2074c55a82290cea07f41038a708ceb07440e98b8903f62dea2dbc1cf03a629aa2d4cbfd03fe30720d5c1a9035515e60dc87088a7f15e448741198c7a046217ec1bf05f913662378b82878702dc35d438f89b229ca12ec2c5071d056e0ad83c2817708cc00e80ba839b073412e40c98a7e032226cc20714f50b1e75787ac854b00743e782130f4d04fe75787728267026426c873c82171b2c187409d83aa074416382a480e707540e885b6803b007404e80730ff204cc3f68779016e1ee43ce843503aa074418b813f05e20bb43c487d50fca02540a581b505fe1dfc33a87dd02160a8a09fc07302661fb418b801d013a1fe43bc80b70f721e74126880309fe07540e8880513d21e241758ea50fca1f543bf87dc8267007404e80730ff2005c0e781d100221de43ce80b7037604cc04680d109ee01bc3648a7f055a0c3a099c13f00e607443ce8133002e073c0e9801100de295209fc07303a21bac3ce852b002e073c008806f150d04ce3dc807380e61da40de877d1d2e1e62039c7950f8607540e781d115f629fc15684f50fa21dcc09f81330b5201ca09fc7c3039e074457d8a7f055a13d43b981bd003a02743f4813f0fde18bc76184ff1df21c5452f8ed48f432b4456947958f8607540e887a30f321e8427a82ad056e3a943ca47a38f86007404e81cf03a22bec53f82ad09ea1dcc3f487f10f3f06f43158efa8efb1e3400e824d0ed21e7c3be87a287eb04541fa413f83a2074c00e850b049606b40cf87ad0a561e640e7801b00222bec543813f1c9a29523e1c7c300391df6178895b0ef91e8e3c68f2b0f451f0e12687c28f8b317c1398ce68f8702741d347c196b60bca3dfcd351b6207fc67a47a5839e074c03c469f8d3e2a34599478f835a092a04ec0c30a2a027237ec57b0df900763e4878f003a3a5c3e2478f803a1f140df87c8803b07540e8801d0b6e1f0200ec3170f1e00743e187a50f7e1dfe12d81d5039e0ac40ec8cda8bc30fe42f045dd8c46177200ec2ed0f96) (q (ReplayFast.packedGroup 6 0x205c19888e494cf23c446e82b311b5297e18d82df079929560cf8e228cdf23cc33788e68fc3050c76087a88fb31f643f0894e88770bcc17d821b087528c64b082b112a9258e15f82b112c512de28a81b101862bda24ac37d1de50aa63558339096e125415449e98136026440349e58a2a27a23e4c581067d0cf61ce833c8f531f243d4820913c928be5348b7093d3030c125420193d22ae4106820117fd28a6125824e839308ec0e4401797f2005c66c49e9983a2ce41028bfc93cb081c5df49cd849609424cac23f1329271e2c281e904b634aa4e2c1770b3d270631e82569227160406f490f8c7a2002402c90b10073abc47f48018c76095a3ffc0eb04d91eae61d87ab1be51ff63178623143d1e5e0c0817b036505fe0bf817903650d5e30b879681d703ac1ab47fb990e33cc13b8d668ff323fc27a890a8f6f284c2a080ef81de03ac3db82688fef032c2548b0c8fe718d42d747d78c721f5a3f8c5e70ec11e0624c86828987130c260874486130c243c047df8b123bfa3b0c6110c0e16b22a6c6170c26153422645db8ec20f322e5c6250bb5156e0e0855a880b15243ef415b8b96056a1b2c40506ee11541b2801908ae0f2a231c1e708c51fbe24b83cc81b70f3c06d47ed8c523b1a03ac22d00e91fae0e08b30898f004426347e9801e13ca2d8ca311bed10ee21d84390b610d5e07781b282bb00640ae83568fcf18ec2d747e597e20dac68344c79d4e131a03bc36b00ed1f8e75383cc8fc30afc3ec89708fbf0b6c13447dd8b3e368a3edc40708491f6615d82c101951f5e2e383cc8fab13d44c647d3953e297c6a181fd1a291f4624c877f0f9f137424347cd91c23abc47647cb8c8a188475247c18f820bea3e4ccef1b4a082c5d047c78b160fea2c6c1e703e6118e145846287bf116c230858d07bd077e18f81de88131024212411792ea3abc4b4408b834a022c08b47c3974636ac1058cf08f7b3abc50647b983f635222d4c5a917d91ede18381b2856f244c15b47b5845208b460647af810e1b023d6cb3916d208b45d347ab845a34521f4cbf50456335a012c02507d206ca294c72b16ea14a22b7c9c11d5e27221fbc1130612162c7a6856f079a03c41fb47a99a2a08345b8441183e607c42298f6a87ef06941fb8411079510de4938eaf12390ade15b80cb058210da3d3cab10f4e08ac56547a797da08a460247199b4e1c6467747a5822a16323d1c76710a9190e0438642898f131c23345cf810e088a2e6c2e90b9a173a3cec4d71e951e6e2e682e88f2f18443cb45ab8b5605923cccb570b5907e639385af0b0607e216fc4c305bd1e5e26387668cdb174433647959d260ba23c6ce4501fd0b7e16f821e8a87150c1e4478b812a22d2277c63d09dd1e26012833e8f0f006406247858b3e07c23c1c4630a491db62f4876c878b1ae41e247818ece0f323bfc61105b60a9a3bdc05b03ed1de667b8cdb04f6314a205c2ed1c2639ac006840a8eef11741e44775805e13ca3b1ccf50ec6322239cc63509311cc67098e6b00161cc2341c46303ed127624e86830e72346236ec6dd16811dce21c860a8b9f173c2334771838a139a3b7c2230ec3116c3b044d18a8613441e4476d8bde0f323b5c1c103111d9e2c4858708cd0c2e119801d0616086416e8e0903651d96111846104dd1d8e13b8d688ec311842c647458b42169c1e644f1838213c23a1c2dd05e516ae16e81b28157168c2d583cc80c30184055473d824204b40d9473188a607da395c6110c0e16ba36dc0dd0db61092302c03b06fe1812381c1c10de110ee5ab843a8df714c423343e987d20cea03dc135024601ea363c135024606ca360c125026e06ca30dcbf50b2a2fe2058c0b10bed183e46e88e511d2019c46c409f8056027a2d8c61b0c1e16c2353c4dd04d50fc61f886a71856089c6aa46a7845208b460346638cc620ba196c5c702c101de03b832c8d270b2c31e85b08d07127414182771b09187617980dd05f50fc65f78d03045633420baccd517e608ac68e40ab87e23c9201bc037023a04a403d861d015605d402a466f8b1e151c6f8466392ae14fc4a5465b833e271a322c309022606ca30fc2d70e891876008807b006e3b1405545f58176092a2dbc23b0111167e02f805b036514f604381b289df160c3494477816e13fc747418b88ee3e2c143853b0a7a062c27744b1938a0bb44dc42b7922623ec06582b711fd009601284b089230094248418b804a062a2c9c0250b3d16160128702893f009424f44f1804a13c2255c02509550d8601283608af7009430f40d5804a0352051c0250145059601281648aef00945e343c7804a0f1a2b7c0250b09113e012844e8ab70094590407b804a01ea2a1c0250a8514c60128b5c8a53009459b4525804a2daa279c0251d991266012849889cf009427344ed804a38d2242c0250909037601280dc89bb00943b044d1804a3d1a246c0251e4d01560128054849300941244465804a1caa231c0251d11116601285928877009473043df804a353a071c02501c50f36012861c836700940d943bd838206740a043b78bea0e042794025804a10ec1a8c37b07410cb672a802b0cb50c0e4a784f512ad0b4629883b6858f11742b742a586f601c2147c03f021108de1de8188846b13fc31787310719073e05b84ff09ae1cf20e6c02f1f0601ba0c9c327064a) (ReplayFast.packedGroup 6 0x142444b80b70a16222c0de84f90c4a28b43fa832f07ea226a401c62f1d5a1fb22ccc4a710e1155e438888d057e18ac40481bd088a200c45084a50b32155c44c48038c5606f4222871509ee19561268871111602d477544d589aa3b8440446298c5218bc32a4629927618a449e47f796be25423efcbd317c608a45e746bd837a3d721a4c90b103601941a488f5016a1f7a1a4c8031216206c0de88fb00ca24343178e6709961c4c387871512061bfc38384f70692033c0d883a906b624243fb87f9056e0fd448386bd12091fde1a688db012a21d41758f0511f90d2638d86cd0e261bfc36a88fb00ca0cbc1a488b70fee241c25683f9123e18f416585b4923f2434485881b037a3b8c47f48039216093440148558cca033a3efc1bd01a613dc38a843e8e0b00ac701468b801e005403740c580a6031203ec70500fa36fa07ac1a701e919c63008670817f02fc34547d5913e3abc449469d894628dc34e83448f971f544b847058912123c6a146fb85e2093a2e7c11f02ee06ca151c2a30fbe21522a9c5cf0495152e239854b0a71130e23e85a709861bea248c491067d0aee38285531221040608082bb056227c219dc33b1efe0ce235dc7a707d2080c10486ba8f8724b4757891e8bb30dfc4ea45478a8e17644ae47b582be3a0a3b2c93b1d5e2482292c1e705162bcc7498524841b08343e145d18d560c741fd441b85760ac44af42c788a60b1a171c5d11ebe28c420d4087810e03ac17187648a8b0b147528f010a8a1f2a3c7c2811ee51d2607f824b13ca283a2ebce9b05f50fc62eb8abe80f30fa403c834307e111b62368d2108e2348a236c46f08da11ac69246a7938a1d243538d148e9328bc13c8b95068635c2353c2791b050fa652886a707d1013e23c804e8d4f1ed452845d79a3607ec6a245998e261c543a48723168e166228cc5190bad03d60d680f50dd507be293826882a708a460740a988b607bc7ac82230f1d007e008801f02a602a2134c2690d4d1ba621283ff08560f8c3744847908e13d442848d7947a2dba3f7c09511ad162624e87f88aef16242bb42258a5608923ebc43916ae15da2e9c1f3152e174c3f7420d841a2f141048b7282a7054c07a41cf8c46073a03bc22d00ed130618287d6848f13041234529959a14a206cc27b01b11ebe04187ae8ecf1d9c0454ab197be31141e78c32955302544594951932a0f32045c08b054d0bf6449889f11420bf440448e3812e238a0d5c515018606aa3ddc09512a11bbe04c880a848f091c377444988ba161c3dd4393837a11221b0c39306c10b4e6138c4106862d0a0a2c2d302892a7e0758266953300d40228bb916de07fc5bf4a938e121b2a545c75503622a2a3c1c405136e1e0a547c62103112a366528df1079e37824e2cadd17851fa64db87e904cd1e1e0be817700a903c6078801e85330a6416d83cc84d30c1c133414f829e09a2273c74109ce1e1c08441f183ce07c414589c50e810a5e14b829903570b9c0d581b2951719640f88a9700b60e6a375c0bd0dd5056e0ad826685cf06cc17387fe84ab1f6412a4a8787e638ac16640ef81de09aa3ecc9e50eaa06c215ec7d905790cb60f984630b920cb2542c45308b6117424387a2865b079c14581f303e21e142318013002a0cb2106c207041a346a53dc1771d2529d605d824e94e70704521487990f2025c40f4a71905a2074159881a94d720e404b889e94d3218c04a88c681f706f407d4a67955e1cf22bcc1950af129560e28a4294630dc421642bd91c223c415e88da92c7093415b453d810614f215cca6712c6032c15c894a814f28c447340a5814e02947044a478cda02244cc49e9867e1e24009816086c30f941b046fd91ba237c47388eb0dfa23a23e4c57f0f911dce28280dc8a0f179c2c945058022141428387728f2f1e5c216482193d221ec04a88209483207c27a8828922b20d427a8838811706b404547e18132026c4098eaf10191dc62e482f28e33224c04b8834815b02040564687974e34d41028db08cdf2ea41418b528caf195c13f827516cd195e5cc827116f1176e005833e85873afc0a141dd85861a1c0ee438588c61f72154ca411839068603182a8809301240d082568093050c53981071c3e01220d0c52b0093012412b838505e2050c76081a10fc2060c0c285db0b66110431e860d8a620f022edc56d14e219bc478443b922a247c1578904870b0124539825686ab145457581b0828f135c30640df92b620b2024c14300920e7475f406180c20e6a024ca6b0fc2050c02485b3088239f431d80df028e12642c08a690092050c2d98355020e3c1a1aac04901be15fc22085b300220d54127865708750d562d981a114aa050c1268771001a088410e82ed050d012653581a114aa1f840a18e7306aa381c3818ec1009208bc47688f1102e239c46e88e911b606f41598557070901260a18ec10fc229540d08e730e06381c53581c90bb6093c15b82330e322e846d28cef1a5e369c2358027091601242cd45db849a18fc17582df043e13a42ed435582863b04539835514d61f8411787cc86ab050c7608a73049e08ec53587e106aa3a9452382b70e31291e47688f111c2291c46e4a69845e29a2539c1c50342050c52a828f81c60a3a538cdef1a2608b461c4a6b828606be0c1837f015d06860d081af028929a647688dd11d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4e0838105017a055c18381c10022063400981cb052e01fc2c189b10b6901fe1838157038202f40828107031a01fc0ae41cb817a01220aec5b31cfa39e40ae407f83820c1c0ab80bd020a041c0c6818500fe020c2788048831b00442468a4e817b072c00880bd020a055c183873d020e1bac1d040bd8396055c18383a1017a217c05140bd83820c1c0ab83f903960ea41d081ed0c7614240fc86c1018602f41ca8e4f03121b6c2bf858305de1b6c308842b1d320e0c0ab8011042a06342e6421588aa115c11082ef084a053c33641f983820c1c0ab83f903960ea41d081ed0c760bac284865b073607e45d883250c961154177824f031a16420fcce870222072c1d481c115e607dc31d857f0e4e1dcc0f141ed8f12114c19241d185d6095a0e5c157060e0bac0e58105020e29d439e41cb86f606a60ab81c1034b17640c4418d85ae06140ab8307084a0e840c68a4703da150a0cfc94f1d5e255a0c6c0c304761b0474e8a7f095e0022077c2cb063a3ad412e805703f21504345826c818f06940d485aa81272ea413c8b8e8123137407740698be61fca004c90b1202206c0de843f0e221c8438986f90dfe1b540e08905033e032c03483ab07e6241c1d683af1212147c4888093012200242a788b7068e0f5c47d806501ee0b2457940938ab2136c2ef4069833e032c482881b037a10fc38986f90dfe07041e883d30a9e03dc0348093120e160408a83f902821a4c15687f881270f640c68e991d6a23ea034c905103606f421f87130df20f442a7819f01961bfc1f98907031a01a2048c19f0196206c0de843f0e261bfc1d583f3120e002445b806991f60b242c187e707510026482819f01960eac1f989070762240440d81bd087e1c4437287130daa1e4c3c883350666072c04880090126110c1a58725018d002640d8901012224141d583f3120e0ec448881bd0f261e4403480090cfe16ec2678d9683972444480836d09be236a0cfc19f120a072c2ca82bb05e21fe20e5c905103606f421f87130df201c41e8419f920a206c48581bd087e1c3c38387130df21b540cf834b068a019419781cb00e2163c0e083d11bc60aec1fd8ebf07523d3452182cd049a1bea0e5c90507560f4415d84211212100417788fc833f0c9c0388ebf064a27540078de508ae103c1e541358b7e18942b98676825f18b4160859c80bf39f42208780800f08ec003824f00b6017c18c85aa81e3067c0d68140806f006400682190be9007e1f183c880033a7467480011a5a007c0ff8d8c803f00dc00f407b86fe395a01bc07b006e395c5cc407b86f6362201bce9d19d201ec01b86851c421a2472380f11b1e11cc0238d7d06c635d41a18d8c81e314ac2a940379b1a00dc03dce9d19d201ec60a8227045a35346c7804f86fa14ac027407b9d3a33a43028d4d045211446c740379d3a33a42378adb0a6e1c1434a8b99182a31f41bf8036800336342cc823b1a9a3a746748001044e007e2ec8c1480033a7467480011732166411d8d4d046614dc342869b039635f41a183631ae9000674e8ce908de166411d8d4d048208cc56d828d0452171c00f8c15042a000434d86850e5214e42538f84803f015c0e8802f025e048c09a807b003e03c40d945c7851a015c2cc823b1a9a08cc2e3428d80ae3a746748599047635346c782251ad608240378d6b1d3a33a40178031182a31f4113828c8b8f35ac0378e9d19d200bc0188c1518fa09f438545999b1a074432c8d7506862e6477f8f1108a6116c3d1813b1b09156e2c187f28aaf04c42d94553876e362221dc6ab0cb20b92080c10108751316008800f002a2db42624503864a0c9c22985da8163116c22a8f210161111e2238552821b140c08645538c860622282ce7f04a513861b78ebe89ab1cac2fb424796be091c1e643f5905e01ac46d4061835a01821f8cc1b188a09fc5f94169836a02540b4438d957e2b241f84321837a245a17ec1a702ae154a14bc11d0ab503be14b80ee85a30c841684139829a3b22079c89f0faa20240de80f3114a1d4438a84f70272195445040f38272228440481bd07ea21c417e80f31126093444580b5071a228c260c3b50e2a13dc775438d8c6e12642f384ee81e70bf44388eb309ea1c3c160870701e6228a17ec88f10e204e44508809111a0ac427a889305fa14fc45142fd838a0c14438888f111a0ac431b83f505960934176888b065a271c448413985fa228c40481bd1cce1c6c36688710272155c44942fd901206f4733871b0d9a1c3c383851709c2223c1c6889315660bf21c6c809037a399c38786bf0e0e1c6c36684e1111e1c4c35b83f5071a0bb444688911ac6227426085811136261c1588870871b20240de8e670e1e1c1c38d86cd09c2223c38887210e261bfc45285990b02226c0c683ab05f2135444a86e71012223428285bd113a26641a6835b071a225a2ccc8a50c7a0c1440481bd1cce1c4439083f5079a16e444685058b962262270c62f07ea044c16480f309c218f424c877f05f113864048af5112503ce75a83f50e7217242e3889911222274079872f07e6226a1fac3f50a4e22821fac3f5114613e451b873b0e2e2024761889e87eb227c40484f907ea22842cc829287eb0fd445284e10c66224c165850489c320242848897016e142c44581bd09f2185c3fa84e111360cbc38f43f59012) (ReplayFast.packedGroup 6 0x1fa43a98cda839b0d6c0d8418b84fe001a081c5d900f103be07789b30fe503be4d98aaf0906141c00885690ace39fc128405b81de0a6c081805a81df016c07781038be20aea077caaf031613ba02dc31d00b618f408180ef0932118c0f082431dfe09743a08a7681df071431e8113063a3ad42a481cd048203ba0f0caaf038a18f418e82c90932118c1218eff14f60e12081caaf00b6071431e8113063a3ad416482d90efe06cc231818e80b7040c089831d1d6a0b242c1805b002609943bf82fb0e720aec008856916ee07841d3405b955e044c18e8eb505920bd417986350846070414581a700b608dc309828d089e1a2c5794237955e18d42c180110932118c12485f70392143424f823685172abc31a87ff039a1d2a081caaf02260c7475a82c90576150431081030b4a0a2c0e28645048203bc3bf838481df3ad424380ee85173ad42a0828b0592160c00982fb0ee6095a081c2c90b06120c081829a85170bd4179826d090e17cc14542bb8592156c277829b85f60a5e00982f4851b2abc3e8428b83821312125ca39094619c203fc03b00fd091e1d9868484332abc11d82df049e0c6418d80c7070904be254812e842f2abc36041d189d20742103c44b09ae188c71642058e6614720e9c07d04320d8c6e18db901b30d94563409180fa0da40388325186a0d94620407d89920da410b831f09660dac12381d7040a092c14584df07d2098c5f08e57168a2984239807d183a09f410389110bde01c41938325186a0034007845707921fdc1f2804880fb074c530807d189238542f98e6d001a078c4ca84c280fb098c5f08a61050601c41938325012230d4006800f08aa115c2f7861f0792088c11087f718260b3c11d83ed07ca01f406c428b842e0dac1258205048e0a2c1318be085170da461d8ac71cae38c419380710742114c22b8b451892002c0078c3507160f2429a83d907c61a1461481b10da2012c19b848f1b462ffa125c369030e081610b836b040a3102123c369048e0d9c68d4247842e0dac10284e317e908661b48070842f375c58283691ba62b1c193807107420ea422b800f1b9e14241e483cb07ca101c29683cc842b149c1d4420586d22752063c1a7018d07e6061835483db07142a241cd8c2a07320c7c05b031d018630b806083c300440f3828b0c6e1f8a0dfc1bf072501060208a9881171d3c04541d1860a297a0e6c54905cd072e22f8a84839310e45a7417f8372026c3628e6682b700fc705414f904203cc471881680eb2d8c353404d81a619a4026404f92f2135c50c40078396001c5b0804f19420dbc72b404f800e2d8474e8c61157632dc02785390d12391c3428e21045a32d4237815a809f001c5b08e9d18c232d40ff829518cd010e23786e31c421a3c3948427094e3942003c007196e11e45638cb0800f001c5f28cb51d3a3184116846b0a6e1a143448e211c8e0d0c0e48c96800f32d40f08c610076001c03f860508a232846368cb7045214dc342869b1701001e65a800718da3a74630804316c2013c1a18b8b192d001e0218b61196a01d45f2837f03c231840278343192e001c32c40758a5632dc65a84b502fe08ac03a852b196e010c5b085170e1a0d0c1b5814f192d05fe65a804316c2082c03ace9d18c1010e55d835f1d3a318465a826100ae319c0ff8059192e1224021846f0a2e32dc03d8be5005601d4116859b096a12cc1198c6d011232820a7c3631941001e65a80af039a090454a817f16c2053c00381d0829f082c1a18c970eaa053c46d41d18a5632da003ca950452001c63640ad86e206c2017c02f0159013e02781cb8bb22f92027cc67009e158c0138205084e1a2472386851c4211bc24a8cb703930d8c650815b808e0dec658404f82b62f941168227196e013c636415b82b6114465b415b84521814636414f85360a7c645812384e2000205ec42d08520ddc348814f1332056a048c32500e2395c4ea812301220b4c1d080bd06ca03366118b3f068630d205ec1b11336279c42b80b5017a03320aec631081a0e6c3088b8c824702441928453064e002c19f81931d7e01c472b89d5021e10b41ff8bb507c6295c1cc8702821f30cc1f18c38817b01ac488409190ae273c04c895c81030dac64c405d81fe279402e874880ff02041bc40378a9a0e6a009c0bd060e004c22085b303a218ec177860c802702f40ab8037024615ec009807f0ec20ba411e84e480ff004c05e8037024615ec1778157060e16842d3807f01220ba43cd85b9060e16842d380910a9e1d4c059806505960ab41d2822f021e263c4b98a4b107d043e10b896d0d7a20d2048c083048d01fe01b81c102ae0c1c3ba4013817a0b2c008801308c2115c2a088010f31004e01b80bd0382004c323868b04d500de17780bd00262ecc08781111e060b2c0e0864702ae01fc509803705d2184c0f181f7145100de03f80bd0382004c3238bb302220b2c18381e303ee093c11f803716be1d1203fc2cb04ae02f43b08e9d00fe004c0e0864702ae0c1c31d84850fa501fe74e80bd00263c0c16581c1060e0574188807f1002024203fc0bd02ba1d8400981c10c8e055c17481c900fd057605e80130382191c5d9810f14260bbc03f81e30c9101fe4d982cb017a004c781824f0a16092c01b82ad0b1218ec18385a10fed004e0098107020a047c2bd80bb09c9)) (q (ReplayFast.packedGroup 6 0x1ac4074381816a0934453435786ae230a1acc48b08f10d5e75788c68683066c3ad4337958636ca194c20319950c2617581ca857b07140898328856b1c3c38a86bf09ee1c0416a40ad875202b41d342af93163abc4b742a590aa0ed2129c05b03ed09262938264843f18442c083e4843b014c1cd41d58fca345a0c5c27d031500661248305003200bc075418d896e09420bec211099208a40ba40b18be21504058817d04d902c6058817d801e3c1a058c2ed08fa15040ea80b10a0a02c42a0826b05da0b5c23e86210be617b42f381d50932087c184872d05420d5c713836f06b2143c12940b18a8209ac23e85f30bda179c0ea8ea7093202c4184402f847a087200ec5f10ace15a400e802e810b0044753402f805e0a942f985e7068e15a410f83bd02fa05dc0828107031a00445ab8085023e06ca017c2f1005e095a152c5e70ace15a418f801d8df608cc00e8e7e849308fc274411f823e04740908048803f007c28c4247803e1c7210fc5ed0885064615e819100b6106c47082af11b9065e12483848323236c4a782bd056a016c4a540a19b5e33c413c8d6480a31cac1bc402f8022159c2b48ea70142179c2b480110ace3a9c18f863b00223a9c132857f0a5618142638375005e012200fc0510682007a0adca6b12e9027e296826480a301440ad836906de0df400f8e311d3a2c04553809f1645056e5d8801e8143179c1a3409f886a11fc71087290dc61a3c32f86030322065c2fe8473045a14e404f8e8f1ca1014652e8e31003f10c4028801f0bb202845248a5d06f6138c72b8a4d14c628942b286850dda0d0c5298327064a002c229833f077e29641f18a5a8143007c2ec8ebf06f6297200fc0a1003e0dec1b78b00803f007c050838100a2056c75f8a8300a20e040508367003e056c1d5821f05060f3a0adc0d9064a395c1938b0708ae28cc00783c906860cdc1f18246803f028400f838100a2056c57e83b90dea1a3c580837b1d7e0d9c53c808f1541056e1b783631cae01c458a84831469028600f805107020dac21a847f0dbe19341dc842f01420dec50640a19622028474e8aa6814310d423f86e30d1e197c1b5802b045a023c7148a8302c6056a00fc01f1632007c1c080510142091e21a8e9d06f63afc06c8aa515022bfc123808e81430dec0388b0e803f0e040288e9d054a17542ae83cf06f62b1c1938e5700e2115c00780a108b61a1472a8aa3003e10ca22dce57086a388423f8a3315fa2c1c1a187db0dd20cda050c36301b22b9c58a834301410f3e21a8aa71caa1a14710847f08b50a9674e8051070211c421a82a5079e2a9c1168e1908b72c041b783631cae2bb458f834314750f3e74e837b158e03641938e5708ae003c1e483e3079e10ce5558a9d068628aa1e7c471086a08b470c8b0708662b8a152c38100a211c474e845b086a0a941e78b1115460dec11683271cae2c5470c80a115fa0d8c241c34315cd0a9654182a514f9116e21a826309c22a9c580822d1c3110ce1a18a328703125458e8b23092a0dec56383271cae01c422b8b2b001e28fc58b83c907c60d0c578433795c60364576421f95422a9c06c8aa283ff08b429b40a1808a28d2028c051165e02841c08b26814301447798b2e80a3014474e8aac80a301442ec8a6480a32cb41168051086a14dc3428e21068611fc57c836316150146522807b14ca00ac1168473165a087c585836315f2014414a8ace80a3122421a843303fe014470180a1066d087e596807b14ca10d423f86e30d1e0a5429c81ff159d074610f81d102ca116c23081130f4911e62ca8f0d09b111be76c8bb288a31dbc1f9433188a20cc416589a1055a13d44d4433193520cc475789a08663210c228846f13520fe44d3863d038a252402d8251133a0cc44d2850908f2210c17582ed115226bc07dc0950af203ea23cc99d11ee265c158894903b2210c035899f063a096c0f08b8e88df1144232c04908bf0c042d94451908611444d280b7135a26a442181bd098223da097c1bb025d11464d68843135206f422889ab11ee092c15f899688a30e744d48843135a18ac7ab871509ee268c47b884300d61b644a4433386660d52227c5551b65110e2f3826488831dc42fb42778fbe08ac1168c4e81731de405c800704ee000205cc279017110e61ff8b5e885710842d44427884e07ec1048d46884310840fd820917fd109e6908203199110865fa820317cd103655786c6831b2abc0c64401955e1e1a1ffcaaf0a79017e557805e87e72abc3fb43ed955e1e0a1f2caaf09210f6655785ce810f2abc043428f955e0a3a1e9caaf153d0a665578298879b2abc3ee41ab955e06aa1e5caaf0ba50d865578360878f2abc3cb43b1955e139a1d7caaf0f9d0e96557850687272abc4f44385955e0e121c1caaf0a8503ae55780ea86f32abc3c04377955e1eba1b6caaf0b550096557802486cb2abc3b6435f955e1e221aacaaf0d050d1e557874481572abc0554335955e1e12199caaf0b3d0c7e5578592863b2abc2c24311955e12aa06acaaf01a9028e55780a282cb2abc0b241eb955e07aa183caaf078d0c16557844e85d32abc29842e7955e13ca16fcaaf0de10b3e55784ec81932abc06442bb955e1372146caaf09190156557805485172abc23240e3955e038a132caaf079906ce55781b2846f2abc26841e1955e) (q (ReplayFast.packedGroup 6 0x256208fc98b1e6e1c4c37c898112b203f42ae83d6821b1d7445e40b9876604d41b040018172000413f8208820f201c439888110ee043443e40dd91da29b408380f311da06e440b811f083a053c47380dd0da603440ca80b50e6e2364317824d11dd047e08380f311da23cc79b87130df2236c0b688df11ce0b8c1d583d4820f23b453680f311ce23ac476810701e6239c06e814d0372236c79e8eb10ce6037c38385e1027223a2083c0dd029a17e433d4105873a239206ec0fd11b502ee17980dd05f501be0828107023e04ac2bd80bb05d6093a00dc12300de005c13a801a8257061418a811f038204140838177036602ec0b2812b1d82060c0bac175044e08a41168c0a825704ac1618185066a07c42b683bf1b5d07c6082811f0256041c0e08177036602ec16182f503e20c2400886eb1d820ca219ac105023e04ac08381c102ee06cc05d82c305ea07c418480110dd63b0415c83298bc20b9c53f860e86133ccc78042c3823e041408381c105e2093c05d82c282570c5c0828107049e02ec09541f182ee07040f8830907990c560828107023e07040bb81b30176158206ece9b01b903b60de84c0805b18d4016408381da0f2a017c083005d066e23e872c818f066c0634087834e021a171c15f05c50a8e21387be854318d426a426982260a8a054c513015104ae09583d8810f066c043419384d20a840c9420984ea0a046284203866a336a0fdc33706c608241944007830e001c10482031899001e62e81fb18c50006003800104e602e2004c8ff1036002448889010376189c43a8a9306290f2e1f78777167903e618b87a680df03e4091806f17f10f1e19681f286c71ee469143618f76212209ac135076504fe1dc883d0136205209ac3b9013620ba06fc93d11e204d406f8945111203ec41640df91e204fc4a0813501be2222109c2ad009104fe4168213125223c409a88891d5e248c38486a90d86093447c80b5027e0bb448d4213905a04d444488f1012a0e744958f1b09ee1b2433080b71db6248c176891b06c60f3a09ac13506c2248a09ac135125223c417582f1123625142df882d029306f477a413591e20f2c4a0882d049a0bac47c891b042604d40468653073a24aa09ac3cb12820f6c17882eb1236032c0e1824d11f223c41098135105a06f44a281490b7e0624760856d1262365c1f8822d1a3d04d64a2841f127224c409a41498b7e23c40a48c09078e1b0a1e5c3cb11e23cac41643db855a0c5c27a8922879f093447c43cb85e225121b0ceaf12790c960dc84d7028e17fc25c420f8e16083a161c17703650a9e72b82c283bf0b3c72b81df086e3afc52a41df8a5a395c29382a7059e077c72b8ebf064e0c941d081430cb6002c007845307360fec1b08f4d03ed0b3e72b82cf17620d9c75f8043064e002c00783cb0c760ea21e5c72b0c1612641d7805114fe24021d7c269095d0b3e5d885b2843f087c2d642a780862e1402442279886089c6ad406f84ea2faa016c5690fad00ae308877f075e0a9a013c68b006201bc20081088047008c014802b004e098c5f9402b804600a401682631685008e011802d005600a41318b72805b1a2c008802900421bac1678177021100a66ff855f005200b40158bde80532fcc0148c5a86c71a9435f813e81430d8c05043c98a16142436743b787960edc1e482271aa10f261e483cb19e10f2623d83c88797270c1e443b7879214ac1db8c1a87933a743d343c78e2e1d421dfc5470c81087602c821c807b00f40a1834105cd00f6019803d02850d761d383a906ba0e6a1dec541016215c21dcc097013203ca1d9c3570dde03ca1c5c1bf036e23121b1c2ad02461a5a072c0e506c62e8471c8ac086d31d041ed436380ca01220e6c3a7039a0ea2049c09316d10cd67c68cec81c3251c4ab882f01c2256213bc19d1d0d07fe13b87df18be089c635419384ca0b6c182410f9b7637a41a18bba8087010c193800b064a064c2298651067e0f9c1d485090732023a021cef3021e010c0388de6821f0f8c28140439cae0d9c0388193064a114c193800b067e0f8c1f3865100860e641cb808f1a19010e5d8836713aa01c40c9838b064a114c193800b067e0f8c0ff83e70ca23afc6ff836307320e5c047810f00863732047c365078d010e116847f06d61b8c3478043011e328a0ffcd111bd630dc5de81ff06c61a141d98dd0824709fc09141df86ce29fa0b3c33502b20f2a026c1bd009901de1fc83c8803f157c00f807b1835007e14a8abb00ca0c04170855f0772395c1b4836f1b5a061c014822d011e1a3432e801f1c52366200fc187011e1a2472386851c4208b4141847503ae00a40b38dab15be34c41c68d99091612cc03b81df08fe39442a5852f0eae146c00f86608773157c74e8cf085c336bc1bd82e11cae2ea2170cdb306f636a41938ac700e2003c22b8da107920f8c1a18d94830f32140c389c31911061e642818709c6314a0c3cc8506f60b840c38bd685c3321c2358c8506f6395c1168b530a6e1a143448e211c8e011c64080d900e2320a0f9c1f3066a0b842c643b5876a062c33743b596d213345a543858bca17ac132413f8296084c09f4381849a02221abc3a906ae21ec1c288c7101e06f41c084450ea217ec464824d01e6229c05a89170cc20bb43528edf117d0e061c2880f0e2a13dc1c080d2870b) (ReplayFast.packedGroup 6 0xb43e140a787ae0f4407e83ad1105014648488751216241c48286af122100de00783a906de0e9c020808f0736184c1fc801100a2012c01b8e9308320c1a047c3f9001e004432d80351d560c0407a8457031d0106020807780de00fc3704071880a17da020c00f008201c432380770d222a3405340778c8e1eda038c07108fa0ef2038c3a906de003c1d383f91d32176402080eb009601dc0388013033a060c16483d280ef38bc209407187520dbc1d3804100e20b2c16480a3157a0952038c04107520e9c025836f027a0e9c03089c10b5d01461d483a700963a4c1fc845306460d7c305835d07d5012e1b783f902763aac30584530736087419f4041874e030406181ad1756098409e400f801e0142004c00f0012008c16480bd0b460b241b289b7014609145d5400f8082003c0d140418c76002401182c903dd00261bd8ebf0046012c008807700123a7402085e901561272020c0230012157c1bd85d91d3a0b2c1568041003a20142b7884707721a7a020c009003a012c011837b0592104411d82cb0bd21f040558e768013008c025837b0012049c2d1808f10be0e82004c04b0046004403b805106f618ec0208ebf00110106193800b043d00260088023009601dc02885d91d3a1d845c3855f0c760dec165832700e2002c0078379070612bc004869f008203346a081fd1a1d033610588d680ef16842d3847d070a0ba414381e308cd01461bd83a880970dec10a402388ca38c44e18e9d070e163c395860b06a2008c2af81a306f6098c563800b001e000c16783a9008611a422b80770a2e18ec087849900a20ebc53f80cd0332074c0858d0f1b3e3504025822d03ba123c2cd830d0ed106660cc8d9119f636f41ac8d3883330d0c2448b6f173e11e45de414388be050a0c7c72b078905f6345807682f3165406f41778946129c06f4169892e063a09ac7c519e9044613e827118f5042e4ea86ad178a03640388bb8817f1c2408540ad8f8e0d92053c02d04ad013e1a68234805b02fc02d82cb038a00b400982f10ffa013c41b897f037a09444b2896112aa096c47380a7094e11dc4bc80c307a6359a027c02d05e2004c05f804f140227f4795885a809f00b417880bf00b6013c4fb89fb1e562162027c02d05e202fc0278933125a3cac412404f805a0bc405f804f13ba213479589d8809f0b2c037801300b6071431e81d90562096c0f081830cb604441e98cdb074e3c7c39885af0f920632016c0bf005a016c165863d102203cc45d88cf0c5e06f443f804f05da22bc46081d905623d8412d86b30d6e0a144c3854f16ea2332027c8cf01e63cac469402d84a200b4027898510d602fc4ad8a1e805b058c16581c50c7a0bb409a83f9005a0ea41d38515074a027407782a10afe02b419f8015072504d61658049060204d2027c04f017e239c192892c809f02fc027886712fe06d426b80951e2d03de11b82e2809f094405f805b0c46175416581c50c7a3cdc19287130e221c543d887b312c220dc35b87210e46255415884a7069e06641fe817709f213ec27e84d3009e39ec061854f0aa22dd433e897d046e1bcc796825904f209ec0c387471d82080a05fc0f7017e05a450540f782f2288a05fc0bf01ee23420bcc0bf11a2043443480fb143902fe43480bf141606ec7738a230c4e2874222871b0d9a3bba05fca1d1dce288c3128869037a05f451089db02f202fc009805b083e27fc22289f914361c3c35f8d6282fb3b9c511862510d23d5c38887211dce288c0bc80bf083e286c2de8e8113b505e60bc8a1d02d2282c7738a2300de0bac4ff810d10d206f42078a1b0ea23d2c38786bf0cee3a740be417982d2282c50e80bf1dce288c3128869037a0704008808d02f202940d980b304bd05a67578a1c81ef28744ed81c510d2043404a82ed13fe052c0cf8a210596016c4fc825b021a053403581d9056205a40f080f70cb60f4c5c7419f90d20a94035814c817f2604178814d13b621a405a8099144602fc11886a30e2e0e7c50e418380de3a1a0bbc5f90bfe14820b7c05907c900b631a8251005a12fc2758311097a16040fc83a2805b00441288635005a16bc0b783a8805b178c016401d803a3b9a02eca89045a2ac200ec06f030614ac00e81770df607046ce8761054204ec17885c30b8a0bbc2ec8a8f088e0fe402e807916c6067a0c1c52b003a05dc37d81c11b3a17142ec85271d8239ac709818908a6002c12982fc82ef05dc293857f06c905de21183a10a4e0d9431a82ef0c22160c2c086fb02f60604199835f096d02d649283a910c201ac3de8a03141a0934198832109ee1c5433086a5037a02d42608a1100b627d40f48f570bf608e20b6c06f0fd505ae0d38e0482cb032c33188da828b07140a2409f8752085404f404d816e13fc026415387e6273209cc139063905360a688871dce250c3b2892f029a221c49d882b037a0bac48c890d0b7e15747ae414d921a20ac0da892f127610fc38a84f70e2238f407e816b11dd04e613383c907a504d6165805b04a218f42d9872b0b5e116425683a7096e030c4f282dd042d047e091811e825709a47884123802e08b40a9403d838a3b0401e411f8abe37e2048c091188d0426073806f0211043612b8981021a03cc4c582eb05e225644b3843d1321043608f8991107606d44c0898b087e1c4471e82af021a)))) (q (q (ReplayFast.packedGroup 6 0xbb4086894d1cce18bc2538403009a052c389870f0e2a2cec0708293065e254c34c86bf09ee1c8c2ff84b705aa033c28e81e7041d042e1d383a906de06c2063c0cd019e1d5c3f0809514d20e7446540858602031c024831704ae042c2b38569010a0c043f883470091042e2b38569010a0e92063c3a50ad2159c0638085074d027e08983088057181c309802a8127195c049405180de11ba01ac0c1006a02a4028817b00de0c5c0e0810b01d211bc32283a101d20fec2c583950732027c203815c8217014406083a10a1210941b28035015201bc18b80e90f8e11ba060c39d06a2014201ac1c100a205ec01a40a9862e0302031c52d04910146087806f062e12540e0810b0182176431b818900a2055403183a10a12120437d82cd015204540b68173144e2a1c75b816a822b042c2ec8317018218dc03183a10a120b3403781c103120fec02183f680c7042c31b839d00de07042ec8189062e030408786fb059a142c240811507f60aac03183f6822b01bc0e0810b0bb2062418b80c10df618dc285849502da0a5451382fc8223125418180cb0ff212a43d5410f80de06a2085c06f062e070417a8157034904060dc81b5107103360db81bf019a0e2a07ac31b01e903f60e282fa81eb090c0c940f1827e0d5c4bb809510c9036e31e85b4805f00bc12086ba81af33341158bea819b06ec409407d80fa37ca008c011028903260088766814b004405240c78022113205ec763022204d204dc13f10420ee404d82c11019017602e8f1f049a01740588317017a11242f381191e2902f602e80bd0c2e0c5c1788637049a0c6419680c7074a244c02480c9001a1e8430740c9873a395a063c05d017a14ec78a40bd8c6e01742f3824880bb14ac18b805d0157003c150405d862e3a740e2824d0a560bb42ec81d100ba03e41f480ab0d76037c2ca8017802e048c0b840ab862e3a740e2824d0a560bb40e885d900ba0fa407c82f10c6e0f1c08980bd027a07fc3c7811e80bb017418b82f11d3a071412682ed0c6e02ac1e3843b07f502f63a081cb1b4502ae31b85d102720594000803f1d7e021e1ce83b080bb0c5c178804906d20c5c2d982ed00923a740e28637057a04e4000800d02c90166089802303050156135800080a7102418f403580aa0982014c1c100520adc31d8013027100a631f82eb0271008e055800d0d16008c02980288047008c00680ab006a004c75a8753032209342f0812b00f601441c686fc806b003402c80aa804700340558023006a016615c8191049a09a201ac0ab001a00d4029c2eb032100d63458029801a02ac133826d0226035c15d863f032100363a980bd0c76395c1ce8053006a01ec14a800d0a560fa402c8029010e09f429380c7024a04dc21c80c904ca0c7c126857d100a04040be800f00ba109a063c03500f614ac3d54059806a01ec29583e91cae0e740378031023a04a406680c9043609341794029806a317403d80bd005214ac1f4863b0b1e014c71b8b5f132a0fcc2be80c700b205f418f8d0f1a46128423680da818f117c05ec053006a01ec14a800d0a56031c092813702621d4c1f4805901d603c46908cc718ba0a2413980bd049a0224064807d073a26d205ec053017903c6295807b006a003414a8053018e04c43a9808704fa03c411682a3069103c6210834881d73394609822d1b15031e06380538ea6014a063c0350d1638dc03d80110a5602f412681c5007a0fa4063828d01e203f205ec2b7001900d63a98295060203d405e8e37006a03ac0068053021502f63458e370a5601bc018812915ca0b9c06382dd02c2093425b80bc821703c41a082b701fb18fc12681c503a2088416f83de806b04dc075800d006a03d474e805305ce258c06340f59d3a03ac180807b052a003429586bb02f2047a075c30100f614ac72b85b3073a049409b80351d3a157c755845502ea03361ff80c91d720c2c11140c987fe03141b640c1803a0a5a05ec2f7074218dc04e408797c208b46594059824a04dc04382d7005e06ca029c2951e02182475280530a560a5403d85d1045d014e16b8e4900330b5c00c400d80f60edc006801f07c2155a006c00d1c6e0e742968053049a07140e880c5018e088416f864507bd014e127823d017a0304321400d801a04dc072400d801a0e8428480e5024a0164029826080b30e6c0d983b70f6a0012006c00d006704c4072400d874202ac2958ae5001a00cc3d3839916be016408a82df02820db432182dd07ce093414582f680b3016429683e48183115475540bd842e0392055c06f003d029e41a8973019e06f43328750814325a44bb875f12e9023e40f8eaf10510186037827680a301bc207404b80de29ca020c26507ce05ba01bc8530f160432016c9b30082003c1d4837d06de00b403783e1006e0fe41ee81311d3a115c39582a10d7208340508050806f0f842d9402d82860ea41b783a70082023c0168301009500b61fc802d01fe003c1d3839700820ea41b7808f1d3a0dfc1be813d1d26067403080830ca229fc20a80370b4a114c195800d02a500de00082a100a100b6020800f074e0ea41b7808f1d3a0fe41bf837d002206c41cd86130a1a14440e480370a9e0c04064813d1d26149420b819d14fe0534028802d014e1bdc37c87070e261ac44428935127e3b2c49b40a787ae029c07e8880805b) (q (ReplayFast.packedGroup 6 0x236c485881b0c563d5c3878805073a0934481804711e9004e0078049003a000c009806f025a01dc01f83dd051e11540d38eb90f820934043401d800a000c78a8f070336117429d8a6f00160cf2009c00f0cb6001474e8a7f01be01242ec852b0002004c159818b0c3600743558f0100b207b402285d6803b0ae45388029012a21da009c00f1d3a0ed40008e930cb60124001852b030e0b841418cf3068633ac1ce837b0a5a00940d0800900e203f2007ce9d000a0ab40018035062e0bec17985c9073a018c2ba80130f9a1f2c48a800f025e25b2009c035062e0bec00280e905e61724031858b00260fec001831705f618dc1ce800501d20bcc2e484e50aee018c2c58339055a17642958111045e07643a1823d081a27ca009c003006a0c5c17d8637073a001407482f30b9213942bb80630b160ce42c3852705320ab42ec852b0ff2004c1178743047a086c2068bad00e9004e00283fa801f13d448a879f12d5001600283171d3a0014126863b001e004c0e2805b078d004e31d8005049a003c02e82eb0386016c0b3400f80060dec004800f14fe000c1bd80130bb20b4c0028003073a09342f0805b0c1e041c04a8823103a209c0338818801f001400187531c6e008c006824d0bc2016c1ce80c50c1e3c4429385e1038a017431d82f901ee003a009c00500ba18ec001839d0a520f0419d873f05d1003e214838c8013000c011803a800b002414d40038006018404084e48007004c295800300fa018474e80890bb2395c002820b062e003c02880430b6239b400e40438a56000c00985d900c23a74044807d062e003c00280510416010c03c82831009010e00985d900c20c5c131801c801f018400780030742149c42f80430735003e0308317002614ac001807d00c2176474e80891cae00141058035001e007600e8c388113176429581d4802701840098317006a002417d4013802600d4030401380c20c5c156801280c3395c0018527054e010c75f806107410206001804303620e82030c65b073500162ec852b0155000e0028e570bb2000c030800303023afc0028e57001e290a001c00506ce395c040800314fe1ea4106804301b210b41938f4d0c6e17a4005835480070e841c8800281030014153800506ce395c022820d0086000a022c00f07f5007643c808f1d5e025c44240039cae000c2ec814f01ba0b4a002c317000a000c01a82ad003a2384054883512da1c64004806b014d007602284f5107200744c740458baa0bea009c0a906ae13d4493886300d60202002c003062e045c0018035062e0ab472b85d90a562a4400284f502b626342548090800b20d44b8871900d612a45a240038006395c74e85d90a560112001c01301263894741800502be0e5478c85b70006028c72b8035104202e40ec8e9d13e5000e72b8e9d03be29fc00140138126389472b8e83000a057c1ca8089055a093404c85b71d3a29fc00988208133395c156804914ce29cc410809b01e20b0405440938112093478c80931cae0ab402485d90b6e0b4c15685d1001e0ada049c089049a024c0548e5701322a6a049c0931cae02662ec85b71d3a1a7a049ce9d0007395c2ec852b008a389474180051e320e541c0815f1482026436e82d3064e2b1c06c80030146305a040c0a9142a249c431862d06260282011c035004501e65ee80811951011e35286e706a626f4108832f020500ee01a803b014a0182022c079008608ba01dc035030500ce3108216803f0084019801e8043008424a8ba68043008474e8b688043031c2ec8b390992075c022802108e62ea40238187076a14d434286891c42391c5d2838f01262e243858233174619641bd8b9b09120b4401d40938992075c02280bf0041011e01f8ba90bb22ce426481d7008a008423981c701262e941c7849b0d0a042405f8b8f171214cc25a870b046619647068b9a808b1eb430289828077011c5cf40218042068c5d1402188e6008401d8e0316721a143448e211c8e031c0228b9f17460dec023c0d9008e2e72063ce31174502fe10c838e8127042404940b59c8a046c2c580b505b6152432781ab087502d6722811b0b1609940cb81f505b20b92055cbaf16820dac5e040a990ba02d40048a09140a02a41ab8f370e2a13dc48e806b0156033a054c0b501520b3a05aca0510ba281c48e806b0a7e0a941d489ef01560d5c01a80588157217404a8968801302ac0048225001e021431a8e9b0b59007600e80cd01560ab418786cb0cce095c75780b5017e221403580c701e502fe18786cb0cce19e405f8759012a2a44757806b0786034c0ca8e6913a20e744e440b59d5e0c3c3658667125a233c1e180bf142e0e7405a40098156168c07780ab044a0074042863507f204ec16480d100123a74038807500860e7419d40ab810a125405541138e261b5403580e1894e0d2a068c0d10c6a1254042801d001e1102068c05d05da038400e849501a222cc42889b9121606d404a810f829601ac73840d1803a021431a80d110a6202c422881b0c5e129c0dc814b0a02111414888490e1e1c542ff809d0d7e1c8c16a884f0a3a08ac7a740d1803a06f406888ab10ea22d40358e67094e1c5414984f70e4617fc067851d04560ad2068c1bd012a10fc38a84f7019e034403581950d420532070c01d12ae20bc07983f511b606e4757894f00ba) (ReplayFast.packedGroup 6 0x163c0078011044601bc0e08051000e0c6c00680190ad60002008c00f05d6001a007c37716be08fc11e80070d160c6c10b804105ba01140b04005800e0c640168007062e002c004800505e201bc175804b0ea638dc345803513ca12dc111861908c209bc2b58028800b002406f800b0022004c0078a7f006a279401c80050401004e06f849500161d4c71b82a31cca10ac002c01309ae0012008c1c5092a002c31c82ed00221d4c013807b1c6e1a2c35d802f16be027c01a823f08a20b7c25b8041068100460088a7e802f279401a4011806a102c4f2400f892a002c55b86868017001c006800b043212542ec831706360c640078731003e07fc13982810022005c1f682410f6d003e005800f0ea60972007c319062e00340058219092a176400f81ff04e60a0400880170a820a7c310800f0365004603380d70179002e00383170016004401880488023002c003831704321764011802500360b1c01980108037176410c8007092a3b0400f8317001a042400d40339e42042423e80c8804b0c6c18b8e7d08c60174008c3171d1a0042005c00b0046016c019400b800e0c642ec8023062e0864005803f0212022c0b480d48017001c18c8731004a1dec0fb800b01a900960038219092a124c163802480672a2c01a402980020032011ce9d0b6e008c1b9837506e205d2012c1af062e0c6c00f800d004a039c00d40238052008c01980af00a215b2019c0231e3e00a424a85b71cda05d2014c007121e00a418b804900ae017a014ce9d004602140048243092a16dc029807f02e9008e74e85d9000e16dc011849506360c6400482430482038c012c01f055a00340c9801a804716dc24a801f002e07fc140800c803f03e40034015863600340c98000801f0904004400d801a236c00f800f105e3b0c38986d507ea0382007c047001b007c0068015064a003c4ad8856801f001c18d8495001e0094011802910920d6c031809d083a066c0364029800e0bb40118845002a00340bf801e804b003c00382ed003e0054317800d12b60c6c18c8317108a213c0a585c11d4219d4387834d0d7e302433b8841042206c44f287d9016a03fa007c015001a007c01284ff12b6206c1a784a5001d00964ad884a8047007c006895b002b00340b180370046001c00f80fb071200540a582ed0051003e06880ca801b001c18c801f004a013c011803305e20bac00a80290b7e05240078009018600340ac841f06b63bf40d9808303610036004804f0046007c003831700660bc400a82eb005200940068151073e1c3c35f87071eb619dc4f6825904220d344f287d90f1a06c2027c00700c2013c40582f110ad013e030800700e20bc4488801f009e01a2038c04f003e21d4034c1131ccd018600f8f2b009e007c26b800710160bac42285bf1b2d013e003801f037a008c40582f105d6215c42284d7103608142ee4025800e0094011884b101613fc17882eb10ae21142df8206804b007c0de8069004a00cc456862f09fe02dc0998357009e10740a388b8809f007c01984ff037a18bc05b813306ae001c18d849500c2018c45c82f909ae013c2914063810a0272030c033003e032c4018874804b007c00382f1004a01dc030808d0742056420f806280c3009400382f1003e06f40e78060804b056400382eb05e2007c0de8029004a00542df8ef5001e107c31280b70d6a02340314069803e06f4003807500d20bc40388029004a003400a85bf02a202dc31287511e961c3c35a822b1e7d01c600f807100ef3cac4eb407189fe01dc39d80710896278203bc077003d01c627f801f0c5e1b0c39d844b1ea226fc33b822b00c101a600f8007037a01d418b849505f200cc45688b1115618bc27f85c105fe21d403c873b048e1fb42ba80cb00d201c203cc03300ef18bc3be407585d60bb401988b10f3a22e200fc01f000d01762c180da803f255c00f805d13ce01d448584d7094e147439a86d50695017618684b112ae242c42882f1116606d402e810e80eb2144035890a80e3021415040598952016200ec4a5089d004e00980950039019e3d3827d03fd018e037876a80c3005442b89e70d02275a02ecaa910a101660bb80548007000c085402d800600b201bc003006d0156001814c80a3000c773404780060432022c0030399010e001818c8077000c314403580060e9a019c003116900a600189ba804b000c4e940238006214a00fc00313c50076001886c802b000c4f5401380062352007c0031395003600189de8013000c12840078006095a002c9930fde21ba001c0030012030418b800501d2001c14e800d0a161872006c4e50013001c002800d001218fc02e81c5049a07cc05a83fa8013093c296800f00120034003852b0a16086417982fb002a02ec74e8012802b17241f080b10f29004e00382fb05e6172423180050bb214ac73680ad07f60adc0fb81eb0f4e0c0c00a874100a900260028009030a29ca007c295000d0036003800d0c7e01740e2824d0092076c0f9803105790036024800d03220392003c00f002601943a9800d000e1e84002801f0005001e002800f0026003400e875300ca000c0988007003f037c40b88ed0c56132c0824007800e0e3473681fb0502007a00ec7530196236c4ab882f02ca03b47808ea50f4202cc2c380328027003c00280030a563a7453f80df0026))) (q (ReplayFast.packedGroup 4 0x2c002800f00020c5c5d2806b008e03cc080824b10710046002801700220ab40e28a43001a001400780110426048418d8055055a002c24a8001057200ac06e881711da2d242a785550bee23ca008c027000a005c3a9800b000a003c00080dd1a36003413e8cac801700140078001000e01bc023800905d6004c00c881711da002c02681bd00221d4c34588e509762d241568515065e153c00a80428033001400380130036006418b8020803300640378001001e1d4c3458317001a0bac02382f10ff6263c1dd801c8037005c00240198022005e15f800c802301bc17580090002011c007824b037a20cc00887530d16011c12581bd106600340398831058a027c07a87fa8023011c12e8010802701bc1758001008e019412e800b00d620cc41c8011906201cc006400b80de0004023881711da06f412582ad14e500160048001008e0004005817701be00044c6883d0c5e0a44002806b08ee17fc197866b12f606c40228195069a07944c4400b931a06f441e400580d6100a001c56d003900060048007062e002c00b80110bb23a740028001001629fc00784950552000c002832f0b1e00ec02a83190636003c24a83450d3a1b5c300874d0b2e003400c827501d50046024807b000a003c24a803d0f55003e2c7805880030ddc09d8753000a) (q (ReplayFast.packedGroup 1 0x92a001c0130022002c002800f00020c5c18d8047001203cc080824b006a1454006868b0ea6000c1768027060a1fea001c001008e000c4c740138022) (ReplayFast.packedGroup 0 0x8007038a00b2000c0070016001400080110006015407988ed0202))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21345 : (runProg 6 (evenMask 217) (s21345,get4 s21345 0) p21345).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 34] [30] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 51] [30] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [27, 45] [30] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h46 h72 h76 h84 h86 h88 h90 h94 h98 h100 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s21345 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4706,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z978,(R Z5692 u106 106),Z978,Z978⟩,⟨(R Z2318 u46 46),Z6930,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u65 Z227 65),(R Z5067 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,(R Z6151 u44 44),Z1304,Z1304⟩,⟨(R u113 (R u98 Z2577 98) 113),Z7110,(R u113 (R u98 Z2577 98) 113),(R u113 (R u98 Z2577 98) 113)⟩,Z3465⟩,⟨⟨(R Z483 u12 12),(R (R Z5226 u84 84) u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6615 u46 46),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z2815 63),(R Z7262 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3721⟩,⟨⟨(R u94 Z713 94),(R (R Z5400 u86 86) u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u104 Z1964 104),(R Z6774 u44 44),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u127 Z3050 127),(R (R Z7623 u44 44) u46 46),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4134 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R Z4775 u72 72) u84 84),Z35,Z35⟩,⟨(R Z1072 u86 86),(R Z5850 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2384,Z6981,Z2384,Z2384⟩,(R u63 Z3265 63)⟩,⟨⟨Z272,(R Z5085 u86 86),Z272,Z272⟩,⟨Z1382,Z6203,Z1382,Z1382⟩,⟨(R u36 Z2657 36),Z7151,(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3531⟩,⟨⟨(R u76 Z595 76),(R Z5265 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6692 u46 46) u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7290 u116 116),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3773⟩,⟨⟨(R u79 Z745 79),(R Z5457 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112),(R Z6824 u44 44),(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112)⟩,⟨Z3101,Z7677,Z3101,Z3101⟩,(R Z4246 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4799 u72 72) u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u88 Z1161 88),Z6025,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2477 u44 44) u46 46),(R (R Z7031 u46 46) u116 116),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3317⟩,⟨⟨(R u79 Z344 79),(R Z5131 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1412,(R Z6274 u44 44),Z1412,Z1412⟩,⟨(R u113 Z2739 113),Z7182,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3591⟩,⟨⟨(R u76 Z614 76),(R Z5310 u84 84),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R Z1817 u97 97),(R Z6726 u44 44),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2947 113),(R Z7385 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3847⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5533 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2109,(R Z6876 u44 44),Z2109,Z2109⟩,⟨(R u63 Z3140 63),(R Z7790 u44 44),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4869 u72 72) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1259,(R Z6090 u116 116),Z1259,Z1259⟩,⟨(R u113 Z2534 113),Z7052,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3392⟩,⟨⟨(R u1 Z426 1),(R (R Z5197 u84 84) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1483 94),(R Z6480 u46 46),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2775,(R Z7222 u44 44),Z2775,Z2775⟩,Z3668⟩,⟨⟨Z669,(R (R Z5345 u86 86) u106 106),Z669,Z669⟩,⟨(R Z1919 u97 97),Z6747,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2987,Z7488,Z2987,Z2987⟩,Z3886⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5580 u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z2214 u44 44),(R Z6898 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R (R Z3203 u30 30) u46 46),(R (R Z7833 u44 44) u46 46),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4752 u72 72) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z985,Z5724,Z985,Z985⟩,⟨Z2329,(R Z6941 u44 44),Z2329,Z2329⟩,(R u127 Z3249 127)⟩,⟨⟨(R u65 Z239 65),(R Z5071 u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R Z6158 u116 116),Z1343,Z1343⟩,⟨(R u49 Z2597 49),Z7116,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3491⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5230 u84 84) u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6626,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2840 127),(R Z7269 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3735⟩,⟨⟨Z719,(R Z5410 u86 86),Z719,Z719⟩,⟨(R u98 Z1969 98),Z6781,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u127 Z3062 127),(R Z7629 u46 46),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4174 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4780 u72 72) u84 84) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1083,Z5960,Z1083,Z1083⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7006 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z5095 u106 106),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1392,(R Z6220 u46 46),Z1392,Z1392⟩,⟨(R u36 Z2667 36),(R Z7165 u44 44),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3542⟩,⟨⟨(R u76 Z602 76),(R Z5283 u84 84),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),(R Z6700 u46 46),(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,⟨(R u88 Z2900 88),(R Z7304 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3810⟩,⟨⟨(R u79 Z749 79),(R (R Z5490 u106 106) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112),Z6828,(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112)⟩,⟨Z3113,(R Z7681 u44 44),Z3113,Z3113⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4817 u72 72) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1174,Z6031,Z1174,Z1174⟩,⟨(R u49 Z2510 49),(R Z7035 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3322⟩,⟨⟨Z364,Z5164,Z364,Z364⟩,⟨(R u76 Z1430 76),Z6286,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2753,Z7186,Z2753,Z2753⟩,Z3617⟩,⟨⟨Z618,(R (R Z5320 u86 86) u106 106),Z618,Z618⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z6730,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u113 Z2956 113),(R Z7396 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3860⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5555 u90 90) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6881 u116 116),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u127 Z3154 127),(R Z7795 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4354 u112 112)⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z4886 u72 72) u106 106),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨(R Z1283 u90 90),Z6106,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2541,(R Z7079 u116 116),Z2541,Z2541⟩,Z3399⟩,⟨⟨(R u65 Z441 65),(R (R Z5202 u84 84) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1499,Z6580,Z1499,Z1499⟩,⟨Z2779,Z7226,Z2779,Z2779⟩,Z3683⟩,⟨⟨(R Z692 u30 30),(R Z5364 u86 86),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1924,Z6752,Z1924,Z1924⟩,⟨Z3002,Z7576,Z3002,Z3002⟩,(R (R Z3982 u72 72) u84 84)⟩,⟨⟨Z922,(R Z5584 u90 90),Z922,Z922⟩,⟨Z2224,Z6902,Z2224,Z2224⟩,⟨(R u94 Z3213 94),(R Z7840 u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩,Z4522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4761 u72 72) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5800 u106 106),Z1023,Z1023⟩,⟨Z2340,Z6959,Z2340,Z2340⟩,(R u127 Z3253 127)⟩,⟨⟨Z251,(R Z5076 u86 86),Z251,Z251⟩,⟨Z1366,Z6163,Z1366,Z1366⟩,⟨(R u113 Z2632 113),(R Z7141 u46 46),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3498⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5234 u84 84) u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R Z6659 u46 46),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u127 Z2849 127),Z7282,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩,⟨⟨(R u15 Z730 15),(R Z5416 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u104 Z2004 104),Z6810,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3073,Z7654,Z3073,Z3073⟩,(R (R Z4197 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4786 u72 72) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1102 u24 24) u30 30),Z5996,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7015,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R Z5110 u90 90),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1396,Z6236,Z1396,Z1396⟩,⟨(R u49 Z2705 49),(R Z7169 u46 46),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3561⟩,⟨⟨(R u76 Z606 76),(R (R Z5296 u84 84) u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u36 Z1770 36),Z6713,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2920 49),(R Z7339 u46 46),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3826⟩,⟨⟨(R u79 Z753 79),(R Z5509 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2087,(R Z6860 u116 116),Z2087,Z2087⟩,⟨Z3120,(R Z7685 u116 116),Z3120,Z3120⟩,(R (R Z4285 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4822 u72 72) u90 90) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),Z6040,(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1231 u72 72) u84 84) u86 86) 88)⟩,⟨(R u49 Z2524 49),Z7040,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3326⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5175 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1469 u30 30),Z6292,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2762,Z7193,Z2762,Z2762⟩,Z3642⟩,⟨⟨(R u15 Z634 15),(R (R Z5331 u86 86) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1886,Z6735,Z1886,Z1886⟩,⟨Z2972,(R Z7430 u46 46),Z2972,Z2972⟩,Z3866⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5562 u90 90) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R Z2157 u34 34) u44 44) u46 46),Z6885,(R (R (R Z2157 u34 34) u44 44) u46 46),(R (R (R Z2157 u34 34) u44 44) u46 46)⟩,⟨(R u127 Z3166 127),Z7807,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4378 u90 90)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5057 u84 84) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1290,Z6135,Z1290,Z1290⟩,⟨(R u49 Z2546 49),Z7098,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3420⟩,⟨⟨(R u65 Z450 65),(R (R Z5206 u84 84) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1542 94),Z6595,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2802 u86 86),(R Z7234 u46 46),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3703⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z5371 u86 86),(R (R Z696 u30 30) u46 46),(R (R Z696 u30 30) u46 46)⟩,⟨(R u104 Z1952 104),(R Z6759 u44 44),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7600 u44 44),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R Z4002 u72 72)⟩,⟨⟨(R Z964 u84 84),(R Z5601 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2235,(R Z6912 u44 44),Z2235,Z2235⟩,⟨(R u94 Z3221 94),(R (R Z7845 u44 44) u46 46),(R u94 Z3221 94),(R u94 Z3221 94)⟩,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4769 u72 72) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1063,(R Z5822 u106 106),Z1063,Z1063⟩,⟨Z2345,(R Z6977 u44 44),Z2345,Z2345⟩,(R u127 Z3258 127)⟩,⟨⟨Z263,(R (R Z5081 u86 86) u106 106),Z263,Z263⟩,⟨Z1371,Z6170,Z1371,Z1371⟩,⟨(R u113 Z2636 113),(R Z7147 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3510⟩,⟨⟨(R u79 Z555 79),(R Z5255 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z6675 u44 44) u46 46),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨Z2860,(R Z7286 u44 44),Z2860,Z2860⟩,Z3763⟩,⟨⟨(R u15 Z741 15),(R Z5429 u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2010 104),Z6817,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3093,(R Z7663 u46 46),Z3093,Z3093⟩,(R Z4210 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4795 u72 72) u86 86) u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1154 u24 24),(R Z6012 u44 44),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7027 u44 44) u46 46),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z320 15),(R Z5114 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1403,Z6248,Z1403,Z1403⟩,⟨(R u113 Z2727 113),Z7173,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3578⟩,⟨⟨(R u76 Z610 76),(R Z5305 u84 84),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R (R Z1812 u97 97) u100 100),Z6719,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u49 Z2932 49),Z7364,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3830⟩,⟨⟨(R u15 Z762 15),(R (R Z5528 u90 90) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2104,(R Z6871 u116 116),Z2104,Z2104⟩,⟨Z3124,(R Z7784 u116 116),Z3124,Z3124⟩,(R (R Z4298 u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4831 u72 72) u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,Z6079,Z1235,Z1235⟩,⟨(R u113 Z2529 113),(R Z7048 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3372⟩,⟨⟨(R u1 Z414 1),(R (R Z5193 u84 84) u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1479 94),(R Z6436 u46 46),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2769,Z7201,Z2769,Z2769⟩,Z3658⟩,⟨⟨(R u79 Z648 79),(R (R Z5337 u86 86) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1897,(R Z6743 u44 44),Z1897,Z1897⟩,⟨Z2982,(R Z7481 u44 44),Z2982,Z2982⟩,Z3875⟩,⟨⟨Z875,(R (R (R Z5568 u90 90) u106 106) u112 112),Z875,Z875⟩,⟨Z2189,Z6892,Z2189,Z2189⟩,⟨Z3188,(R Z7814 u46 46),Z3188,Z3188⟩,Z4438⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5062 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1297,Z6139,Z1297,Z1297⟩,⟨(R u113 (R u98 Z2573 98) 113),(R Z7104 u116 116),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,Z3456⟩,⟨⟨Z465,(R Z5220 u84 84),Z465,Z465⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6599,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨Z2806,Z7257,Z2806,Z2806⟩,Z3710⟩,⟨⟨(R u94 Z705 94),(R (R Z5390 u86 86) u106 106),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u98 Z1957 98),Z6763,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u63 Z3025 63),(R Z7607 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨Z969,(R Z5635 u106 106),Z969,Z969⟩,⟨(R u76 Z2278 76),Z6916,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3232 63),(R Z7851 u46 46),(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R Z4634 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4710 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z979,(R Z5718 u106 106),Z979,Z979⟩,⟨(R Z2319 u46 46),Z6931,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u65 Z232 65),(R Z5068 u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1308,(R Z6155 u46 46),Z1308,Z1308⟩,⟨Z2594,Z7112,Z2594,Z2594⟩,Z3467⟩,⟨⟨Z484,(R (R Z5227 u84 84) u90 90),Z484,Z484⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6616 u46 46),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z2826 63),Z7263,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3722⟩,⟨⟨(R u94 Z714 94),(R (R Z5401 u86 86) u106 106),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u104 Z1966 104),(R Z6776 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u127 Z3051 127),(R (R Z7624 u44 44) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4138⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4776 u72 72) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u86 86),(R Z5851 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2394,Z7003,Z2394,Z2394⟩,(R u63 Z3266 63)⟩,⟨⟨Z273,(R Z5086 u86 86),Z273,Z273⟩,⟨Z1388,Z6211,Z1388,Z1388⟩,⟨(R u36 Z2664 36),(R Z7160 u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3533⟩,⟨⟨(R u76 Z599 76),(R Z5266 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u98 Z1757 98),(R Z6695 u46 46),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7291 u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3774⟩,⟨⟨(R u79 Z746 79),(R Z5474 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),(R Z6825 u46 46),(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,⟨Z3107,(R (R Z7678 u44 44) u46 46),Z3107,Z3107⟩,(R Z4250 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z4806 u72 72) u106 106),Z88,Z88⟩,⟨(R u88 Z1162 88),Z6026,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z7032 u46 46),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,Z3318⟩,⟨⟨(R u79 Z346 79),Z5139,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1420 u12 12),(R Z6276 u44 44),(R Z1420 u12 12),(R Z1420 u12 12)⟩,⟨(R u113 Z2744 113),(R Z7183 u44 44),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3595⟩,⟨⟨(R u76 Z615 76),(R Z5311 u84 84),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u36 Z1828 36),(R Z6727 u46 46),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2952 113),(R (R Z7389 u44 44) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3848⟩,⟨⟨(R u79 Z787 79),(R (R Z5535 u90 90) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2128,(R Z6877 u44 44),Z2128,Z2128⟩,⟨(R u127 Z3151 127),(R (R Z7791 u46 46) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4872 u72 72) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1260,(R Z6091 u116 116),Z1260,Z1260⟩,⟨(R u113 Z2536 113),(R Z7065 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3393⟩,⟨⟨(R u65 Z434 65),(R (R Z5199 u84 84) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1490,Z6571,Z1490,Z1490⟩,⟨Z2776,(R Z7223 u46 46),Z2776,Z2776⟩,Z3670⟩,⟨⟨Z671,(R Z5350 u86 86),Z671,Z671⟩,⟨(R Z1920 u97 97),Z6748,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2989,(R Z7573 u44 44),Z2989,Z2989⟩,(R Z3895 u72 72)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5581 u90 90) u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2217,Z6899,Z2217,Z2217⟩,⟨Z3208,(R (R Z7834 u44 44) u116 116),Z3208,Z3208⟩,(R Z4486 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4754 u72 72) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R Z5735 u106 106),Z986,Z986⟩,⟨Z2330,(R Z6942 u46 46),Z2330,Z2330⟩,(R u127 Z3250 127)⟩,⟨⟨Z244,(R Z5073 u86 86),Z244,Z244⟩,⟨Z1344,(R Z6159 u116 116),Z1344,Z1344⟩,⟨(R u49 Z2598 49),Z7117,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3493⟩,⟨⟨Z512,(R (R (R Z5231 u84 84) u90 90) u112 112),Z512,Z512⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6627,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2841 127),Z7271,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3739⟩,⟨⟨(R u15 Z726 15),(R (R Z5412 u86 86) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1977,Z6791,Z1977,Z1977⟩,⟨(R u127 Z3063 127),(R Z7630 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4781 u72 72) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1086,Z5963,Z1086,Z1086⟩,⟨(R Z2399 u106 106),Z7007,(R Z2399 u106 106),(R Z2399 u106 106)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z295 u72 72),(R Z5103 u90 90),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1393,(R Z6223 u116 116),Z1393,Z1393⟩,⟨Z2669,(R Z7166 u44 44),Z2669,Z2669⟩,Z3553⟩,⟨⟨(R u76 Z603 76),(R Z5290 u84 84),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106),(R Z6703 u116 116),(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106),(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u106 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7320,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3813⟩,⟨⟨(R u79 Z750 79),(R Z5491 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2083,Z6854,Z2083,Z2083⟩,⟨Z3116,(R (R Z7682 u46 46) u116 116),Z3116,Z3116⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4818 u72 72) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1181,Z6032,Z1181,Z1181⟩,⟨(R u49 Z2514 49),Z7036,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3323⟩,⟨⟨(R Z374 u24 24),(R Z5168 u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u76 Z1439 76),Z6288,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2755,Z7187,Z2755,Z2755⟩,Z3618⟩,⟨⟨(R u15 Z621 15),(R (R Z5327 u86 86) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44),Z6731,(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1844 u34 34) 36) u40 40) u44 44)⟩,⟨(R u113 Z2958 113),Z7397,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3861⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5556 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6882 u116 116),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u127 Z3162 127),Z7796,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4366⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4888 u72 72) u106 106),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1285 u90 90),Z6108,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u49 Z2542 49),Z7080,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3412⟩,⟨⟨(R u65 Z446 65),(R (R Z5203 u84 84) u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 Z1529 94),(R Z6584 u44 44),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2787,Z7229,Z2787,Z2787⟩,Z3684⟩,⟨⟨(R Z693 u46 46),(R Z5365 u86 86),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨Z1934,Z6755,Z1934,Z1934⟩,⟨(R Z3013 u90 90),Z7577,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z3986 u72 72) u86 86)⟩,⟨⟨Z940,(R Z5585 u90 90),Z940,Z940⟩,⟨Z2225,Z6904,Z2225,Z2225⟩,⟨Z3215,(R Z7841 u116 116),Z3215,Z3215⟩,Z4534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4764 u72 72) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,(R Z5801 u106 106),Z1025,Z1025⟩,⟨Z2342,(R Z6968 u116 116),Z2342,Z2342⟩,(R u127 Z3254 127)⟩,⟨⟨Z260,(R Z5077 u86 86),Z260,Z260⟩,⟨Z1367,Z6164,Z1367,Z1367⟩,⟨(R u113 Z2633 113),(R Z7142 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3500⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5236 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1629 u30 30),(R Z6660 u46 46),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u127 Z2850 127),(R (R Z7283 u44 44) u46 46),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3760⟩,⟨⟨(R u15 Z731 15),(R Z5417 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 Z2006 104),Z6812,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3082,(R Z7655 u44 44),Z3082,Z3082⟩,(R (R Z4199 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4787 u72 72) u86 86),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,Z5999,Z1129,Z1129⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7023 u46 46),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3274 63)⟩,⟨⟨Z300,(R (R Z5111 u90 90) u112 112),Z300,Z300⟩,⟨Z1398,Z6242,Z1398,Z1398⟩,⟨(R u49 Z2706 49),(R Z7170 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3566⟩,⟨⟨(R u76 Z607 76),(R (R Z5297 u84 84) u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u36 Z1773 36),Z6714,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2921 49),(R Z7340 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3827⟩,⟨⟨(R u79 Z757 79),(R Z5510 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2089,Z6861,Z2089,Z2089⟩,⟨(R Z3121 u116 116),(R Z7686 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4287 u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4823 u72 72) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),Z6067,(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨(R u113 Z2525 113),Z7041,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3327⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5177 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1470 u30 30),Z6316,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2764,(R Z7197 u44 44),Z2764,Z2764⟩,Z3649⟩,⟨⟨(R u79 Z645 79),(R (R Z5332 u86 86) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1893,Z6736,Z1893,Z1893⟩,⟨Z2977,Z7432,Z2977,Z2977⟩,Z3868⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5563 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z2158 u34 34) u44 44) u46 46),Z6886,(R (R (R Z2158 u34 34) u44 44) u46 46),(R (R (R Z2158 u34 34) u44 44) u46 46)⟩,⟨Z3175,(R (R Z7809 u44 44) u116 116),Z3175,Z3175⟩,(R Z4390 u90 90)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5058 u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1291,Z6136,Z1291,Z1291⟩,⟨(R u49 Z2548 49),Z7099,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3451⟩,⟨⟨(R u65 Z452 65),(R (R Z5207 u84 84) u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z6596,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R Z2803 u86 86),(R Z7235 u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3704⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z5372 u86 86),(R (R Z697 u30 30) u46 46),(R (R Z697 u30 30) u46 46)⟩,⟨(R u104 Z1953 104),(R Z6760 u46 46),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7601 u46 46),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R Z4006 u72 72)⟩,⟨⟨(R Z965 u84 84),Z5606,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2238,(R Z6913 u46 46),Z2238,Z2238⟩,⟨(R u94 Z3222 94),(R (R Z7846 u44 44) u116 116),(R u94 Z3222 94),(R u94 Z3222 94)⟩,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z4770 u72 72) u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1064,(R Z5844 u106 106),Z1064,Z1064⟩,⟨Z2347,(R Z6978 u46 46),Z2347,Z2347⟩,(R u127 Z3259 127)⟩,⟨⟨Z267,(R Z5082 u86 86),Z267,Z267⟩,⟨Z1375,Z6172,Z1375,Z1375⟩,⟨(R u36 Z2653 36),(R Z7148 u46 46),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3517⟩,⟨⟨(R u79 Z557 79),(R Z5256 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z6676 u44 44) u46 46),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2870,(R (R Z7287 u46 46) u116 116),Z2870,Z2870⟩,Z3764⟩,⟨⟨(R u79 Z742 79),(R Z5430 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2029,Z6820,Z2029,Z2029⟩,⟨(R Z3094 u44 44),Z7666,(R Z3094 u44 44),(R Z3094 u44 44)⟩,(R Z4222 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4796 u72 72) u86 86),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u88 Z1156 88),(R Z6015 u46 46),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7028 u44 44) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z340 79),(R Z5120 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1405,Z6260,Z1405,Z1405⟩,⟨(R u113 Z2731 113),Z7175,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3579⟩,⟨⟨(R u76 Z611 76),(R (R Z5307 u84 84) u112 112),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R (R Z1813 u97 97) u100 100),Z6722,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2940 113),(R Z7365 u44 44),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3831⟩,⟨⟨(R u15 Z766 15),(R Z5529 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2105,Z6872,Z2105,Z2105⟩,⟨(R u63 Z3126 63),Z7785,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4306 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4842 u72 72) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1236,(R Z6083 u44 44),Z1236,Z1236⟩,⟨(R u113 Z2530 113),(R Z7049 u46 46),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3375⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5194 u84 84) u86 86) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1480 94),Z6446,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2770,Z7215,Z2770,Z2770⟩,Z3661⟩,⟨⟨(R u79 Z657 79),(R (R Z5338 u86 86) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1899,(R Z6744 u46 46),Z1899,Z1899⟩,⟨Z2983,(R Z7484 u46 46),Z2983,Z2983⟩,Z3880⟩,⟨⟨Z887,(R (R Z5569 u90 90) u106 106),Z887,Z887⟩,⟨Z2203,Z6893,Z2203,Z2203⟩,⟨(R (R Z3200 u30 30) u46 46),(R Z7815 u116 116),(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩,Z4450⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5064 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1298,Z6140,Z1298,Z1298⟩,⟨(R u113 Z2574 113),Z7105,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3458⟩,⟨⟨Z476,(R (R Z5222 u84 84) u90 90),Z476,Z476⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z6600,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u63 Z2808 63),Z7259,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3716⟩,⟨⟨(R u94 Z707 94),(R Z5395 u86 86),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u104 (R u98 Z1961 98) 104),Z6764,(R u104 (R u98 Z1961 98) 104),(R u104 (R u98 Z1961 98) 104)⟩,⟨(R u63 Z3037 63),(R Z7609 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4046 u72 72)⟩,⟨⟨Z972,(R Z5637 u106 106),Z972,Z972⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6917,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3234 63),(R Z7852 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4718 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z980,(R Z5721 u112 112),Z980,Z980⟩,⟨Z2326,Z6934,Z2326,Z2326⟩,(R u63 Z3247 63)⟩,⟨⟨(R u65 Z233 65),(R (R Z5069 u84 84) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1310 u30 30),(R Z6156 u46 46),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u49 Z2595 49),(R Z7114 u46 46),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3488⟩,⟨⟨(R u76 Z486 76),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6618 u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2834 127),Z7264,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3724⟩,⟨⟨(R u94 Z716 94),(R (R Z5402 u86 86) u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u98 Z1967 98),Z6777,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R u127 Z3056 127),(R Z7626 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4777 u72 72) u84 84) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1075,Z5955,Z1075,Z1075⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7004 u44 44),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,(R u63 Z3267 63)⟩,⟨⟨Z282,(R Z5087 u86 86),Z282,Z282⟩,⟨Z1389,(R Z6215 u44 44),Z1389,Z1389⟩,⟨Z2665,(R (R Z7163 u44 44) u46 46),Z2665,Z2665⟩,Z3536⟩,⟨⟨(R u76 Z600 76),(R (R Z5278 u84 84) u106 106),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u106 106),(R Z6696 u46 46),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u106 106),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u106 106)⟩,⟨(R u88 Z2889 88),Z7292,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3793⟩,⟨⟨(R u79 Z747 79),(R Z5481 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u104 (R Z2080 u72 72) 104) u112 112),(R Z6826 u116 116),(R (R u104 (R Z2080 u72 72) 104) u112 112),(R (R u104 (R Z2080 u72 72) 104) u112 112)⟩,⟨Z3109,(R (R Z7679 u44 44) u116 116),Z3109,Z3109⟩,(R Z4254 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4814 u72 72) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1165 88),Z6027,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7033 u46 46),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3319⟩,⟨⟨(R Z349 u72 72),(R Z5144 u112 112),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u76 Z1426 76),(R Z6280 u46 46),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2745 113),(R Z7184 u46 46),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3613⟩,⟨⟨(R u76 Z616 76),(R Z5312 u84 84),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R (R (R u36 (R Z1839 u34 34) 36) u40 40) u44 44),(R Z6728 u116 116),(R (R (R u36 (R Z1839 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1839 u34 34) 36) u40 40) u44 44)⟩,⟨(R u113 Z2953 113),(R (R Z7392 u46 46) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3854⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5538 u90 90) u112 112),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z2130 u97 97) u106 106),(R (R Z6878 u46 46) u116 116),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u127 Z3152 127),(R Z7793 u46 46),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4326⟩⟩,⟨⟨⟨Z141,(R Z4874 u72 72),Z141,Z141⟩,⟨Z1274,Z6099,Z1274,Z1274⟩,⟨(R u113 Z2538 113),Z7066,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3395⟩,⟨⟨(R u65 Z437 65),(R (R Z5200 u84 84) u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1491,Z6572,Z1491,Z1491⟩,⟨Z2777,(R Z7224 u116 116),Z2777,Z2777⟩,Z3672⟩,⟨⟨Z676,(R (R Z5356 u86 86) u106 106),Z676,Z676⟩,⟨(R Z1922 u97 97),Z6749,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨Z2990,(R Z7574 u46 46),Z2990,Z2990⟩,(R Z3911 u86 86)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5582 u90 90) u112 112),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2218,Z6900,Z2218,Z2218⟩,⟨Z3209,(R (R Z7837 u46 46) u116 116),Z3209,Z3209⟩,(R Z4498 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4757 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z990,(R (R Z5798 u106 106) u112 112),Z990,Z990⟩,⟨Z2331,(R Z6943 u116 116),Z2331,Z2331⟩,(R u127 Z3251 127)⟩,⟨⟨Z247,(R (R Z5074 u86 86) u90 90),Z247,Z247⟩,⟨Z1345,(R Z6160 u116 116),Z1345,Z1345⟩,⟨(R u49 Z2608 49),Z7137,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3495⟩,⟨⟨(R u15 Z531 15),(R (R Z5232 u84 84) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1606,Z6628,Z1606,Z1606⟩,⟨(R u127 Z2846 127),(R Z7279 u46 46),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩,⟨⟨(R u15 Z727 15),(R (R Z5413 u86 86) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2001 u40 40),Z6792,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3068,(R Z7631 u116 116),Z3068,Z3068⟩,(R (R Z4190 u84 84) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4782 u72 72) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,Z5966,Z1095,Z1095⟩,⟨(R (R Z2400 u106 106) u112 112),Z7008,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z5107 u90 90),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1394,Z6231,Z1394,Z1394⟩,⟨Z2700,(R (R Z7167 u46 46) u116 116),Z2700,Z2700⟩,Z3559⟩,⟨⟨(R u76 Z604 76),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u106 106),(R Z6707 u116 116),(R (R u98 (R Z1763 u97 97) 98) u106 106),(R (R u98 (R Z1763 u97 97) 98) u106 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7331,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3817⟩,⟨⟨(R u79 Z751 79),(R Z5492 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2084,Z6855,Z2084,Z2084⟩,⟨(R Z3118 u116 116),(R Z7683 u46 46),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R Z4270 u86 86)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4819 u72 72) u90 90) u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1217 88),Z6035,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u49 Z2515 49),Z7037,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3324⟩,⟨⟨(R Z375 u40 40),(R Z5172 u106 106),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6290,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2756,Z7189,Z2756,Z2756⟩,Z3619⟩,⟨⟨(R u15 Z622 15),(R (R Z5328 u86 86) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1871,Z6732,Z1871,Z1871⟩,⟨Z2961,Z7422,Z2961,Z2961⟩,Z3862⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5557 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2135 u97 97),Z6883,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3163 127),(R Z7804 u46 46),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4370 u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4901 u72 72),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1286 u90 90),Z6133,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u49 Z2543 49),Z7081,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3417⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5204 u84 84) u86 86) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u94 Z1530 94),(R Z6587 u46 46),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2796,Z7232,Z2796,Z2796⟩,Z3697⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R (R Z5369 u86 86) u112 112),(R (R Z694 u30 30) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R (R (R Z1950 u34 34) u40 40) u46 46),Z6756,(R (R (R Z1950 u34 34) u40 40) u46 46),(R (R (R Z1950 u34 34) u40 40) u46 46)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7597,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R (R Z3994 u72 72) u90 90)⟩,⟨⟨Z941,(R Z5586 u90 90),Z941,Z941⟩,⟨Z2229,Z6905,Z2229,Z2229⟩,⟨(R u94 Z3216 94),(R (R (R Z7843 u44 44) u46 46) u116 116),(R u94 Z3216 94),(R u94 Z3216 94)⟩,(R Z4538 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4766 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1046,(R Z5812 u112 112),Z1046,Z1046⟩,⟨Z2343,Z6970,Z2343,Z2343⟩,(R u127 Z3256 127)⟩,⟨⟨Z261,(R Z5079 u86 86),Z261,Z261⟩,⟨Z1369,Z6166,Z1369,Z1369⟩,⟨(R u113 Z2634 113),Z7143,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3505⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5240 u84 84) u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6663 u116 116),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u127 Z2852 127),(R (R Z7284 u44 44) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3761⟩,⟨⟨(R u15 Z732 15),(R Z5418 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z2007 104),(R Z6813 u44 44),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3086,Z7659,Z3086,Z3086⟩,(R Z4202 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4788 u72 72) u86 86),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1150 u24 24),Z6007,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7024 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z308 15),(R Z5112 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1399,Z6244,Z1399,Z1399⟩,⟨(R u49 Z2707 49),(R Z7171 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3572⟩,⟨⟨(R u76 Z608 76),(R (R Z5299 u84 84) u112 112),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u36 Z1774 36),Z6715,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2926 49),Z7341,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3828⟩,⟨⟨(R u15 Z760 15),(R Z5512 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2090,Z6862,Z2090,Z2090⟩,⟨(R Z3122 u116 116),Z7687,(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R Z4290 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4824 u72 72) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),Z6068,(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨(R u113 Z2526 113),Z7044,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3328⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5190,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1471 u30 30),(R Z6336 u46 46),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2767,(R Z7198 u46 46),Z2767,Z2767⟩,Z3654⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5333 u86 86) u90 90) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1894,Z6739,Z1894,Z1894⟩,⟨Z2978,Z7459,Z2978,Z2978⟩,Z3873⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5564 u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6888,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3177,(R Z7811 u44 44),Z3177,Z3177⟩,(R (R Z4406 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5059 u84 84) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1292,Z6137,Z1292,Z1292⟩,⟨(R u49 Z2550 49),(R Z7102 u44 44),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3452⟩,⟨⟨Z455,(R (R Z5208 u84 84) u90 90),Z455,Z455⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z6597,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R Z2804 u86 86),Z7236,(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3706⟩,⟨⟨Z702,(R (R Z5386 u86 86) u112 112),Z702,Z702⟩,⟨(R u104 Z1954 104),(R Z6761 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3018,Z7604,Z3018,Z3018⟩,(R Z4018 u72 72)⟩,⟨⟨(R Z966 u84 84),(R Z5618 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2240,(R Z6914 u116 116),Z2240,Z2240⟩,⟨(R u94 Z3223 94),(R (R Z7847 u44 44) u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩,(R Z4593 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4771 u72 72) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R (R Z5847 u106 106) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2382,(R Z6979 u116 116),Z2382,Z2382⟩,(R u127 Z3263 127)⟩,⟨⟨Z268,(R Z5083 u86 86),Z268,Z268⟩,⟨Z1376,Z6199,Z1376,Z1376⟩,⟨(R u36 Z2655 36),(R Z7149 u116 116),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3524⟩,⟨⟨(R u76 Z593 76),(R Z5259 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6683 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7288 u46 46),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3765⟩,⟨⟨(R u79 Z743 79),(R Z5436 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2059 104),Z6821,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R Z3096 u44 44),(R Z7673 u44 44),(R Z3096 u44 44),(R Z3096 u44 44)⟩,(R (R Z4238 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4797 u72 72) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1158 88),(R Z6016 u46 46),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z7029 u44 44),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z341 79),(R Z5123 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1407,Z6264,Z1407,Z1407⟩,⟨(R u113 Z2732 113),Z7176,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3582⟩,⟨⟨(R u76 Z612 76),(R (R Z5308 u84 84) u112 112),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6723,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2943 113),Z7369,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3832⟩,⟨⟨(R u15 Z767 15),(R Z5530 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2107,Z6873,Z2107,Z2107⟩,⟨(R u63 Z3127 63),Z7786,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4850 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1241,(R Z6087 u46 46),Z1241,Z1241⟩,⟨(R u113 Z2531 113),(R Z7050 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3378⟩,⟨⟨(R u1 Z421 1),(R (R Z5195 u84 84) u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 Z1481 94),Z6460,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2771,Z7218,Z2771,Z2771⟩,Z3665⟩,⟨⟨(R u79 Z658 79),(R (R Z5339 u86 86) u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1901,(R Z6745 u116 116),Z1901,Z1901⟩,⟨Z2984,(R Z7486 u116 116),Z2984,Z2984⟩,Z3881⟩,⟨⟨Z888,(R (R Z5571 u90 90) u106 106),Z888,Z888⟩,⟨Z2204,(R Z6896 u44 44),Z2204,Z2204⟩,⟨(R (R Z3201 u30 30) u46 46),(R Z7816 u116 116),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩,(R Z4454 u112 112)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5065 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1302,Z6147,Z1302,Z1302⟩,⟨(R u113 (R u98 Z2575 98) 113),Z7106,(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3460⟩,⟨⟨Z478,(R (R Z5223 u84 84) u90 90),Z478,Z478⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6607,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z2811 63),(R Z7260 u44 44),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3718⟩,⟨⟨(R u94 Z709 94),(R (R Z5397 u86 86) u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u104 (R u98 Z1962 98) 104),Z6767,(R u104 (R u98 Z1962 98) 104),(R u104 (R u98 Z1962 98) 104)⟩,⟨(R u127 Z3045 127),Z7611,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4122 u84 84)⟩,⟨⟨Z973,(R (R Z5689 u106 106) u112 112),Z973,Z973⟩,⟨Z2295,Z6920,Z2295,Z2295⟩,(R u63 Z3235 63),Z4646⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4751 u72 72) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z984,Z5723,Z984,Z984⟩,⟨Z2327,Z6937,Z2327,Z2327⟩,(R u127 Z3248 127)⟩,⟨⟨(R u65 Z237 65),(R Z5070 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,(R Z6157 u116 116),Z1341,Z1341⟩,⟨(R u49 Z2596 49),(R Z7115 u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3489⟩,⟨⟨(R u76 Z496 76),(R (R Z5229 u84 84) u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6619 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2837 127),(R Z7267 u44 44),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3733⟩,⟨⟨(R u94 Z717 94),(R (R Z5404 u86 86) u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u98 Z1968 98),Z6778,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u127 Z3057 127),(R (R Z7627 u46 46) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4146⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4778 u72 72) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,Z5958,Z1082,Z1082⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7005 u46 46),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,(R u63 Z3268 63)⟩,⟨⟨Z291,Z5093,Z291,Z291⟩,⟨Z1390,(R Z6219 u46 46),Z1390,Z1390⟩,⟨(R u36 Z2666 36),(R (R Z7164 u44 44) u116 116),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3538⟩,⟨⟨(R u76 Z601 76),(R (R Z5281 u84 84) u112 112),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u106 106),(R Z6699 u46 46),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u106 106),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u106 106)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z7295,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3794⟩,⟨⟨(R u79 Z748 79),(R Z5488 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112),Z6827,(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112)⟩,⟨Z3110,(R Z7680 u44 44),Z3110,Z3110⟩,(R (R Z4258 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4815 u72 72) u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1171,Z6028,Z1171,Z1171⟩,⟨(R u49 Z2509 49),(R Z7034 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3320⟩,⟨⟨Z354,(R Z5161 u112 112),Z354,Z354⟩,⟨Z1427,(R Z6282 u116 116),Z1427,Z1427⟩,⟨Z2750,(R Z7185 u116 116),Z2750,Z2750⟩,Z3615⟩,⟨⟨(R u76 Z617 76),(R (R Z5313 u86 86) u90 90),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R (R (R u36 (R Z1840 u34 34) 36) u40 40) u44 44),Z6729,(R (R (R u36 (R Z1840 u34 34) 36) u40 40) u44 44),(R (R (R u36 (R Z1840 u34 34) 36) u40 40) u44 44)⟩,⟨(R u113 Z2955 113),(R Z7395 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3858⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5540 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6880 u46 46),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R u127 Z3153 127),(R Z7794 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4342 u106 106)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R (R Z4885 u72 72) u106 106) u112 112),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R Z1282 u90 90),Z6104,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u113 (R Z2540 u97 97) 113),Z7067,(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3397⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1492,Z6579,Z1492,Z1492⟩,⟨Z2778,Z7225,Z2778,Z2778⟩,Z3680⟩,⟨⟨Z682,(R Z5360 u86 86),Z682,Z682⟩,⟨(R Z1923 u97 97),Z6751,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2992,(R Z7575 u116 116),Z2992,Z2992⟩,(R Z3978 u72 72)⟩,⟨⟨Z917,(R (R Z5583 u90 90) u112 112),Z917,Z917⟩,⟨Z2223,Z6901,Z2223,Z2223⟩,⟨(R u94 Z3210 94),(R Z7838 u46 46),(R u94 Z3210 94),(R u94 Z3210 94)⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4759 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z993 u24 24),(R Z5799 u106 106),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2338,Z6945,Z2338,Z2338⟩,(R u127 Z3252 127)⟩,⟨⟨Z250,(R Z5075 u86 86),Z250,Z250⟩,⟨Z1364,Z6161,Z1364,Z1364⟩,⟨(R u49 Z2610 49),(R Z7140 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3496⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5233 u84 84) u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z6655 u44 44),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u127 Z2847 127),(R Z7280 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3758⟩,⟨⟨(R u15 Z728 15),(R (R Z5414 u86 86) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z2002 u40 40),Z6806,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3071,Z7632,Z3071,Z3071⟩,(R Z4194 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4785 u72 72) u86 86) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z5968,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7013 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R (R Z5108 u90 90) u106 106),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨Z1395,Z6234,Z1395,Z1395⟩,⟨(R u49 Z2701 49),(R Z7168 u46 46),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3560⟩,⟨⟨(R u76 Z605 76),(R (R Z5295 u84 84) u106 106),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1765,Z6711,Z1765,Z1765⟩,⟨(R u49 Z2914 49),(R Z7338 u44 44),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3823⟩,⟨⟨(R u79 Z752 79),(R Z5493 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2086,(R Z6858 u44 44),Z2086,Z2086⟩,⟨(R Z3119 u116 116),(R Z7684 u46 46),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4282 u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4821 u72 72) u90 90),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),Z6038,(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1229 u72 72) u84 84) u86 86) 88)⟩,⟨(R u49 Z2518 49),Z7038,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3325⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5174 u106 106) u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1447,Z6291,Z1447,Z1447⟩,⟨Z2761,Z7190,Z2761,Z2761⟩,Z3620⟩,⟨⟨(R u15 Z632 15),(R (R Z5329 u86 86) u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1879,Z6733,Z1879,Z1879⟩,⟨Z2965,(R Z7429 u44 44),Z2965,Z2965⟩,Z3864⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5558 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2146,Z6884,Z2146,Z2146⟩,⟨(R u127 Z3165 127),(R Z7805 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4374 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4903 u72 72),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1287,Z6134,Z1287,Z1287⟩,⟨(R u49 Z2545 49),Z7095,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3418⟩,⟨⟨(R u65 Z449 65),(R (R Z5205 u84 84) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1536 94),(R Z6588 u46 46),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2801 u86 86),(R Z7233 u44 44),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3701⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R Z5370 u86 86),(R (R Z695 u30 30) u46 46),(R (R Z695 u30 30) u46 46)⟩,⟨(R u104 (R u98 Z1951 98) 104),Z6758,(R u104 (R u98 Z1951 98) 104),(R u104 (R u98 Z1951 98) 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7599,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R Z3998 u72 72)⟩,⟨⟨Z961,Z5599,Z961,Z961⟩,⟨Z2230,Z6908,Z2230,Z2230⟩,⟨(R u94 Z3219 94),(R (R Z7844 u44 44) u46 46),(R u94 Z3219 94),(R u94 Z3219 94)⟩,Z4542⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4768 u72 72) u84 84) u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1048,(R (R Z5819 u106 106) u112 112),Z1048,Z1048⟩,⟨Z2344,Z6976,Z2344,Z2344⟩,(R u127 Z3257 127)⟩,⟨⟨Z262,(R Z5080 u86 86),Z262,Z262⟩,⟨Z1370,Z6168,Z1370,Z1370⟩,⟨(R u113 Z2635 113),Z7144,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3506⟩,⟨⟨(R u79 Z550 79),(R Z5245 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z6667,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2859,(R Z7285 u44 44),Z2859,Z2859⟩,Z3762⟩,⟨⟨(R u15 Z739 15),(R (R Z5424 u90 90) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z2009 104),(R Z6814 u46 46),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3092 u44 44),(R Z7662 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4792 u72 72) u86 86) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1153 u24 24),Z6008,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7026,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z309 15),(R Z5113 u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1401,Z6246,Z1401,Z1401⟩,⟨(R u49 Z2719 49),Z7172,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3575⟩,⟨⟨(R u76 Z609 76),(R (R Z5303 u84 84) u112 112),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1791,Z6716,Z1791,Z1791⟩,⟨(R u49 Z2929 49),Z7342,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3829⟩,⟨⟨(R u15 Z761 15),(R (R Z5514 u90 90) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2102,(R Z6870 u46 46),Z2102,Z2102⟩,⟨(R Z3123 u116 116),Z7775,(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4825 u72 72) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),Z6078,(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88),(R u88 (R (R (R Z1234 u72 72) u84 84) u86 86) 88)⟩,⟨(R u113 Z2527 113),Z7045,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3357⟩,⟨⟨Z406,Z5192,Z406,Z406⟩,⟨(R u94 Z1478 94),Z6416,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2768,(R Z7199 u116 116),Z2768,Z2768⟩,Z3656⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5336 u86 86) u90 90) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1896,Z6740,Z1896,Z1896⟩,⟨Z2981,Z7460,Z2981,Z2981⟩,Z3874⟩,⟨⟨Z864,(R Z5565 u90 90),Z864,Z864⟩,⟨(R (R (R Z2162 u34 34) u44 44) u46 46),Z6889,(R (R (R Z2162 u34 34) u44 44) u46 46),(R (R (R Z2162 u34 34) u44 44) u46 46)⟩,⟨Z3182,(R (R Z7812 u46 46) u116 116),Z3182,Z3182⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5060 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1296,Z6138,Z1296,Z1296⟩,⟨(R u113 Z2572 113),(R Z7103 u46 46),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3455⟩,⟨⟨Z459,(R (R Z5215 u84 84) u106 106),Z459,Z459⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6598,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2805 u86 86),Z7237,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3707⟩,⟨⟨(R u94 Z703 94),(R Z5388 u86 86),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u98 Z1955 98),Z6762,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u63 Z3024 63),Z7606,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4030 u72 72)⟩,⟨⟨(R Z967 u84 84),(R (R Z5634 u106 106) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2241,Z6915,Z2241,Z2241⟩,⟨Z3224,(R Z7848 u44 44),Z3224,Z3224⟩,Z4626⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4773 u72 72) u84 84),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z1071 u86 86),(R (R Z5849 u106 106) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2383,Z6980,Z2383,Z2383⟩,Z3264⟩,⟨⟨Z270,(R (R Z5084 u86 86) u112 112),Z270,Z270⟩,⟨Z1381,Z6200,Z1381,Z1381⟩,⟨Z2656,Z7150,Z2656,Z2656⟩,Z3525⟩,⟨⟨(R u76 Z594 76),(R (R Z5261 u84 84) u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6691 u46 46) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7289 u46 46),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3771⟩,⟨⟨(R u79 Z744 79),(R Z5447 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u104 (R Z2077 u100 100) 104) u112 112),Z6823,(R (R u104 (R Z2077 u100 100) 104) u112 112),(R (R u104 (R Z2077 u100 100) 104) u112 112)⟩,⟨Z3100,(R Z7675 u116 116),Z3100,Z3100⟩,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4798 u72 72) u86 86),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u88 Z1159 88),Z6023,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z7030 u44 44),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z343 79),Z5129,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1409,Z6272,Z1409,Z1409⟩,⟨(R u113 Z2733 113),Z7179,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3589⟩,⟨⟨(R u76 Z613 76),(R (R Z5309 u84 84) u112 112),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6725,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2946 113),Z7376,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3842⟩,⟨⟨(R u15 Z768 15),(R Z5531 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2108,(R (R Z6875 u44 44) u116 116),Z2108,Z2108⟩,⟨(R u63 Z3128 63),(R (R Z7788 u44 44) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4314 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4855 u72 72) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1242,(R Z6088 u46 46),Z1242,Z1242⟩,⟨(R u113 Z2533 113),Z7051,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3380⟩,⟨⟨(R u1 Z424 1),(R (R Z5196 u84 84) u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u94 Z1482 94),(R Z6477 u46 46),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2773,Z7219,Z2773,Z2773⟩,Z3666⟩,⟨⟨(R u79 Z660 79),(R Z5341 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1918 u97 97),Z6746,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2986,(R Z7487 u116 116),Z2986,Z2986⟩,Z3885⟩,⟨⟨Z889,(R Z5578 u90 90),Z889,Z889⟩,⟨(R Z2212 u44 44),(R Z6897 u46 46),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z3202 u30 30) u46 46),Z7817,(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5066 u84 84) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1303,Z6148,Z1303,Z1303⟩,⟨(R u113 Z2576 113),Z7109,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3464⟩,⟨⟨(R Z480 u12 12),(R (R Z5224 u84 84) u90 90),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6611 u44 44),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z2814 63),(R Z7261 u46 46),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3719⟩,⟨⟨(R u94 Z711 94),(R (R (R Z5399 u86 86) u106 106) u112 112),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u104 (R u98 Z1963 98) 104),Z6773,(R u104 (R u98 Z1963 98) 104),(R u104 (R u98 Z1963 98) 104)⟩,⟨(R u127 Z3049 127),(R Z7620 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4130⟩,⟨⟨Z974,(R Z5690 u106 106),Z974,Z974⟩,⟨Z2312,(R Z6929 u116 116),Z2312,Z2312⟩,(R u63 Z3238 63),(R Z4694 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21345 ok21345)
