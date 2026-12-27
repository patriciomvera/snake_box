import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s35672 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457297) (lf 1098986070614114316) (lf 57349)) (node (lf 8486322021408760414342) (lf 900814488306286608) (lf 936846586007912498) (lf 8486322021408760414342)) (node (lf 981897982089117834) (lf 100067235512366) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990851) (lf 122605479329812) (lf 1990851) (lf 1990851))) (node (node (lf 11476885643) (lf 3195211) (lf 846758099712180244) (lf 11476885643)) (node (lf 1433647) (lf 981902372551442448) (lf 1098986073835339836) (lf 1433647)) (node (lf 132506252353743) (lf 138551887888456) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040943823) (lf 122607492759602) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237139) (lf 3342709) (lf 9002812838871671652388) (lf 1237139)) (node (lf 9076653868811560468630) (lf 8265123215508996046876) (lf 8117504252211544850506) (lf 9076653868811560468630)) (node (lf 48934106587207) (lf 1117024657037197376) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135041812513980628) (lf 122608834773062) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 221199) (lf 131952334995520) (lf 936839987864404006) (lf 221199)) (node (lf 4362575905) (lf 9150539916047970631720) (lf 4362575905) (lf 4362575905)) (node (lf 6510321693) (lf 9150666042126304673878) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792886373586534460) (lf 1098999263142862940) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1204359) (lf 3260709) (lf 990868891083964428) (lf 1204359)) (node (lf 12416524453) (lf 1116988373152940048) (lf 846777891995222072) (lf 12416524453)) (node (lf 12249124504285802479628) (lf 900815587818078254) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7047274535) (lf 1004413778584485924) (lf 7047274535) (lf 7047274535))) (node (node (lf 85771370446980) (lf 3342675) (lf 909808495569223700) (lf 85771370446980)) (node (lf 7583686701) (lf 756690503600504860) (lf 1098981670956761148) (lf 7583686701)) (node (lf 102158438002440724053245970) (lf 138553095848026) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753663541456) (lf 107764756766780) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 101165808402580) (lf 3408255) (lf 891820489365307428) (lf 101165808402580)) (node (lf 94905178124558541550665770) (lf 8264916056523206393896) (lf 990906274210873424) (lf 94905178124558541550665770)) (node (lf 48934106603593) (lf 9298122893429356281928) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 990902975072010314) (lf 16577650871) (lf 16577650871))) (node (node (lf 8191210140627507527822) (lf 981901280086278228) (lf 7453331375972059414570) (lf 8191210140627507527822)) (node (lf 1026937276495052932) (lf 8855220876281263800364) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139103053717661) (lf 738667311078342668) (lf 139103053717661) (lf 139103053717661)) (node (lf 1056879) (lf 666609716570521612) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11074117765) (lf 3309875) (lf 9002749779680795328532) (lf 11074117765)) (node (lf 8633913990596238000266) (lf 954863182198259728) (lf 891813888537444408) (lf 8633913990596238000266)) (node (lf 113813078204559) (lf 8855446057362144362542) (lf 113813078204559) (lf 113813078204559)) (node (lf 108807751488355205487820840) (lf 107763280371750) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5435957261) (lf 3178845) (lf 9003001981259928535060) (lf 5435957261)) (node (lf 7583834129) (lf 136349911810076) (lf 111063828594762) (lf 7583834129)) (node (lf 1744981) (lf 9150593966940080570422) (lf 1744981) (lf 1744981)) (node (lf 111830139851395719213236274) (lf 111063829307466) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 33537319477269) (lf 900827138327379996) (lf 945846088681275428) (lf 33537319477269)) (node (lf 9224227823600260169882) (lf 116559507521576) (lf 134148204101720) (lf 9224227823600260169882)) (node (lf 67626206978123) (lf 8855401038958056620110) (lf 67626206978123) (lf 67626206978123)) (node (lf 140754200477940) (lf 122609505992784) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1400995) (lf 1080983770423492698) (lf 945849387216158762) (lf 1400995)) (node (lf 8486466157489772093634) (lf 927836086473326636) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1843297) (lf 1004418175020449804) (lf 1843297) (lf 1843297)) (node (lf 2023647) (lf 882796795825274892) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1384583) (lf 3375425) (lf 9002812830075578630164) (lf 1384583)) (node (lf 7315365933) (lf 1080973869248479248) (lf 101162049798200) (lf 7315365933)) (node (lf 62128917192783) (lf 131953878499386) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930667) (lf 122608701227050) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1220629) (lf 3178857) (lf 9002758795676143108132) (lf 1220629)) (node (lf 8929061901273685835922) (lf 9298059818845317169180) (lf 13154222168) (lf 8929061901273685835922)) (node (lf 134705007206611) (lf 981897974504865856) (lf 134705007206611) (lf 134705007206611)) (node (lf 112434676557187077582389332) (lf 13154189407) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 103914654638221) (lf 1597504) (lf 828753596807315494) (lf 103914654638221)) (node (lf 139100906021021) (lf 1008898681950699560) (lf 139100906021021) (lf 139100906021021)) (node (lf 9224371956382669815962) (lf 8265123246295321624660) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 120959097602136) (lf 16980598971) (lf 16980598971))) (node (node (lf 1368103) (lf 783718697226534928) (lf 1098986073164251186) (lf 1368103)) (node (lf 13490512069) (lf 8265096202707324796972) (lf 13490512069) (lf 13490512069)) (node (lf 843877) (lf 1004396185324437524) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 9002839847275296391180) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 548869) (lf 3227925) (lf 7748569336651822268428) (lf 548869)) (node (lf 31338833174565) (lf 981879282806915088) (lf 945853785262669874) (lf 31338833174565)) (node (lf 6241787979) (lf 113261375242286) (lf 6241787979) (lf 6241787979)) (node (lf 7852597349) (lf 81370840555540) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3457357) (lf 891820488291565588) (lf 1155085)) (node (lf 61026049810471) (lf 1135024762163740688) (lf 909830485801779260) (lf 61026049810471)) (node (lf 131955422773448) (lf 136353267253326) (lf 131955422773448) (lf 131955422773448)) (node (lf 16040714415) (lf 1004406083345154104) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282159251) (lf 3473785) (lf 7674674287159932289060) (lf 12282159251)) (node (lf 66524279136297) (lf 9150593952646429409308) (lf 111057654448202) (lf 66524279136297)) (node (lf 47834326425623) (lf 8043708267617806041160) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 122608834904134) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319055) (lf 981894683016511560) (lf 990883184466690086) (lf 1319055)) (node (lf 680003) (lf 8855401018067335692328) (lf 680003) (lf 680003)) (node (lf 68725718556701) (lf 9298167939321234718810) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719069) (lf 134153237332072) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335443) (lf 3211559) (lf 6125057704176870785044) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 524304) (lf 909834889216999480) (lf 90068884478223274941366282)) (node (lf 61028197556295) (lf 1008901980485582894) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911015) (lf 90166329540644) (lf 16040911015) (lf 16040911015))) (node (node (lf 94568470126724) (lf 3473751) (lf 936830093333495828) (lf 94568470126724)) (node (lf 4362461201) (lf 9150341751067296202780) (lf 1098981670956892220) (lf 4362461201)) (node (lf 133605092925651) (lf 136355548954736) (lf 133605092925651) (lf 133605092925651)) (node (lf 140753663541456) (lf 103360469073980) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 6107389979) (lf 107213926793232) (lf 107763146096676) (lf 6107389979)) (node (lf 103916399648923) (lf 783718698434543656) (lf 1098992666073170000) (lf 103916399648923)) (node (lf 66526426882121) (lf 8855446071655795523656) (lf 66526426882121) (lf 66526426882121)) (node (lf 70926621122649) (lf 111057922941002) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 4362346513) (lf 1080980471888609364) (lf 909834888277475370) (lf 4362346513)) (node (lf 47833655336967) (lf 11543248940) (lf 47833655336967) (lf 47833655336967)) (node (lf 1135030266232520860) (lf 1004403881369075724) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1007711) (lf 6125057699778824273932) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13221798021) (lf 3424567) (lf 9002758786880050085908) (lf 13221798021)) (node (lf 4094009387) (lf 113254932676624) (lf 909828286778523704) (lf 4094009387)) (node (lf 8191291231262545068174) (lf 12214337590) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 108807751488355205353373736) (lf 1004417077253636134) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 5570207763) (lf 3318163) (lf 6567788577942053109796) (lf 5570207763)) (node (lf 32439284424723) (lf 9150404801462079504412) (lf 114362363347024) (lf 32439284424723)) (node (lf 64327672045651) (lf 981886979388473402) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662515) (lf 114362363404368) (lf 16443662515) (lf 16443662515))) (node (node (lf 51131384569869) (lf 11275624488) (lf 990882084955062308) (lf 51131384569869)) (node (lf 68723839311931) (lf 131952670539816) (lf 134148204101736) (lf 68723839311931)) (node (lf 104576584825608357357895706) (lf 8855419053356566134862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140754200477880) (lf 1099000918584492112) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10773348923201055662114) (lf 1117015865977405536) (lf 1098971775352274986) (lf 10773348923201055662114)) (node (lf 8486466157489704943750) (lf 1008900880973955116) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 106390194929471084095537232) (lf 990868890211549196) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445859000902036996286) (lf 765688909446594572) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1646761) (lf 3506497) (lf 7674674278363839266836) (lf 1646761)) (node (lf 59926403915789) (lf 963883575726948368) (lf 990893080339775544) (lf 59926403915789)) (node (lf 7583965257) (lf 13825065024) (lf 7583965257) (lf 7583965257)) (node (lf 7584194605) (lf 1004423674591936554) (lf 7584194605) (lf 7584194605))) (node (node (lf 1243039678052057092) (lf 3342697) (lf 7674611236765148987428) (lf 1243039678052057092)) (node (lf 93696104730989123407855638) (lf 8265069172313467502620) (lf 1098999268511744092) (lf 93696104730989123407855638)) (node (lf 134704470319253) (lf 981901273039798336) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936103172250566740) (lf 14966882412) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 121506572181645) (lf 14362894422) (lf 882808892198191142) (lf 121506572181645)) (node (lf 138551150198940) (lf 7822320299542938452008) (lf 138551150198940) (lf 138551150198940)) (node (lf 68725987057755) (lf 8855446078252865290324) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 6980100184) (lf 16846250171) (lf 16846250171))) (node (node (lf 88859811120685952419553314) (lf 900812289282998288) (lf 8117459203021131530290) (lf 88859811120685952419553314)) (node (lf 1663051) (lf 8043744281021662281772) (lf 1663051) (lf 1663051)) (node (lf 942187) (lf 107762072412180) (lf 942187) (lf 942187)) (node (lf 17249018081) (lf 8117414146134136815628) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 286739) (lf 3391773) (lf 936825695555420172) (lf 286739)) (node (lf 57728185999399) (lf 1135001672419213328) (lf 990889781536456754) (lf 57728185999399)) (node (lf 6241738765) (lf 123156980039726) (lf 6241738765) (lf 6241738765)) (node (lf 7852564517) (lf 1098959680724262932) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957921293) (lf 3457359) (lf 107762072354836) (lf 24740957921293)) (node (lf 855780147877691534) (lf 1080987063388209168) (lf 8117504244514963456060) (lf 855780147877691534)) (node (lf 1728595) (lf 131955623329876) (lf 1728595) (lf 1728595)) (node (lf 7584211053) (lf 105015709204536) (lf 7584211053) (lf 7584211053))) (node (node (lf 14429905047) (lf 3219847) (lf 828752498369429540) (lf 14429905047)) (node (lf 1405189058732695592) (lf 6420241649148895789096) (lf 1098989367538319434) (lf 1405189058732695592)) (node (lf 135804116164759) (lf 8265096218100487585864) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130803) (lf 1099000917913403462) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269903) (lf 1135017070347386952) (lf 882803394908405802) (lf 1269903)) (node (lf 1728707) (lf 9150666016837537234984) (lf 1728707) (lf 1728707)) (node (lf 139103322218715) (lf 9298240000213807661152) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153060609606975708) (lf 6124985642184786214924) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 882795696850501652) (lf 1409392645)) (node (lf 129204361732267) (lf 14362001424) (lf 990899682509815864) (lf 129204361732267)) (node (lf 100949364644900102929432590) (lf 8043681231726390607918) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1108016365720617126) (lf 90166933577764) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5301723147) (lf 3277145) (lf 945837292588253204) (lf 5301723147)) (node (lf 3020234769) (lf 8264925057125391384604) (lf 108864805208134) (lf 3020234769)) (node (lf 133604958691475) (lf 1008906378532094006) (lf 133604958691475) (lf 133604958691475)) (node (lf 8255348851) (lf 105015977803836) (lf 8255348851) (lf 8255348851))) (node (node (lf 14698127515) (lf 113260637044752) (lf 1098986072224727076) (lf 14698127515)) (node (lf 102816351084699) (lf 8264925063722461151272) (lf 1098993765584666706) (lf 102816351084699)) (node (lf 66526963769417) (lf 9298276015816687157320) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 945870277333106768) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15100813469) (lf 1008923977362178134) (lf 107763548913706) (lf 15100813469)) (node (lf 98531217785703672605851654) (lf 131952938975276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 794719) (lf 122608700981260) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 882795696313630732) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1237127) (lf 3359035) (lf 882803393432010772) (lf 1237127)) (node (lf 24741897609229) (lf 131948912050192) (lf 936849884542795832) (lf 24741897609229)) (node (lf 1712209) (lf 119858981978166) (lf 1712209) (lf 1712209)) (node (lf 7315742763) (lf 105014501376038) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 3473761) (lf 7305658340891777351716) (lf 12013707411)) (node (lf 102816619585683) (lf 1080949679992602652) (lf 1098992671441977424) (lf 102816619585683)) (node (lf 51133264076821) (lf 954873077803057216) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315699) (lf 122609640964178) (lf 16846315699) (lf 16846315699))) (node (node (lf 86322065875085) (lf 1080956280485314600) (lf 1098968476817391652) (lf 86322065875085)) (node (lf 35738221912093) (lf 8264961092519480180776) (lf 35738221912093) (lf 35738221912093)) (node (lf 138003542139083) (lf 9150666037728258162766) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615723) (lf 1004423677276291154) (lf 8389615723) (lf 8389615723))) (node (node (lf 95119098552453) (lf 85766202163216) (lf 891820490304831538) (lf 95119098552453)) (node (lf 57730333745223) (lf 7822320301741961707564) (lf 57730333745223) (lf 57730333745223)) (node (lf 106390194929471083827036192) (lf 105012756578316) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067553) (lf 801717706734059532) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2885902347) (lf 3211591) (lf 828743702276407316) (lf 2885902347)) (node (lf 103915460059277) (lf 1117005965339246608) (lf 1098979471933669432) (lf 103915460059277)) (node (lf 7583965201) (lf 15033172032) (lf 7583965201) (lf 7583965201)) (node (lf 1957999) (lf 1098971775352168490) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 3285391) (lf 882803394505752612) (lf 14295408787)) (node (lf 135802102669491) (lf 7896161312436369653788) (lf 7674755370644922777670) (lf 135802102669491)) (node (lf 134704470204565) (lf 981902372551442496) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028069) (lf 909835982755938374) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8117288054694580748428) (lf 16643981379) (lf 945863685028069414) (lf 8117288054694580748428)) (node (lf 532543) (lf 9150485872852442087464) (lf 532543) (lf 532543)) (node (lf 51133398294557) (lf 9298276022413756923988) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 14966161496) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 96218610196615) (lf 1008898681950502928) (lf 7748542335944778924082) (lf 96218610196615)) (node (lf 6107521035) (lf 8265123224305089069100) (lf 6107521035) (lf 6107521035)) (node (lf 1990885) (lf 909808494965243924) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 891820487754694668) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 76972793987084) (lf 1204357)) (node (lf 7046897705) (lf 954858784151683088) (lf 7453331383668640809016) (lf 7046897705)) (node (lf 7315529741) (lf 8855256906177794457646) (lf 7315529741) (lf 7315529741)) (node (lf 134155788124324) (lf 107763146154020) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 80999653353768227677749252) (lf 3195219) (lf 1098986071150985236) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 1135039055815114768) (lf 945859281747066940) (lf 8781505959233624260750)) (node (lf 63228026216531) (lf 138552827412566) (lf 63228026216531) (lf 63228026216531)) (node (lf 7584194665) (lf 105015709368376) (lf 7584194665) (lf 7584194665))) (node (node (lf 1319061) (lf 3506557) (lf 846766895805202468) (lf 1319061)) (node (lf 16711622825) (lf 774711499179786280) (lf 990906273405534288) (lf 16711622825)) (node (lf 1108007568553951382) (lf 8043744296414825070664) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880279) (lf 1004418179181199434) (lf 16577880279) (lf 16577880279))) (node (node (lf 1564823) (lf 1080977171206242382) (lf 882806693443338282) (lf 1564823)) (node (lf 1026937276696404162) (lf 7600842279266732589100) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 139103053766813) (lf 14966882367) (lf 139103053766813) (lf 139103053766813)) (node (lf 1139548161054572732) (lf 882786900220477452) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1220741) (lf 3244337) (lf 7748371182666264117268) (lf 1220741)) (node (lf 129205167055019) (lf 16643981328) (lf 7453376419664914595896) (lf 129205167055019)) (node (lf 131405666967751) (lf 8855401021365870575662) (lf 131405666967751) (lf 131405666967751)) (node (lf 66528037642281) (lf 1004396186532397094) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11745222791) (lf 3391835) (lf 81371108933652) (lf 11745222791)) (node (lf 7583670289) (lf 116558702215196) (lf 936859786321461322) (lf 7583670289)) (node (lf 8043744303020015894674) (lf 8043744286519220420662) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986896947) (lf 1099000917242314812) (lf 7986896947) (lf 7986896947))) (node (node (lf 14698111115) (lf 123158389325840) (lf 8117504231320823922724) (lf 14698111115)) (node (lf 7010609527555859234970) (lf 102265856147496) (lf 120953527566424) (lf 7010609527555859234970)) (node (lf 12691900403601495457864) (lf 8855392031758801862734) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 113643749955258445145505848) (lf 122609505861712) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 352291) (lf 1135024766928781398) (lf 909820590197129258) (lf 352291)) (node (lf 127007486189767) (lf 7379517379178834346028) (lf 127007486189767) (lf 127007486189767)) (node (lf 1843423) (lf 1004413776973873164) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 7748371178268217606156) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355835527) (lf 3178813) (lf 7748434233061047418900) (lf 13355835527)) (node (lf 4094009381) (lf 954873077803057168) (lf 945857083797553208) (lf 4094009381)) (node (lf 5436465169) (lf 12482773050) (lf 5436465169) (lf 5436465169)) (node (lf 16846250187) (lf 1099000915765919782) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013756563) (lf 3162467) (lf 747687704002871332) (lf 12013756563)) (node (lf 837769598262853778) (lf 7896107269240841109532) (lf 115461875138642) (lf 837769598262853778)) (node (lf 12544200349672429731860) (lf 1080973869248479296) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 68727597867123) (lf 120959433957468) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 121506572230797) (lf 1080958476085649452) (lf 9002812839971183280166) (lf 121506572230797)) (node (lf 11658900736126696767532) (lf 7896044225443127574568) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 9224371956933029675210) (lf 8265105231896812109908) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 115455969452114) (lf 8255135803) (lf 8255135803))) (node (node (lf 1026915284316102818) (lf 1008892084880637968) (lf 107764085620786) (lf 1026915284316102818)) (node (lf 1477237858288345158) (lf 9150485875051465343020) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 1013431976714698912) (lf 1098955282677751820) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658034753) (lf 7748461250260765179916) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 11476770955) (lf 3342663) (lf 7305757411287486660628) (lf 11476770955)) (node (lf 95119165653132) (lf 1008922871206674448) (lf 945863686504464444) (lf 95119165653132)) (node (lf 62128917192721) (lf 116561655005256) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194347) (lf 122608701292594) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295408773) (lf 3178869) (lf 7748434241857140441124) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 8043744272225569259548) (lf 936857580050448454) (lf 7010591510958326464662)) (node (lf 1098995421161226388) (lf 1135026961187029056) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9298276040563618513108) (lf 945864779774967878) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8117414157133615890572) (lf 1080963977066709046) (lf 1098986072358944806) (lf 8117414157133615890572)) (node (lf 1564859) (lf 8855364989270316662824) (lf 1564859) (lf 1564859)) (node (lf 6510321749) (lf 9298140915524447191126) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672658419804) (lf 120953259155548) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 100617059360903) (lf 783720896249823248) (lf 9002920932959310135346) (lf 100617059360903)) (node (lf 120410416439435) (lf 9150593961442522431532) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990887) (lf 945837291984273428) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 107761535483916) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 90117) (lf 3490065) (lf 891789697939456012) (lf 90117)) (node (lf 8486322024707295297670) (lf 927836086473162768) (lf 9002947954557074407474) (lf 8486322024707295297670)) (node (lf 1053955576127045770) (lf 102266258800686) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8929278100447367282850) (lf 990873288258060308) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624369291) (lf 3244363) (lf 8117414150532183326740) (lf 13624369291)) (node (lf 3154468903) (lf 1008923970718318608) (lf 7674737350748855124028) (lf 3154468903)) (node (lf 132506252353737) (lf 119860592590926) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040943791) (lf 1098976173398417458) (lf 16040943791) (lf 16040943791))) (node (node (lf 1237127) (lf 3252619) (lf 882806693040685092) (lf 1237127)) (node (lf 1515577) (lf 8855419025868775440412) (lf 936859780147445834) (lf 1515577)) (node (lf 65426915254343) (lf 1135039055815114816) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135043461982748884) (lf 990900776048754758) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 86441664369572614215221262) (lf 927851487487967304) (lf 936839988938145830) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 9298113868637915480104) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 68725987057693) (lf 9298239994716249522262) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 1099000919389798492) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1204363) (lf 3309861) (lf 76973062553612) (lf 1204363)) (node (lf 101166412513444) (lf 1135002771930857488) (lf 846777892263657528) (lf 101166412513444)) (node (lf 1495254456089575436) (lf 954858784151830574) (lf 1495254456089575436) (lf 1495254456089575436)) (node (lf 7449927751) (lf 936838888822538276) (lf 7449927751) (lf 7449927751))) (node (node (lf 94567463469188) (lf 3424597) (lf 9002920916466635718676) (lf 94567463469188)) (node (lf 4362461225) (lf 7379454319987958022172) (lf 990895279094595644) (lf 4362461225)) (node (lf 102158438020455122562727954) (lf 131956428636256) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17181843694) (lf 1004411581171810364) (lf 17181843694) (lf 17181843694))) (node (node (lf 1269787) (lf 3441023) (lf 909834887874822180) (lf 1269787)) (node (lf 94905178124558541550665754) (lf 9150359772062875484200) (lf 990906274479308880) (lf 94905178124558541550665754)) (node (lf 66526426882133) (lf 8265123239698251857992) (lf 66526426882133) (lf 66526426882133)) (node (lf 9150697582724241866934) (lf 1004423676739420234) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 2214830097) (lf 1008922871206674467) (lf 846770195413827626) (lf 2214830097)) (node (lf 1630279) (lf 9150368781461153497132) (lf 1630279) (lf 1630279)) (node (lf 1135030266232520916) (lf 1004393985764278284) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056863) (lf 666609717644263436) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221601413) (lf 3326259) (lf 6936723450620822208532) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 1080963973643681808) (lf 7674755362948341383224) (lf 8633913991695749628042)) (node (lf 131405532717199) (lf 9150593962542034059310) (lf 131405532717199) (lf 131405532717199)) (node (lf 108807456308923179341512744) (lf 122608701194278) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10035389081661512728588) (lf 3244381) (lf 81371109064724) (lf 10035389081661512728588)) (node (lf 11216124835161132335144) (lf 138548935098396) (lf 111063828627530) (lf 11216124835161132335144)) (node (lf 51133264076883) (lf 9150666024534118629430) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577896691) (lf 111063828521034) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537050976269) (lf 927848736091652124) (lf 90166933520420) (lf 33537050976269)) (node (lf 1548349) (lf 117659019165736) (lf 120953527664732) (lf 1548349)) (node (lf 51133398212635) (lf 9150548944137946316878) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315284664) (lf 114356457824336) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1466531) (lf 1117012567442522202) (lf 93465736839210) (lf 1466531)) (node (lf 7896134315035445444742) (lf 954857684640202796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 53332555800657) (lf 105012756414476) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023615) (lf 747674510937079820) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1646727) (lf 3408193) (lf 882806691966943252) (lf 1646727)) (node (lf 7315234829) (lf 1117002666804314128) (lf 101162318233656) (lf 7315234829)) (node (lf 53331750412305) (lf 136351925076026) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389501035) (lf 1004411579963850794) (lf 8389501035) (lf 8389501035))) (node (node (lf 1243008891726479364) (lf 3211625) (lf 6567806592340562624548) (lf 1243008891726479364)) (node (lf 1499191) (lf 7822347314543632957468) (lf 134153572876376) (lf 1499191)) (node (lf 121510330785941) (lf 1008919572671742016) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250681428) (lf 14966882408) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 121506840682637) (lf 13423370312) (lf 828753597881057318) (lf 121506840682637)) (node (lf 139100905906333) (lf 1080956277062369320) (lf 139100905906333) (lf 139100905906333)) (node (lf 1810525) (lf 8855419056655101018196) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 120952655151192) (lf 16846315739) (lf 16846315739))) (node (node (lf 30239724216359) (lf 11274616848) (lf 7674737345251296985138) (lf 30239724216359)) (node (lf 14027399367) (lf 8855392013067104190508) (lf 14027399367) (lf 14027399367)) (node (lf 942181) (lf 1004400583371014164) (lf 942181) (lf 942181)) (node (lf 17249050865) (lf 882808890453360652) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 90119) (lf 3277077) (lf 936825694213242892) (lf 90119)) (node (lf 57727112241189) (lf 1008900880973791248) (lf 9002956961756329164850) (lf 57727112241189)) (node (lf 7315529803) (lf 116559910174766) (lf 7315529803) (lf 7315529803)) (node (lf 7047258149) (lf 81371108990996) (lf 7047258149) (lf 7047258149))) (node (node (lf 1140957195) (lf 3359055) (lf 909834886801080340) (lf 1140957195)) (node (lf 96218744414351) (lf 1008926169741606928) (lf 9002920938456868274236) (lf 96218744414351)) (node (lf 131956429430990) (lf 117661971955796) (lf 131956429430990) (lf 131956429430990)) (node (lf 8855513644349823500462) (lf 107764488331320) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429642899) (lf 3506553) (lf 7748461263454904713252) (lf 14429642899)) (node (lf 66524816023593) (lf 9298167905236374257692) (lf 990902975675990090) (lf 66524816023593)) (node (lf 103367511432038939215151126) (lf 8265069196502723313736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 108858899685446) (lf 8121147447) (lf 8121147447))) (node (node (lf 1564833) (lf 1008916278633300040) (lf 91266713714726) (lf 1564833)) (node (lf 1614019) (lf 9150548923247225389096) (lf 1614019) (lf 1614019)) (node (lf 8389369885) (lf 9298239996915272777818) (lf 8389369885) (lf 8389369885)) (node (lf 141304224719037) (lf 134148204068959) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597587) (lf 3162411) (lf 6567779561946705330196) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 13422362640) (lf 936856486981271608) (lf 90068884532266470469812234)) (node (lf 43435743043599) (lf 1080959575597252654) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577781959) (lf 990882084351082532) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3539287) (lf 9002947938064399990804) (lf 1171471)) (node (lf 7583834159) (lf 6420241642551826022428) (lf 1098981670956924988) (lf 7583834159)) (node (lf 118211795902611) (lf 138554572243056) (lf 118211795902611) (lf 118211795902611)) (node (lf 17181843664) (lf 122608163684412) (lf 17181843664) (lf 17181843664))) (node (node (lf 10537361555) (lf 1335312) (lf 990899681167638564) (lf 10537361555)) (node (lf 138001394393267) (lf 7379481348182792060968) (lf 1098992666073202768) (lf 138001394393267)) (node (lf 53332287332425) (lf 9150593976835685220424) (lf 53332287332425) (lf 53332287332425)) (node (lf 66528306077785) (lf 122609103372362) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6509830161) (lf 1117009268907638868) (lf 936856486041747498) (lf 6509830161)) (node (lf 47834057990151) (lf 109962706092076) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135028616763703452) (lf 1004406080392364044) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 115457138689183988937637950) (lf 6272631652368769122316) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1105927) (lf 3211577) (lf 6936741465019331723284) (lf 1105927)) (node (lf 3020251149) (lf 116553870213136) (lf 909828287046959160) (lf 3020251149)) (node (lf 8781650092566125297806) (lf 109963377180726) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1925227) (lf 1004418176765280294) (lf 1925227) (lf 1925227))) (node (node (lf 5570453523) (lf 3375457) (lf 6789149506826970382372) (lf 5570453523)) (node (lf 11289668611578869858322) (lf 900805692213428252) (lf 990906280384888912) (lf 11289668611578869858322)) (node (lf 51132995624981) (lf 1116994970222854202) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880275) (lf 122609506746448) (lf 16577880275) (lf 16577880275))) (node (node (lf 85837127663781805736280084) (lf 11274838056) (lf 9003001990056021557284) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 136350717116456) (lf 33539064438813) (lf 33539064438813)) (node (lf 121510733439179) (lf 9298140911126400680014) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754200461496) (lf 115461539430482) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 88255274378863047984037892) (lf 1135030264486920288) (lf 882806693980209202) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 1080958476085624876) (lf 1646665) (lf 1646665)) (node (lf 106389051217826615441096736) (lf 1004423672578670604) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105473) (lf 765688909715030028) (lf 2105473) (lf 2105473)))) (node (node (node (lf 109962438164612) (lf 3522881) (lf 7748461254658811691028) (lf 109962438164612)) (node (lf 59927477723149) (lf 981897974504865808) (lf 9003002001051137835064) (lf 59927477723149)) (node (lf 5436416017) (lf 14227767360) (lf 5436416017) (lf 5436416017)) (node (lf 8389501029) (lf 105014769844266) (lf 8389501029) (lf 8389501029))) (node (node (lf 10182981046450943836164) (lf 3178861) (lf 765702102512386084) (lf 10182981046450943836164)) (node (lf 93696104730989123407757334) (lf 8855364982673246896156) (lf 13154222184) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 1008922871206674496) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028083) (lf 134153573490804) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 121508719730837) (lf 14631329882) (lf 846767996390572070) (lf 121508719730837)) (node (lf 1135011022429847708) (lf 7896107275837910876200) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 53332555816989) (lf 9150593983432754987092) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 14966128728) (lf 16846119099) (lf 16846119099))) (node (node (lf 88859811084653856798556166) (lf 927833887449874448) (lf 891810589734125618) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 8265105209906579554348) (lf 6107553867) (lf 6107553867)) (node (lf 106994141370981130044981282) (lf 122608701046804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 846753702739410956) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490077) (lf 9002947933666353479692) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 11677319184) (lf 9003001997752602951730) (lf 3825541157)) (node (lf 7315480589) (lf 131953073193006) (lf 7315480589) (lf 7315480589)) (node (lf 16443547845) (lf 1099000914557960212) (lf 16443547845) (lf 16443547845))) (node (node (lf 1946296333) (lf 3490127) (lf 990899680093896724) (lf 1946296333)) (node (lf 1071961176664260774) (lf 1117015860944044048) (lf 936852083566051388) (lf 1071961176664260774)) (node (lf 50033618231379) (lf 138552693194836) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211025) (lf 122607895248952) (lf 7584211025) (lf 7584211025))) (node (node (lf 1237141) (lf 3375485) (lf 828752498637864996) (lf 1237141)) (node (lf 12416639145) (lf 94569274638376) (lf 945870276863344720) (lf 12416639145)) (node (lf 135804116066455) (lf 8855392028460266979400) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 936859779543466058) (lf 16712130791) (lf 16712130791))) (node (node (lf 1564827) (lf 954876383787122766) (lf 7674647268860702900266) (lf 1564827)) (node (lf 125908377215173) (lf 95669054717996) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709890977949) (lf 9298276029010826690656) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975676) (lf 6567707499954620760076) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 7305649324896429572116) (lf 2483134469)) (node (lf 102815948431499) (lf 14630469648) (lf 107764488405048) (lf 102815948431499)) (node (lf 114912858300615) (lf 8855337970971087274030) (lf 114912858300615) (lf 114912858300615)) (node (lf 66527500755017) (lf 90167202013220) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5301985295) (lf 3293529) (lf 9002956945263654748180) (lf 5301985295)) (node (lf 7583670313) (lf 102265050841116) (lf 990900782826750022) (lf 7583670313)) (node (lf 133605361377491) (lf 1080963973643763766) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679251) (lf 122608163848252) (lf 7852679251) (lf 7852679251))) (node (node (lf 12550627475) (lf 116561319460880) (lf 891802893152731172) (lf 12550627475)) (node (lf 138001260109995) (lf 8855220874082240544808) (lf 9003002015344788996178) (lf 138001260109995)) (node (lf 103972048137830297584173128) (lf 7896161339924160348238) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 113643749955258445950943320) (lf 1004418179583852624) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1843361) (lf 1080981569252753494) (lf 1098986072627380266) (lf 1843361)) (node (lf 98531217821732469624815622) (lf 136350985551916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 778331) (lf 891789698409218060) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 7305649320498383061004) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1368199) (lf 3391803) (lf 7305712375291212873748) (lf 1368199)) (node (lf 59926403964965) (lf 136347495432208) (lf 936849884811231288) (lf 59926403964965)) (node (lf 5436465225) (lf 123157516910646) (lf 5436465225) (lf 5436465225)) (node (lf 7181262891) (lf 91266445205542) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161191059) (lf 3490145) (lf 7453232293481722200100) (lf 14161191059)) (node (lf 133603213631667) (lf 1116978477548437532) (lf 115461874974802) (lf 133603213631667)) (node (lf 64327403610133) (lf 963880277192015936) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 13154902104) (lf 16309182643) (lf 16309182643))) (node (node (lf 103914386186389) (lf 94568939257900) (lf 882798996593393702) (lf 103914386186389)) (node (lf 68723839311917) (lf 8855256902879259574312) (lf 68723839311917) (lf 68723839311917)) (node (lf 121510733373595) (lf 9298239990318203011150) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 115461539561554) (lf 8389615707) (lf 8389615707))) (node (node (lf 125905692598437) (lf 927827290380009488) (lf 909834888814346290) (lf 125905692598437)) (node (lf 57730333810761) (lf 7896107278036934131756) (lf 57730333810761) (lf 57730333810761)) (node (lf 141302345474257) (lf 76973062479884) (lf 141302345474257) (lf 141302345474257)) (node (lf 8658067521) (lf 9002812825677532119052) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 5033517067) (lf 3227975) (lf 828743702544842772) (lf 5033517067)) (node (lf 103915460010125) (lf 1135020364117164048) (lf 891820490975920188) (lf 103915460010125)) (node (lf 62128917192777) (lf 16107044928) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211051) (lf 1004406082942500914) (lf 7584211051) (lf 7584211051))) (node (node (lf 117108525670547) (lf 3457393) (lf 7305712384087305895972) (lf 117108525670547)) (node (lf 100617327796375) (lf 8043735265026314502172) (lf 909835982286176326) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 1008923970718318656) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028053) (lf 1004413780866187334) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 8117414157133615939732) (lf 16644595832) (lf 107763280314406) (lf 8117414157133615939732)) (node (lf 516155) (lf 9298059825442386935848) (lf 516155) (lf 516155)) (node (lf 8389369947) (lf 8265123247394833252438) (lf 8389369947) (lf 8389369947)) (node (lf 68727329366077) (lf 134153237332056) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 127005338443943) (lf 1080956277062172688) (lf 909824987169898546) (lf 127005338443943)) (node (lf 58829979639883) (lf 8855419034664868462636) (lf 58829979639883) (lf 58829979639883)) (node (lf 1876163) (lf 1004413777510744084) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 909834886264209420) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 76973062422540) (lf 1335429)) (node (lf 101716168335525) (lf 963865983540641808) (lf 7674692312553558081592) (lf 101716168335525)) (node (lf 7315628045) (lf 8043618181331607306286) (lf 7315628045) (lf 7315628045)) (node (lf 1892455) (lf 122608701177892) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 3227987) (lf 891794097059708948) (lf 95118293049483)) (node (lf 3154485289) (lf 6346436651858344083484) (lf 945859282820808764) (lf 3154485289)) (node (lf 50033618214931) (lf 123159932829786) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584194641) (lf 122607895412792) (lf 7584194641) (lf 7584194641))) (node (node (lf 12416458901) (lf 3539325) (lf 8117414159328276348964) (lf 12416458901)) (node (lf 136351858475176) (lf 7379472340983537303592) (lf 114356189331536) (lf 136351858475176)) (node (lf 1108007568553853078) (lf 8265105225299742343240) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880247) (lf 111063492919370) (lf 16577880247) (lf 16577880247))) (node (node (lf 1826967) (lf 1080977173353726030) (lf 7674674290458467172394) (lf 1826967)) (node (lf 954873085387358340) (lf 7822203208151649861676) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 139103322218709) (lf 13154902111) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153060609204125884) (lf 7305577262904345001996) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 1351813) (lf 3162419) (lf 738671708655091732) (lf 1351813)) (node (lf 129204361715851) (lf 16912449552) (lf 7674737348549831868472) (lf 129204361715851)) (node (lf 114912858267791) (lf 9150548926545760272430) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129453998121) (lf 1004400584578973734) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13892706439) (lf 3473755) (lf 1098959680724205588) (lf 13892706439)) (node (lf 4362412049) (lf 119857237147676) (lf 945866985576218698) (lf 4362412049)) (node (lf 8929188018558074372242) (lf 8855401025763917086774) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255332435) (lf 108864806051910) (lf 8255332435) (lf 8255332435))) (node (node (lf 14698373275) (lf 131952334995472) (lf 936838889426518052) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 11274813480) (lf 1098999263142838360) (lf 9224227824150620029098)) (node (lf 12691900407449987498056) (lf 9150539936938691559502) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 113643749955257345633878072) (lf 990906273606893648) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 417827) (lf 1008926169741606947) (lf 936842186887659562) (lf 417827)) (node (lf 113812943986823) (lf 837764092986343468) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827035) (lf 936825694683004940) (lf 1827035) (lf 1827035)) (node (lf 2056415) (lf 738667310608580620) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208417415) (lf 3244349) (lf 801722103438393364) (lf 11208417415)) (node (lf 3020201997) (lf 963880277192015888) (lf 945857084065988664) (lf 3020201997)) (node (lf 53331750412361) (lf 109963645616186) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846250155) (lf 1004406082405629994) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161240211) (lf 3195235) (lf 8117315080136474017828) (lf 14161240211)) (node (lf 1089973376620322978) (lf 8043681221830785957916) (lf 1098993770953605202) (lf 1089973376620322978)) (node (lf 102762974726248130400632852) (lf 1117002666804314176) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867109) (lf 120959433171036) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 121508719730843) (lf 11678277678) (lf 882806693174902822) (lf 121508719730843)) (node (lf 11658900734477227884572) (lf 900812289283194920) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 8191345281055680184474) (lf 8855401042256591503444) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 122609640243282) (lf 16980599027) (lf 16980599027))) (node (node (lf 8412490009117514285188) (lf 1080949679992307728) (lf 990899682107162674) (lf 8412490009117514285188)) (node (lf 12101532535098593321030) (lf 7896134299634698403884) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1153045214564941984) (lf 1099000914021089292) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 828739303156154380) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13624254603) (lf 3424585) (lf 7453331363877431509012) (lf 13624254603)) (node (lf 103365704237196) (lf 1080980466318344208) (lf 107764756709436) (lf 103365704237196)) (node (lf 101553901350691461298454544) (lf 117661166649416) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194343) (lf 1004411580500721714) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525670533) (lf 3195253) (lf 801730899531415588) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 8265105201110486532124) (lf 936857581124190278) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1080987063388209216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135043461982863588) (lf 1004418178912763974) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 270351) (lf 1080966176089964602) (lf 7674737338654227218470) (lf 270351)) (node (lf 1564855) (lf 7896161319033439420456) (lf 1564855) (lf 1564855)) (node (lf 68725987057749) (lf 8855446079352376918102) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672658288700) (lf 122610311299164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 127005875364007) (lf 11543085072) (lf 7748569357542543196210) (lf 127005875364007)) (node (lf 129206509461643) (lf 9298167914032467279916) (lf 129206509461643) (lf 129206509461643)) (node (lf 1892547) (lf 1004418175557320724) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 990899679557025804) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 891789699013197836) (lf 155653)) (node (lf 1384489) (lf 954857684640038928) (lf 945853784188928050) (lf 1384489)) (node (lf 1053962173196812426) (lf 11677466670) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1876069) (lf 1004423673115541524) (lf 1876069) (lf 1876069))) (node (node (lf 13624500363) (lf 3342667) (lf 846758100785922068) (lf 13624500363)) (node (lf 7449468967) (lf 1080981565829988368) (lf 8117459208518689669180) (lf 7449468967)) (node (lf 1080987069898670280) (lf 123159127523406) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16040911055) (lf 1098983324385181746) (lf 16040911055) (lf 16040911055))) (node (node (lf 1499287) (lf 3424633) (lf 7305739405685070168100) (lf 1499287)) (node (lf 35737953558569) (lf 9298140883638609985564) (lf 945866979402203210) (lf 35737953558569)) (node (lf 48934106488855) (lf 1135043453861691456) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1004423676470984774) (lf 2023543) (lf 2023543))) (node (node (lf 1319067) (lf 954873085252239432) (lf 945847188192903206) (lf 1319067)) (node (lf 581699) (lf 8043744278822639026216) (lf 581699) (lf 581699)) (node (lf 8389369941) (lf 8855446081551400173658) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245757) (lf 7248609375) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1335435) (lf 3326245) (lf 1098955282677825548) (lf 1335435)) (node (lf 1400875) (lf 12214255632) (lf 9002857885863061717048) (lf 1400875)) (node (lf 1695823) (lf 963865983540789294) (lf 1695823) (lf 1695823)) (node (lf 6912794663) (lf 945846088077295652) (lf 6912794663) (lf 6912794663))) (node (node (lf 94568470126730) (lf 3359063) (lf 936830092259754004) (lf 94568470126730)) (node (lf 3154452497) (lf 7822176177757792567324) (lf 990895279363031100) (lf 3154452497)) (node (lf 102158438020456222074355730) (lf 136354475212896) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175186128) (lf 936852082962071612) (lf 16175186128) (lf 16175186128))) (node (node (lf 3959660571) (lf 3506559) (lf 936856485639094308) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 9297933724652820332584) (lf 9003002014245277368400) (lf 94905178124558541550600218)) (node (lf 53332287348809) (lf 8855419050058031251528) (lf 53332287348809) (lf 53332287348809)) (node (lf 2039929) (lf 111057654505546) (lf 2039929) (lf 2039929))) (node (node (lf 4362346525) (lf 1008922875703066708) (lf 846770195682263082) (lf 4362346525)) (node (lf 47834058006599) (lf 100067101294636) (lf 47834058006599) (lf 47834058006599)) (node (lf 1008927827197329564) (lf 1004396184787566604) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1007735) (lf 666609717912698892) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11074183301) (lf 3359031) (lf 882796796362145812) (lf 11074183301)) (node (lf 1417261) (lf 1116992771199516688) (lf 7748542339243313807416) (lf 1417261)) (node (lf 131405532684431) (lf 9150666020136072118318) (lf 131405532684431) (lf 131405532684431)) (node (lf 108807751456828358694338600) (lf 1004411579695415334) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1204243) (lf 3293533) (lf 1098959680724336660) (lf 1204243)) (node (lf 11216124825265393434640) (lf 819740898383806492) (lf 1098989372907094090) (lf 11216124825265393434640)) (node (lf 64327403610195) (lf 900822184887844922) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 122609104093258) (lf 16846332147) (lf 16846332147))) (node (node (lf 51129237020685) (lf 981891931620196380) (lf 90167201955876) (lf 51129237020685)) (node (lf 35738222026797) (lf 119858042454056) (lf 1098999263142936668) (lf 35738222026797)) (node (lf 67626072629275) (lf 9298122896727891165262) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153058410315284664) (lf 122609506025552) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1351717) (lf 1135026965952036954) (lf 990885383489945642) (lf 1351717)) (node (lf 8486430125394151096454) (lf 963864884029161516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 70925010313305) (lf 76972190007308) (lf 70925010313305) (lf 70925010313305)) (node (lf 1958111) (lf 882798994848563212) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1384581) (lf 3440961) (lf 7305739396888977145876) (lf 1384581)) (node (lf 33538124849165) (lf 1135017065582231568) (lf 1098979471933505592) (lf 33538124849165)) (node (lf 62127843434513) (lf 138550948364346) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389533805) (lf 936842187357421610) (lf 8389533805) (lf 8389533805))) (node (node (lf 10182981046450943836164) (lf 3260777) (lf 6936741473815424745508) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 7896134290838605381660) (lf 120959433244764) (lf 31339772796967)) (node (lf 134704470319301) (lf 1080977167783411776) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724918087124272316500) (lf 13154902124) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 121508719763613) (lf 13826023502) (lf 828753598149492774) (lf 121508719763613)) (node (lf 103916332482716) (lf 1116985074618204200) (lf 103916332482716) (lf 103916332482716)) (node (lf 53332555817045) (lf 9150566961834990714964) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 122610311200856) (lf 16846315707) (lf 16846315707))) (node (node (lf 30239724199943) (lf 819747494782369808) (lf 7748524321546269409330) (lf 30239724199943)) (node (lf 14027399365) (lf 9150539918246993887276) (lf 14027399365) (lf 14027399365)) (node (lf 876647) (lf 1004406080929234964) (lf 876647) (lf 876647)) (node (lf 17249050849) (lf 7674692288364302270476) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 155655) (lf 3293461) (lf 8117504218126684389388) (lf 155655)) (node (lf 3825541159) (lf 1080958476085461008) (lf 990889780731117618) (lf 3825541159)) (node (lf 5436432397) (lf 117659421818926) (lf 5436432397) (lf 5436432397)) (node (lf 7852630117) (lf 122605479493652) (lf 7852630117) (lf 7852630117))) (node (node (lf 1946263563) (lf 3408207) (lf 936856484565352468) (lf 1946263563)) (node (lf 131403384971431) (lf 1080983764853276688) (lf 7748569363040101335100) (lf 131403384971431)) (node (lf 1080987069898670280) (lf 119860995244116) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1974385) (lf 122608701341752) (lf 1974385) (lf 1974385))) (node (node (lf 12282159239) (lf 3539321) (lf 828752497295687716) (lf 12282159239)) (node (lf 1405158271937331240) (lf 9150666010240467468316) (lf 111057923014730) (lf 1405158271937331240)) (node (lf 103367511432038939215052822) (lf 9150512912042392404040) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798679) (lf 122608834936902) (lf 7986798679) (lf 7986798679))) (node (node (lf 1826977) (lf 1008916280780783688) (lf 1098969576328986662) (lf 1826977)) (node (lf 1630403) (lf 8855446054063609479208) (lf 1630403) (lf 1630403)) (node (lf 105181121531399715726983196) (lf 9298276025712291807322) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141304224522429) (lf 134148204101727) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 6789140490831622602772) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 13825064976) (lf 945863686236028984) (lf 102816082665643)) (node (lf 100948774286038799349235726) (lf 1116988373153087534) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577781927) (lf 1004423674189283364) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154255887) (lf 3178841) (lf 945837291514511380) (lf 3154255887)) (node (lf 7583686673) (lf 94568469331996) (lf 909835989533933638) (lf 7583686673)) (node (lf 133605361361107) (lf 138555109113976) (lf 133605361361107) (lf 133605361361107)) (node (lf 1990771) (lf 1004423675799896124) (lf 1990771) (lf 1990771))) (node (node (lf 10537361547) (lf 1597456) (lf 107763146227748) (lf 10537361547)) (node (lf 103916399583387) (lf 7822203205952626606120) (lf 990907372917162066) (lf 103916399583387)) (node (lf 66526963769429) (lf 9298167929425630068808) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306077753) (lf 1098989367538212938) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6510092321) (lf 1135023667417153620) (lf 107763548749866) (lf 6510092321)) (node (lf 56630687883271) (lf 116559775957036) (lf 56630687883271) (lf 56630687883271)) (node (lf 1135030266232471708) (lf 107764958461964) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105595) (lf 6789140486433576091660) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4765048839) (lf 3277113) (lf 882798995385434132) (lf 4765048839)) (node (lf 7315234859) (lf 117653516058640) (lf 9002920936257845018680) (lf 7315234859)) (node (lf 8781650092566125265038) (lf 116560447045686) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449976939) (lf 122606687289382) (lf 7449976939) (lf 7449976939))) (node (node (lf 10134659219) (lf 3408225) (lf 6936723459416915230756) (lf 10134659219)) (node (lf 11289920813158002606098) (lf 963856087936139292) (lf 114362363478096) (lf 11289920813158002606098)) (node (lf 64327135158293) (lf 1135009369000771642) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 115461875818578) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663781805736280076) (lf 954870334661230632) (lf 90167202086948) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 138549740404776) (lf 68723570860077) (lf 68723570860077)) (node (lf 138003542139091) (lf 8855446074954330406990) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 115455096979538) (lf 2056315) (lf 2056315))) (node (node (lf 10773348921001831055364) (lf 1135043458626453624) (lf 828760193877082162) (lf 10773348921001831055364)) (node (lf 48933703852103) (lf 1116987273641459756) (lf 48933703852103) (lf 48933703852103)) (node (lf 106390194929471084095537184) (lf 76972793782284) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067577) (lf 7674647252368028483596) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1138699) (lf 3547567) (lf 828743701202665492) (lf 1138699)) (node (lf 103915460059301) (lf 1008919572671741968) (lf 101162318364728) (lf 103915460059301)) (node (lf 7584096337) (lf 14362001472) (lf 7584096337) (lf 7584096337)) (node (lf 8389500973) (lf 122606955888682) (lf 8389500973) (lf 8389500973))) (node (node (lf 1243039678521843716) (lf 3244397) (lf 765702103586127908) (lf 1243039678521843716)) (node (lf 101717107957927) (lf 9150512887853136592924) (lf 134153572876392) (lf 101717107957927)) (node (lf 121510330671253) (lf 1080980466318344256) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641320661) (lf 134153572876383) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121508719730829) (lf 15033983072) (lf 891820489499525158) (lf 121508719730829)) (node (lf 138551150084252) (lf 8265042157312772997160) (lf 138551150084252) (lf 138551150084252)) (node (lf 6241869909) (lf 9298167936022699835476) (lf 6241869909) (lf 6241869909)) (node (lf 9298289549712696230074) (lf 12818677848) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88859811120682653817520134) (lf 954855485616750608) (lf 9002902918560800620594) (lf 88859811120682653817520134)) (node (lf 7181295691) (lf 8855401020266358947884) (lf 7181295691) (lf 7181295691)) (node (lf 1892581) (lf 891794096455729172) (lf 1892581) (lf 1892581)) (node (lf 1157563659344281824) (lf 846753703007846412) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1106053) (lf 3522845) (lf 945832894541742092) (lf 1106053)) (node (lf 7046766629) (lf 95661806960656) (lf 1098976173398753330) (lf 7046766629)) (node (lf 7315628113) (lf 136351119769646) (lf 7315628113) (lf 7315628113)) (node (lf 16443547813) (lf 1004393987374891044) (lf 16443547813) (lf 16443547813))) (node (node (lf 3020038157) (lf 3244369) (lf 107762072485908) (lf 3020038157)) (node (lf 1071961176664260750) (lf 1135030259721961488) (lf 936852083834486844) (lf 1071961176664260750)) (node (lf 63227757764691) (lf 123159664394326) (lf 63227757764691) (lf 63227757764691)) (node (lf 70926084186217) (lf 1004423675531460664) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12416376981) (lf 3391869) (lf 9002839860469435924516) (lf 12416376981)) (node (lf 136901614297257) (lf 6715389554328785485864) (lf 8117513262709334491216) (lf 136901614297257)) (node (lf 1108007568553951430) (lf 9150539933640156676168) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130775) (lf 1004417079669555274) (lf 16712130775) (lf 16712130775))) (node (node (lf 1826971) (lf 1008919577168183374) (lf 9002812842170206535722) (lf 1826971)) (node (lf 117111478853765) (lf 783720897457799212) (lf 117111478853765) (lf 117111478853765)) (node (lf 139103053766869) (lf 9298276037806919712880) (lf 139103053766869) (lf 139103053766869)) (node (lf 9445872513900345000124) (lf 6789068428839538032652) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 7453223277486374420500) (lf 2483200005)) (node (lf 129205167038635) (lf 15033171984) (lf 107764488437816) (lf 129205167038635)) (node (lf 131405666967755) (lf 8855392014166615818286) (lf 131405666967755) (lf 131405666967755)) (node (lf 66527500738633) (lf 122606553235492) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11745222795) (lf 3342681) (lf 990873288056700948) (lf 11745222795)) (node (lf 4362444817) (lf 10469507100) (lf 108864805339206) (lf 4362444817)) (node (lf 120410953375891) (lf 8855337975369133785142) (lf 120410953375891) (lf 120410953375891)) (node (lf 7852679219) (lf 1098983325056270396) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698111123) (lf 119857706909712) (lf 909817291662245924) (lf 14698111123)) (node (lf 138001260109979) (lf 9150368779262130241576) (lf 1098993765584797778) (lf 138001260109979)) (node (lf 12691792317210438565960) (lf 8043735292514105196622) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 113643749955258445950812216) (lf 114362027802704) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 303139) (lf 1080981571400237142) (lf 7674737340853250474026) (lf 303139)) (node (lf 98531217821735768159698950) (lf 138550008840236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 778327) (lf 1004411577950584844) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 7453223273088327909388) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1630343) (lf 3506491) (lf 7453286327881157722132) (lf 1630343)) (node (lf 59927477723179) (lf 138546787123216) (lf 9002947957855609290808) (lf 59927477723179)) (node (lf 6510223439) (lf 131953610063926) (lf 6510223439) (lf 6510223439)) (node (lf 16040943819) (lf 105014501408806) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 3514795) (lf 7674593222366639472676) (lf 12013723795)) (node (lf 133602945163411) (lf 7600959364060951412764) (lf 990907379896516690) (lf 133602945163411)) (node (lf 64327672045589) (lf 981894675969933376) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 13154115672) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121506572230805) (lf 107213926957100) (lf 882803394639970342) (lf 121506572230805)) (node (lf 68723839311901) (lf 837761893963087912) (lf 68723839311901) (lf 68723839311901)) (node (lf 138003407855819) (lf 9298276019115222040654) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 115455701016658) (lf 8389615675) (lf 8389615675))) (node (node (lf 125905692565637) (lf 954848888546885648) (lf 936856486578618418) (lf 125905692565637)) (node (lf 12101532535098593321030) (lf 8265042159511796252716) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 123709890896033) (lf 122604942622732) (lf 123709890896033) (lf 123709890896033)) (node (lf 8658034801) (lf 6936804511016068513804) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9597722763) (lf 3260743) (lf 9002839851673342902292) (lf 9597722763)) (node (lf 846771849111306380) (lf 963886874261880848) (lf 909834889485434940) (lf 846771849111306380)) (node (lf 53331750363153) (lf 16643981376) (lf 53331750363153) (lf 53331750363153)) (node (lf 7584211023) (lf 107764958773298) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537312389) (lf 3482023) (lf 7453286336677250744356) (lf 10537312389)) (node (lf 135801968418983) (lf 8265096193911231774748) (lf 909835983359918150) (lf 135801968418983)) (node (lf 990909030104334484) (lf 1080981565829988416) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905641205973) (lf 936857580520210502) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8117414157133615939724) (lf 16912449603) (lf 107763280445478) (lf 8117414157133615939724)) (node (lf 516151) (lf 7896134297435675148328) (lf 516151) (lf 516151)) (node (lf 6241869853) (lf 8855419057754612645974) (lf 6241869853) (lf 6241869853)) (node (lf 68727329235005) (lf 134148203995224) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 100616656707719) (lf 1116985074618007568) (lf 8117477217419641045042) (lf 100616656707719)) (node (lf 99740291233317385788735498) (lf 9150566939844758159404) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1876131) (lf 936830092729516052) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 936856484028481548) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1098955282677694476) (lf 1597573)) (node (lf 11342766245) (lf 1008901980485435408) (lf 846777890921480248) (lf 11342766245)) (node (lf 1495254456089575498) (lf 8264979110216524578862) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 7449944167) (lf 1004411579561197604) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049477) (lf 3277139) (lf 9002902902068126203924) (lf 95118293049477)) (node (lf 4362461229) (lf 92369446043676) (lf 990895278289256508) (lf 4362461229)) (node (lf 102158438020456222141603906) (lf 131956025983066) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584161873) (lf 1098983324787834936) (lf 7584161873) (lf 7584161873))) (node (node (lf 1515669) (lf 3359103) (lf 846766896878944292) (lf 1515669)) (node (lf 1531963) (lf 7600833269868454576168) (lf 114356457766992) (lf 1531963)) (node (lf 9076798001593970114710) (lf 8855401035659521736776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 111057050468426) (lf 16577781975) (lf 16577781975))) (node (node (lf 1564815) (lf 1135020368882270286) (lf 828755795830571050) (lf 1564815)) (node (lf 1026930679425286276) (lf 7895990184446622285868) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890928797) (lf 666609717040283660) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056891) (lf 7674512144379207122956) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1613957) (lf 3227955) (lf 738671709728833556) (lf 1613957)) (node (lf 6862972516324592599178) (lf 100059853537296) (lf 7748524324844804292664) (lf 6862972516324592599178)) (node (lf 131405666967695) (lf 8855419035764380090414) (lf 131405666967695) (lf 131405666967695)) (node (lf 66527500509225) (lf 1004403883113906214) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13892968591) (lf 3490139) (lf 990873288862040084) (lf 13892968591)) (node (lf 7583834153) (lf 123155772080156) (lf 111063828463690) (lf 7583834153)) (node (lf 8929206032956583854226) (lf 9150566945342316298294) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332403) (lf 108864805265478) (lf 8255332403) (lf 8255332403))) (node (node (lf 8043618171440365453450) (lf 138551552344080) (lf 936838889694953508) (lf 8043618171440365453450)) (node (lf 9224227824150620029082) (lf 109962437656616) (lf 7248609368) (lf 9224227824150620029082)) (node (lf 1794139) (lf 8043744299713359953998) (lf 1794139) (lf 1794139)) (node (lf 136905775554745) (lf 1004423677142073424) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1351843) (lf 1008926174237950042) (lf 936842187961401386) (lf 1351843)) (node (lf 127008023060679) (lf 9297996777246626889772) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827031) (lf 1004417075508805644) (lf 1827031) (lf 1827031)) (node (lf 2056383) (lf 738667311682322444) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355901063) (lf 3277117) (lf 8117369114535909539860) (lf 13355901063)) (node (lf 7315234853) (lf 981894675969933328) (lf 9002956965054864048184) (lf 7315234853)) (node (lf 62127843434569) (lf 116560715481146) (lf 62127843434569) (lf 62127843434569)) (node (lf 15772246187) (lf 107764958707754) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161436819) (lf 3260771) (lf 747687705076613156) (lf 14161436819)) (node (lf 1089971177395601554) (lf 8265042150715703230492) (lf 120959433146456) (lf 1089971177395601554)) (node (lf 12544308438262711230484) (lf 1135017065582231616) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 68727597867093) (lf 122610312052828) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88521223348365) (lf 13087653934) (lf 7305739406784581795878) (lf 88521223348365)) (node (lf 103916399599773) (lf 954855485616947240) (lf 103916399599773) (lf 103916399599773)) (node (lf 9224371956933029675162) (lf 9150548947436481200212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 1098993765584724050) (lf 16980599019) (lf 16980599019))) (node (node (lf 1026913085091496068) (lf 1116978477548142608) (lf 107764085751858) (lf 1026913085091496068)) (node (lf 1477237858288402505) (lf 8043708252224643252268) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 9445746397716005126304) (lf 1004392886789505044) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8657969217) (lf 828739304229896204) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11476787339) (lf 3457353) (lf 7674692292762348781588) (lf 11476787339)) (node (lf 846771849111306380) (lf 1117009263874179088) (lf 107764756840508) (lf 846771849111306380)) (node (lf 123709085573321) (lf 123158724870216) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194319) (lf 105015306551346) (lf 16175194319) (lf 16175194319))) (node (node (lf 954848892909928580) (lf 3277173) (lf 8117369123332002562084) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 8855401011470265925660) (lf 108858631192646) (lf 9076653869361651925142)) (node (lf 1098999269653250196) (lf 1117015860944044096) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1135043461982863572) (lf 108864469663814) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 778273) (lf 1135009369000796218) (lf 891803992664358950) (lf 778273)) (node (lf 1564847) (lf 8265096200508301541416) (lf 1564847) (lf 1564847)) (node (lf 53332555767837) (lf 9150593984532266614870) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852675792889672121417788) (lf 120953527591004) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6715398561535624495238) (lf 819749693805658128) (lf 936846584934170674) (lf 6715398561535624495238)) (node (lf 129207314768011) (lf 9150666019036560490540) (lf 129207314768011) (lf 129207314768011)) (node (lf 1892515) (lf 105013293285396) (lf 1892515) (lf 1892515)) (node (lf 3293453) (lf 107761535614988) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 286725) (lf 3195157) (lf 909804097522712588) (lf 286725)) (node (lf 2751782949) (lf 963864884028997648) (lf 8117513246216660074546) (lf 2751782949)) (node (lf 8634058124478159274122) (lf 109962840309806) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315726437) (lf 105013293416468) (lf 7315726437) (lf 7315726437))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 846758101054357524) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 1117010363385823248) (lf 9002902924058358759484) (lf 25841409253391)) (node (lf 123159329751240) (lf 131955220676686) (lf 123159329751240) (lf 123159329751240)) (node (lf 16040911023) (lf 1098976173398679602) (lf 16040911023) (lf 16040911023))) (node (node (lf 1761431) (lf 3449251) (lf 7453313358275015016484) (lf 1761431)) (node (lf 66524816023607) (lf 8855446047466539712540) (lf 945866979670638666) (lf 66524816023607)) (node (lf 65426781003847) (lf 7896134315027861192776) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147507) (lf 108858631249990) (lf 8121147507) (lf 8121147507))) (node (node (lf 1319063) (lf 963880284506996808) (lf 91266445148198) (lf 1319063)) (node (lf 614467) (lf 8265105207707556298792) (lf 614467) (lf 614467)) (node (lf 6241820701) (lf 9150593986731289870426) (lf 6241820701) (lf 6241820701)) (node (lf 139105067049149) (lf 14966161512) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1597579) (lf 3162407) (lf 1098955282677858316) (lf 1597579)) (node (lf 90068884532267570048622626) (lf 12482723856) (lf 891820490707484728) (lf 90068884532267570048622626)) (node (lf 44535523139655) (lf 981880382318706734) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911047) (lf 105014367027236) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907278172292) (lf 3424599) (lf 8117504222524730900500) (lf 774704907278172292)) (node (lf 7583686697) (lf 8264898035527627112476) (lf 103361341620284) (lf 7583686697)) (node (lf 120410953392339) (lf 138553498501216) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663541456) (lf 105015977639996) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 6107144219) (lf 94568939094032) (lf 945863684893851684) (lf 6107144219)) (node (lf 103916399648939) (lf 95668786282536) (lf 114356457898064) (lf 103916399648939)) (node (lf 66526963769431) (lf 9150566955237920948296) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295513) (lf 122609103339594) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6509830173) (lf 1008922877850550356) (lf 9002857878166480322602) (lf 6509830173)) (node (lf 56630687899719) (lf 102266124582956) (lf 56630687899719) (lf 56630687899719)) (node (lf 9298167940976811344028) (lf 1004400582834143244) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1007727) (lf 9002677717688710758412) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221666949) (lf 3408183) (lf 747678908983590932) (lf 13221666949)) (node (lf 3020251173) (lf 109955995140112) (lf 909828285704781880) (lf 3020251173)) (node (lf 8781650092566125297862) (lf 9298239972726016966702) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 108807751488355205487591464) (lf 1004413778718703654) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 3422724115) (lf 3342685) (lf 1098959680724369428) (lf 3422724115)) (node (lf 1466419) (lf 7379517370382741323804) (lf 945870284111102032) (lf 1466419)) (node (lf 48933972369429) (lf 954865381221597242) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 114362363281471) (lf 16443662547) (lf 16443662547))) (node (node (lf 51131384569877) (lf 11274616867) (lf 1098968476817227812) (lf 51131384569877)) (node (lf 35738222026781) (lf 123156577386536) (lf 1098999263142969436) (lf 35738222026781)) (node (lf 104576584825608357357961242) (lf 8265123242996786741326) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905708437688) (lf 1098992666073096272) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10773096719422698307588) (lf 1080987066810892384) (lf 93465736970282) (lf 10773096719422698307588)) (node (lf 8486466154191170060422) (lf 981879282807078956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 53332555800609) (lf 122604942458892) (lf 53332555800609) (lf 53332555800609)) (node (lf 1958079) (lf 7674611223571009454092) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1646725) (lf 3473729) (lf 7453313349478921994260) (lf 1646725)) (node (lf 59927477723173) (lf 954876376337989648) (lf 990893080071340088) (lf 59927477723173)) (node (lf 6510223433) (lf 13422362688) (lf 6510223433) (lf 6510223433)) (node (lf 68727060930605) (lf 105014769680426) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1243039678521843730) (lf 3309929) (lf 882798996459175972) (lf 1243039678521843730)) (node (lf 30239992635415) (lf 8043708243428550230044) (lf 120959433277532) (lf 30239992635415)) (node (lf 117112149942421) (lf 963886874261880896) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101522781798484) (lf 13154222175) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 103914386137229) (lf 14228676692) (lf 9002839861568947552294) (lf 103914386137229)) (node (lf 138551150198956) (lf 1134999473396121640) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510321755) (lf 9298140914424935563348) (lf 6510321755) (lf 6510321755)) (node (lf 16846250203) (lf 12818645080) (lf 16846250203) (lf 16846250203))) (node (node (lf 56628540203047) (lf 92363272028176) (lf 891810588660383794) (lf 56628540203047)) (node (lf 114362699792580) (lf 9298113870836938735660) (lf 114362699792580) (lf 114362699792580)) (node (lf 942183) (lf 107764958527508) (lf 942183) (lf 942183)) (node (lf 17249018097) (lf 846753701665669132) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 155659) (lf 3326229) (lf 936825695286984716) (lf 155659)) (node (lf 7046766631) (lf 1116987273641295888) (lf 1098976173398622258) (lf 7046766631)) (node (lf 7315628107) (lf 119858445107246) (lf 7315628107) (lf 7315628107)) (node (lf 7315693605) (lf 1098983322371915796) (lf 7315693605) (lf 7315693605))) (node (node (lf 1140957189) (lf 3440975) (lf 945863683820109844) (lf 1140957189)) (node (lf 131403384971407) (lf 1135026961187029008) (lf 936852082492309564) (lf 131403384971407)) (node (lf 131956429430984) (lf 123159530176596) (lf 131956429430984) (lf 131956429430984)) (node (lf 62129856946281) (lf 1004411580903374904) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642887) (lf 3187075) (lf 8117396144929766834212) (lf 14429642887)) (node (lf 1405189058262908968) (lf 9298275991627431346204) (lf 1098989367538286666) (lf 1405189058262908968)) (node (lf 135804116164807) (lf 7896161336625625464904) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986667575) (lf 1098987168514957382) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269911) (lf 1080973874818842696) (lf 1098969576329019430) (lf 1269911)) (node (lf 1663171) (lf 9150593959243499175976) (lf 1663171) (lf 1663171)) (node (lf 123709890978005) (lf 9150666047623862812768) (lf 123709890978005) (lf 123709890978005)) (node (lf 139104664395965) (lf 134155384815724) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1089541) (lf 3244331) (lf 6936714443421567451156) (lf 1089541)) (node (lf 96218878664843) (lf 14227767312) (lf 107764488273976) (lf 96218878664843)) (node (lf 100949364644900102929465358) (lf 1135002771931004974) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15503777959) (lf 105014367158308) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301739535) (lf 3211609) (lf 8117513229723985657876) (lf 5301739535)) (node (lf 4362444841) (lf 8264916049926136627228) (lf 936857587298205766) (lf 4362444841)) (node (lf 120410819158163) (lf 900819985864589366) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986913395) (lf 103361073111100) (lf 7986913395) (lf 7986913395))) (node (node (lf 12550643867) (lf 10939269136) (lf 107763146260516) (lf 12550643867)) (node (lf 138001394393259) (lf 7895990182247599030312) (lf 115455700959314) (lf 138001394393259)) (node (lf 66526426865737) (lf 9150666034429723279432) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528305946681) (lf 1099000918181838922) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1319069) (lf 1008923975214694486) (lf 107763548880938) (lf 1319069)) (node (lf 98531217821735768226848834) (lf 123156845821996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1826911) (lf 107761535541260) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 6936714439023520940044) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1171591) (lf 3326265) (lf 9002776801278559600660) (lf 1171591)) (node (lf 33538124898341) (lf 123151745286160) (lf 936849883469054008) (lf 33538124898341)) (node (lf 8781650092016033906830) (lf 117659958689846) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315742795) (lf 1004423674323501094) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403094675) (lf 3440993) (lf 882796797435887652) (lf 10403094675)) (node (lf 11289920815357025861650) (lf 1008892084880932892) (lf 114362363510864) (lf 11289920815357025861650)) (node (lf 64327672078421) (lf 8043744288718243676218) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315731) (lf 115461875032146) (lf 16846315731) (lf 16846315731))) (node (node (lf 85837127663781805736230924) (lf 1008913530189774888) (lf 1098968476817358884) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 7379517376979811090472) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733439131) (lf 9150593980134220103758) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 990907373118521426) (lf 8389615731) (lf 8389615731))) (node (node (lf 10773348923200854310916) (lf 10469212176) (lf 9002839868166017318962) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 1135001672419377196) (lf 57729796874311) (lf 57729796874311)) (node (lf 106390194929471084095471648) (lf 76972794044428) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067569) (lf 801717706465624076) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2885787659) (lf 3162439) (lf 8117396136133673811988) (lf 2885787659)) (node (lf 95119232770189) (lf 1080977167783411728) (lf 1098979471933636664) (lf 95119232770189)) (node (lf 6510223377) (lf 14630469696) (lf 6510223377) (lf 6510223377)) (node (lf 110016824881924623630630956) (lf 1098983323848310826) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10537312403) (lf 3342701) (lf 765702103854563364) (lf 10537312403)) (node (lf 101717107957911) (lf 9298086840443081441308) (lf 134153572876396) (lf 101717107957911)) (node (lf 134705007206549) (lf 1117009263874179136) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664576213) (lf 134155385471092) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6936696433977169445004) (lf 16644333688) (lf 936856485773312038) (lf 6936696433977169445004)) (node (lf 1564735) (lf 8855337967672552390696) (lf 1564735) (lf 1564735)) (node (lf 68725718605909) (lf 9150666041026793046100) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 7248535640) (lf 2072701) (lf 2072701))) (node (node (lf 100617059377319) (lf 963862685005709328) (lf 7674755359649806499890) (lf 100617059377319)) (node (lf 7181393995) (lf 9150548925446248644652) (lf 7181393995) (lf 7181393995)) (node (lf 1925349) (lf 1004411578487455764) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 9002857861673805905932) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 990868890010189836) (lf 1138821)) (node (lf 57728185999397) (lf 900815587817930768) (lf 1098976173398786098) (lf 57728185999397)) (node (lf 6241787917) (lf 138550143057966) (lf 6241787917) (lf 6241787917)) (node (lf 15369543845) (lf 107764958658596) (lf 15369543845) (lf 15369543845))) (node (node (lf 3020136461) (lf 3162451) (lf 107762072518676) (lf 3020136461)) (node (lf 1071961176664227982) (lf 1117024657037197328) (lf 9002947960054632546364) (lf 1071961176664227982)) (node (lf 47834460741651) (lf 131955757547606) (lf 47834460741651) (lf 47834460741651)) (node (lf 62129722695761) (lf 101162049855544) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1515671) (lf 3416479) (lf 7674692301558441803812) (lf 1515671)) (node (lf 16711622839) (lf 6862963506918730334248) (lf 945870277937086544) (lf 16711622839)) (node (lf 999917328870719638) (lf 9298113886230101524552) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130743) (lf 945866978798223434) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237135) (lf 1008919579315667022) (lf 6936804527508742930474) (lf 1237135)) (node (lf 125908377182341) (lf 7379481350381815316524) (lf 125908377182341) (lf 125908377182341)) (node (lf 121510733455517) (lf 122606687084582) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153060609606779068) (lf 6936642381429482881036) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1155205) (lf 3211569) (lf 7674584206371291693076) (lf 1155205)) (node (lf 102816082649227) (lf 16107044880) (lf 1098986073566904376) (lf 102816082649227)) (node (lf 114912858300559) (lf 8265105211006091182126) (lf 114912858300559) (lf 114912858300559)) (node (lf 66528037642313) (lf 1098968476817285156) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13892706443) (lf 3359067) (lf 81370840498196) (lf 13892706443)) (node (lf 7583834157) (lf 109961632350236) (lf 108864805371974) (lf 7583834157)) (node (lf 8929206034056162730178) (lf 9150485880549023481910) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986896979) (lf 1098981670956818492) (lf 7986896979) (lf 7986896979))) (node (node (lf 12550627467) (lf 123156241842192) (lf 936838888352776228) (lf 12550627467)) (node (lf 138001260044443) (lf 100066832859176) (lf 120953259130968) (lf 138001260044443)) (node (lf 12691900407449987498068) (lf 8265096221399022469198) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643491687329514818043960) (lf 114355585351760) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 319523) (lf 1117010368419266646) (lf 7674755355251759988778) (lf 319523)) (node (lf 118211393167559) (lf 819749694476828716) (lf 118211393167559) (lf 118211393167559)) (node (lf 778319) (lf 909804096918732812) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 7674584201973245181964) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208351879) (lf 3522875) (lf 7674647256766074994708) (lf 11208351879)) (node (lf 59926403964941) (lf 927851479636181008) (lf 945857082723811384) (lf 59926403964941)) (node (lf 7583965263) (lf 138550679928886) (lf 7583965263) (lf 7583965263)) (node (lf 16040943787) (lf 122606687453222) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 3539297) (lf 7748380198661611896868) (lf 14161207443)) (node (lf 133603213598867) (lf 7822320292945868685340) (lf 115461875105874) (lf 133603213598867)) (node (lf 12544308438262711230546) (lf 1008916274136809536) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2007157) (lf 14966882392) (lf 2007157) (lf 2007157))) (node (node (lf 103914386186381) (lf 1080958479508570156) (lf 801732000116785190) (lf 103914386186381)) (node (lf 68723570745373) (lf 7379535391378320605224) (lf 68723570745373) (lf 68723570745373)) (node (lf 120410684874907) (lf 8043744303011894837332) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255266907) (lf 122609640210514) (lf 8255266907) (lf 8255266907))) (node (node (lf 774711505958748292) (lf 963856087935844368) (lf 945863685833375794) (lf 774711505958748292)) (node (lf 1477229061658452038) (lf 8855337969871575646252) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1153045214564942032) (lf 1098983321835044876) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 8658034785) (lf 882806691430072332) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 10403029131) (lf 3293511) (lf 882808890990231572) (lf 10403029131)) (node (lf 103365704237220) (lf 981901273039798288) (lf 936856487249707068) (lf 103365704237220)) (node (lf 62127843385361) (lf 16912449600) (lf 62127843385361) (lf 62127843385361)) (node (lf 7449731119) (lf 107764085678130) (lf 7449731119) (lf 7449731119))) (node (node (lf 14295474325) (lf 3424627) (lf 7674647265562168016932) (lf 14295474325)) (node (lf 135801968418967) (lf 9298113862040845713436) (lf 909835983628353606) (lf 135801968418967)) (node (lf 1098999269653364884) (lf 1117010363385823296) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664461525) (lf 1004417079401119814) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117414155484147122316) (lf 16913031292) (lf 107763280478246) (lf 8117414155484147122316)) (node (lf 516143) (lf 8265069178910537269288) (lf 516143) (lf 516143)) (node (lf 68725718605853) (lf 9150566962934502342742) (lf 68725718605853) (lf 68725718605853)) (node (lf 68726792364093) (lf 120959097700444) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 127005875314855) (lf 1134999473395925008) (lf 909824988243640370) (lf 127005875314855)) (node (lf 129207314800843) (lf 8855446056262632734764) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925351) (lf 1004417076045676564) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 945863683283238924) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 990868890815528972) (lf 1138823)) (node (lf 12416524455) (lf 1080959575597105168) (lf 8117414170323392626744) (lf 12416524455)) (node (lf 1495245659191197708) (lf 8855274920576303972398) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 7047274567) (lf 909817291058266148) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907278172292) (lf 3293523) (lf 909808494495481876) (lf 774704907278172292)) (node (lf 3154485265) (lf 6715371533333206204444) (lf 103361073053756) (lf 3154485265)) (node (lf 102157552558725185994768402) (lf 136354072559706) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 111225898279995991999184976) (lf 107764958855228) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1515681) (lf 3383707) (lf 846766897147379748) (lf 1515681)) (node (lf 33539064487979) (lf 7895981175048344272936) (lf 1098992666073038928) (lf 33539064487979)) (node (lf 53332287348821) (lf 9150548940839411433544) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 122609103208522) (lf 16577781943) (lf 16577781943))) (node (node (lf 1826959) (lf 963886881576763476) (lf 828755797172748330) (lf 1826959)) (node (lf 8412670170696942895236) (lf 8264925065921484406828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139103322218653) (lf 1004384090159480844) (lf 139103322218653) (lf 139103322218653)) (node (lf 1056887) (lf 7748299120674179547148) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10000375941) (lf 3277107) (lf 738671709997269012) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 900819985864507408) (lf 891813887195267128) (lf 8633859947400709554314)) (node (lf 131405532717255) (lf 9298140893534214635566) (lf 131405532717255) (lf 131405532717255)) (node (lf 108807751488355205487820872) (lf 1004406082137194534) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 927837190347636870) (lf 3539291) (lf 990873289130475540) (lf 927837190347636870)) (node (lf 7583637521) (lf 131951865233436) (lf 990902981850005578) (lf 7583637521)) (node (lf 8929206034056095482002) (lf 8855446061760190873654) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 122608835657798) (lf 7718199347) (lf 7718199347))) (node (node (lf 1286173) (lf 13087506460) (lf 945846087607533604) (lf 1286173)) (node (lf 9224227824150619963546) (lf 113260972589096) (lf 134148204068952) (lf 9224227824150619963546)) (node (lf 51133398278219) (lf 8265105228598277226574) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283577) (lf 114356189388880) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1368227) (lf 1080983768276009050) (lf 936842188229836842) (lf 1368227)) (node (lf 127008023109831) (lf 900814488306450476) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827023) (lf 945832893937762316) (lf 1827023) (lf 1827023)) (node (lf 2023663) (lf 738667311950757900) (lf 2023663) (lf 2023663)))) (node (node (node (lf 13356032135) (lf 3350935) (lf 801722104512135188) (lf 13356032135)) (node (lf 4094009357) (lf 1008916274136809488) (lf 990893079266000952) (lf 4094009357)) (node (lf 44535523123217) (lf 123157785346106) (lf 44535523123217) (lf 44535523123217)) (node (lf 1126030764498567338) (lf 107763548807210) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 747687705345048612) (lf 7748434236364146507923)) (node (lf 1089973376418857106) (lf 9150485866255372320796) (lf 13154189400) (lf 1089973376418857106)) (node (lf 121510330785989) (lf 954876376337989696) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727329300565) (lf 13154902120) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 121506840682645) (lf 1335360) (lf 7674674288259443916838) (lf 121506840682645)) (node (lf 139100906021037) (lf 963862685005905960) (lf 139100906021037) (lf 139100906021037)) (node (lf 9224371956933029609626) (lf 9298122900026426048596) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 1099000918718709842) (lf 16980599003) (lf 16980599003))) (node (node (lf 1026915284114751620) (lf 774711497837576208) (lf 107764085784626) (lf 1026915284114751620)) (node (lf 114912455614661) (lf 8855364991469339918380) (lf 114912455614661) (lf 114912455614661)) (node (lf 1153045214564843680) (lf 1004393986301149204) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8657838145) (lf 828739304498331660) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13624270987) (lf 3162443) (lf 7748479269057321205780) (lf 13624270987)) (node (lf 103365704188044) (lf 1135023662652096528) (lf 107764756873276) (lf 103365704188044)) (node (lf 132505178595529) (lf 131954818023496) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194287) (lf 1004423675128807474) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838921751) (lf 3309941) (lf 801730900605157412) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 9298122869240100470812) (lf 1098987168515063878) (lf 9076653869361651826838)) (node (lf 1761367) (lf 1135030259721961536) (lf 1761367) (lf 1761367)) (node (lf 1117027414004498644) (lf 108858027212870) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 221207) (lf 123156241842240) (lf 7674755353052736733222) (lf 221207)) (node (lf 4362575929) (lf 8855392010868080934952) (lf 4362575929) (lf 4362575929)) (node (lf 8389402717) (lf 9298167937122211463254) (lf 8389402717) (lf 8389402717)) (node (lf 114852565098911132447113276) (lf 122610311331932) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8486285992611741450374) (lf 94562295316496) (lf 8117504239017405317170) (lf 8486285992611741450374)) (node (lf 1053962173398212802) (lf 9298276000423524368428) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990891) (lf 81370236518420) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 107761535647756) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p35672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc1c3864f0bd517969f39265000617d42f993fb221a48bc01e802d105608542f247f38fe6491a415c6b30d6a495c06e91cc8feb1dc426a86e68bcb4fec886882720da00d49f39265000606d430281cd10361fc446c882b10421fdc2fa85f3245e00f401692630bda3a4c2f2919d0ca2094c3fa9247070e01cc2f582290c3e0a0491f820307c20f1c1cd84ab27951fd630285f30bde1fce44e84048bcb4fec886882720da00d40da8605039a207c3fa88ed103a1fcc471922f007a17949f3926500064fec886922f24c63f6c134882720da00d40da8605039a20843fb880b103a1fcc41b881b0fe220ec2fa85f3007a00b406285ef0d323a4413f93c9058a0a04121831d064e0b3c8e653c9807a030492783e507364e3e26080e89d2303142fa85ef048208fc18e8281059e0b148e680dd24ae024c9e745e5a4c60974051926327ce499430285f327c209c4260921d07361dcc34c83cb0bc9209e00185f50be64f9c93293fb221a48bc01e802d018a498c0da86050bde03448e686b527fa4e3c40d87f110760b3c18e9401233a090c4138e9122c1209e2f793e724ca000c9fd910d0bea17cc917803d005a03448e680c5036a1ad4302926327fa4e3c40d87f110760b3c18e9401233a090c14080d324ae4fb441384c10c4207ac02693fe9d233a44749828b279150069fd910d036a4f9c93280030bea17cc917803d005a03448e686b5018a181493193fd271e206c3f880d324ae4fb446c84c1071219442f5861f27ff48fc1f0839aa71f06d49f88fdb03920914133938f24394ff69fd93f5842a44329f8c1b5006609a40e753ed8712206c41087f10fee225c47e84a30dce4fbc29e876f0ee2487492f84ed02d616aa9d5c1af0241000e9fd8002a71f059c04f4003a7e2498c001921d0bea17bc7488e93221a00cc7ed938f233a09c49fa8240a71f4fc4886805322c2082c93181b700aa48fc30f804b05064e3c9d540038096014c8b08055247e187c01093f127da46740018007a7f64432001c2550ca2000c0db93e724ca18142fa85f10416072440d87f1104e20ac41d81ed0456001c171831d05c247329f6c05322c206dc30293fb221a082c93193ed04ce07229fdc617245d4fd6028804f002a4fd419681a0a7e34fc4029916127e648ba9fcc90311d94fde0ab809ea7eb058404f53f3836e181430b910d041607329f8d22f27e2185c88653f18096015491f881b0fe2209c0299161036e187c10581eb27e20a0c8ce53f1a4c64fb62f785f500aa48fc30f805322c2206c3f88827009606dc10581eb0502090c0f682e310421fdc46c838500a2013c9f392650c0a17cc7488e9327da17ac3279247080a04ec0d08119113a41b29f7c7730dcd4fb601092650bea17c435a82dd23994fae34c8642a7d308540e553e78c2648ba9f2c16927c700fc05053c982324eb244ec89d09aa133492f854b24ad227644e88fd27921b9c3b8925ea7c300d40da824504e24f3490e88210ee61fdc47e86e6a7bf1c8408882fca7bb185c8868033039d4f6e1298269233a01e47ed53d7a4c64f5c2098fdaa7af185c88693d720da3a4474993d580ee4f529ebd2630c26499400b81b5071600d49eb8fdb00f246741cd825309824f3441087f71016103c92f84df24ae4f6606480e8a7af104c93153d580ea4f4e08c811303414f4630085f107414f3e26680c901d54f3630881cea7971c840888518a79314f42a59257278f0e2435980c909454f1607593c390424f06478880aa77f00cc0da84c1028a497c26f92570192073c9dec8210fee202c07453bb80860e729dcc67d0d4d4ede0c48187052e1efc17f53b58cfe0a5a9d9c75f0ab94ec603c809ea75f16e42ef46ab871e4eba08dc11b022a0682352c6a50f621aaa9d7c65d010a100a2f2c66f0bca190a9d6c0cf019a06829d5c24d27394e869d0882688971a2422553a986fa1a2414b53a786fa0a529a9c5bf0d12113a3cdc15102ba026c0d080cd26a51e663cc87ad0f354d4e0df80a1005a05440ae9352a6d3070c9b453a58b7e112a9d1d379034121de464887690ff243c43f486f8fe221ba9cac1bd03b9001e003800527294e8648788e0911323d4444538b87164e2a9cfc90f10554e7600380030ca208a2427c10703411fee3fd884ea353194432791a8a7371fdc44e4009801200049ccc61f07614e5e3f988e2a72b0c7c35a82ce907f1fdc41f48718fe621c29c9c61727054e46441890311354e3e9c481ea90532444414538d8c2e4baa9c5c61309e20e82148c37d05214e26414891110594e1e9bf8fbca70b243c413483d8c2e4b02417c83d120620ba9c1c1bd03bd4e063108644a6ff185c7fe537d91a2200647a8800a6f7042c087802c82130434084802ca6f3040c080802ca6ef1d7c098855ca6eb017c100537381a20b72381c7b50f6208bc14a46fd8e0617c437e4fcb84ba096c1238fcaa6e306fc145823ca6df45141318fbaa6db29f453c852714e94dae34e869b24d94da606886c905b94d9e096813108094d96914841324694d8e3da87b302aa057c0d05361831206440ba41cb836a072a9afc7b50f5a04bc19e535b8d361a749535359a6b24d6c9aecd2908de29829adc46708d6114c536535988d211b422b8d0aa6af1ed43d9935580ae4d4e02d81a0a6a30aac1608a20a69f010c1d0534d807e03f29a5c1ad0705) (ReplayFast.packedGroup 6 0x1eae49087aa91bf24943d548dd92461eaa46dc91d0f551b0647b86c08bd723742f548d991b617aa40cc8d90bd5205e46f85ea830720640c147f9902e060a009c7f900251fbe3f780128fef06d430687f6a943011c276949c86470dcc191432586e60c922a3c5b30a8d142e2da850a8a1b16d4286442d8b6e10b2218c5b70861128e1c484a28b9b16c42e645c98b6217222e5c5b10b9552060d69480a8e70de4a3953b38b764eca2efc5b90bbd516e2dc945aa8a306fca28534f87164d3aa2bc38b28ad50b62de942ca8c30704a30544786f2511aa29c39128a54fce31793f2a83306f4a0c541b837a506aa09c1ab2825509e3299426a7c30e3c9f053e7871e4f9a9fec6d327f949961c79264a7e3183c9f848ed836223b22f2c0550bc94f5e1c793d6904f0e1441353d180864f42471c38b11c54eee1c593baa4af16ec92b53b586fa4ed29bbc59926ed0a4e1be829285330df414c41d7837a075a0ecc1bd03b1113e2df844e847b070411e423f838208faa4fc38f269d0e7e1c5839e873b0e2c1ce45598b7615621cdc38b073552761c583a087330e2c1cc4407871e101a200c38f08010ffe1c783fea6e7070c9b944498b7e1122223c5bf088d11362df844c85f70dec17d42ff86f60bfa180c37b060112de1c884b686830de41a0433b86f20cea19cc379067108060df8200840706fc1014241838209029b8c07d26e10b660e182d885bb070c16e44bf872212fa25cc391097107f60df81fc878f0e341e3451d8b7a147228dc5bd0a3514662de851885f30dec17c42fd86f60bf2381c0b50e050b860e182e085b7070c16d42df83860b7a121c1c104850f261c683c8878b0e341e243c1871a0f021e1c38d0785100e1c78402880b0e3c20244bd872212f228ac5bd0a29145e2de85168bb716e42ed45618b7615822aec5bb0ab9156e2dd855a8abf16ec2af5367871e4d9a2ecc5b90bb1175e2dc85d68bbb16e42ee5487871a521aa41c3172905513e1c8944ea87f0704a1f549b8c2a500a0eec1bd03b94f2e2de93ca913b070c44e53df86f64f7a9c5c0472715526602b81fe852b07f410086290529525e06993ad285a4fea406c8c9101a03a2a4ac5f90df521264838848a92719fc3515491845a0ce2a46cc75291a2d2aa47c12f02dd523615d8a38a917507447f548980ae52140ff548780be18bc1e45485817202d4016548386f61c5c08282fca90316c43ef85cca8ff166c2ed42b385620acc528547da8de1a82a3dd47b098a134c847547ba5a6133484854798ebe16643ca44bb872212eaa3bc4cd25a951d626692d6902b21b440a54738ec20cea2e8c5b10ba151c62968523170d51be33d86790c0551b61bd810505f151ae4678905920e2412a34d09925c6131c96d44bb8da612eaa33c12d013605baa32c7e30f25518e0d981208977037425d5461871e1974301545f8b7206cc3f285da867b0de419e545d897a12dc085851aa8b706cc2ed54598ca201bc2f5822911be20d642f8834a8af01241d05455835e063c0b9545381a612f2a28c0530401513e2dd85bd096d513631686290f910b360dd82cca8970ab461654498722034c25d54478ec20cf2748c7e31d2151161c884baa887041417f433f86f20cfaa20c3790ec20cfaa1fc65d010a0902a1ec59f091d0a5e1be829683bf06f430a81dea877194432992c2a8730a4ca1bc6870d06180aa1ac5010a7150ce0dc806f0455177e24187eb0bbd50c67fd8fff081e3fcaa17c7b70f5a1d22a16c1070a3150ae1bc86c50d920d02a14c41125cd509e0dc8073045550960de82732831508ea1086fd0d8e13d20eec61700920772a10c6150df5507e0648035099a4ef49e6541d91922032a0dc04103ad506602081de901f217c407476d8bee17e43b653758c5e4dd2a0bc52d0b9950563e98382a82716c43ed84790b9d504604d879b00ae00b2a07d39f1035503635a84d3018e03a4166883b1009502e0ed87e10f9150261c685bf0b7a0f22a03c073045150161178231080920ee487883aa80706f402281dc854f0a9c15e8a14a803184430792eea7ff44bc3069130a7fb037425f42e986ea0ba29fdc38d00b202f41e45193837206ec8c953f385da4dd29f6c02d02120b5417e40a9808202a29f3c07b08014f86098812d08014f762de937b005a04ac0d053db919a204648b881083b71d743ad8602815306f40ed40a5814a005c05441ff837e07fa9ebc07b08054dd60df9374a77f4b3c9df92b8a7931d7c2cc8796a77f104c7fa444b8b7e02f4225526580f6101292bc763095a157291fc59906c61e628e6c6590c054676967841b1fe93a4e43488d391aa234a748c6790f9123b62dc859d0bb5238e023839c913b1b4c06e82dc82f31b0c30187130dfd05de0bb818502f120ae30581cc904f189402683b2901719fc3534003800649823fbc267039d1fce01b80a08fe306d440d81cc8e971d843e447478e961ebc3a340078fc61e42001d2630006001a2f2c5f30bda0f8c1e2400380064f9c0e286190bca4f5c1f2840b249d1796001924700f63f6c01993e7038a18649ed81b5002e18142f993dd10421fdc40584190836493c92f83e50736130426f84ed24ae41b406493bf01d5000e9f392650c0a17d42f985ef00064fec88681b5245e00f4931802d104e41b401a882b0bca458431093f3103620843f887f711b2)) (q (ReplayFast.packedGroup 6 0x2b04a6a8a39064631d415d8b4b056a2ecc1548c15194a1f7ca838c9f0b9e232c42893c92746027433f837d12e61d541a48ead100202f49da93a70f3608940d7817302460c92400cca51582535463a87df1472541c15a8bb305762d2c1548c15193e173c4658851279202244688801191202bc06153a3813602744b9896f02b2058c1be8069090e16fc05e93a2a7930c8c63a897312de4f24a7d8c62a79322ec0c493c8a9f70df43aa834904f609fca498225045e07443d98325024606bc9bc94fb0341546e0978917117605cc0689484a79304bc48b822d117605bc0688275008a521264fc3230afe159c6568c9f0fc64f22a8cc7190f91545e1f595158cee10baa89c6cd0f9154460d78172aa1f1914a86d3971039542e9b3844eaa1321a446985d0917704bc45d5507835231d2a82c769067d540e36186fe958328e456094e3a9ee32a463a82a9182a53763f59492a9a708b4a6c8191288151660d19407069e538a560cac1194a160451c80930346535463a87df0b9e0aa460a82b528b232b4a46c7e3292551665d988cd1022068c191835529c605346318123024e08b464f876b067d501e2c189718fa2173a45fc22d0f5a1ec419f819129b122ee11694d911131ee419f484f8eaa0c92381c5bd109d0c8ea6a8a39064611443818ca50fd6534a381d459064728e4a6a94dd0e061fac0d88323275d215e3be862391ee218a191d4dd29aa06c43f585db29aa120464480af18ea53741a189710ac6167c2c98cad193e1f4c3a983eb056a0aa45d9835d18c604a42a488bb117e22dc444889110ae244c20e841f085e10b419283230ef6501c31186b527991c0ea6e81af0e065232a80c87d11a1523635294d48e071c0ca6e8a39194a31d415a8bb306c632b41ae8c630eaa53541548c150fbe06aca46897312de15fc2e788cb10a219fc1a194fb276a4e9c0f88225045e09c4192812302e253f607a80ef005953ee05e8069090d1c0ea6e8a39194a31d415a8bb3055230543ef81ab29aa52341a1897312de158c0b585cf11ae21ac436830300d253f4405870329f60482a7ed4fd090d53fe0f782ff032e4ed2a7ed4dd02b6535433f837d291a25cc4b785bf017a06849d3822f29f701949bc54f9914e1432a7bc2c118e953d6253942ca9bf010c1cd54dd9472537ca6a87e329ba31d2a79c5910bb515263ac83eb0a9153c6118865ea9df042417f54ed8ed61582a75c5610abe129c2d654df958232b4a6f8ca50b061f440d38343147211bc04985cf119a23444088801029a060406154e9a9ae1472a73c52529cb0e9438780ff0a19538e0928583034e233440880930299538608282fca96319d4a5854dfa9aa1fac63a8a3929bb0aa4a498c14a9b71d9409982d70681536611693a6a9ab535465454d7913a0d02a6acc75058228e2a60c6650f9e162c093875307d61df4a60854892371df440ac8151235534e22c93b919113f1e1348fc6a9a304a42a443b98772180aa67c05303fd51fea3f85cea99b06c49d754cb8262157aa64c675085d531e31783c6a98b049c2bb94c38ea61522a60c85f123152fe0d780f702e152f609d876b0abd52ee1db8448a9730c9411293a69007200c43454b78b3e52b2a5ace930b9d52ce0828120a96302bc21740a780f6029aa57c14d27b6173aa56c1b10bb552aea21806aa953049c3a984930a8d1ffe44587fea94f19fc9d354a58d124e9aa51c03d292f0154035549184e6506aa44c7530a8d51fe3be946991ee2332a2ec0f1024151662378a38a887013c02881a08307060c46f5439876e146aa14c03b03ad507e33f8292a82f215c46b541581ba1b4c16f541180764e52a06c015004203f2a03c77b0c1a1df2a02c37d292d4fb601f9410a79b06e4a2c53b7872251729ccc37b27d90a560df8294a6970deca21519d86fa50e2748c1bb281924960df9488924751eca3449218fae505a3fac60d0fe9247e30893ee923b4674965491786f2524248ac5b928fd0ace15782b29223104ca14490f8eba3a421d0c38f07410a9e15f82a6920f0dc4a0a4903836a507a47ec653280d23d61c7940491ab062c9db48c9870a4e6245ec035279920ae0da882a859706ec16541c7836a071a113c1b9044d08ae0dc822a845306e411443f5870e0fd22e7c5b10b9d0ebe1c283ae87670e141d942eb86ea0baa0f6c1b703d907a60db81e883d706dc0f5432186e60c820e6c1b5039907260da81c8839f06d40e742cf83760b3a436c37126950e0e1b8838289430e2425043b1870a0ec21dac385076912761c4849c894b0e24252449f8712127a2a4c5b30a9110be2db842e90d721b4435485790da215a0c1c8d50305204e46a881291272354449485f91aa22f2401c8d51005004e42f8012904b217c412484390be210a462c8c9118922ce46488b28ffb23243fe489f9192227a479c8f511e5224647a889090fb23d443e46c1920e1b02451c9071145229e48388a690f7241c43d48f7922e245245cc9171171221e48b888690a7245c42948db923e236a3fcc91f0ff122de48f88b6914b247c452488b923e222a428c91f10a1211648f884491e323c447e48b191e222c242ec8f110b92136478884c9187240c461489592062252441c9031105216e481885a9073240c41c48af922222ba425c911109520de48888369033243c40c47ef921e1fba44bc90f112d) (q (ReplayFast.packedGroup 6 0x36b472e94250f263a7c74cc2830ee6305a735cdd12c7a39ac74c4eb184de08f2735ce5106f20dec1be82db0bfe17c4b0594251cd658e4758563d844256cab1dd38503d558e6141963786fe3012b09c01f014556d648f95b50fed3b36b1b8dad1d9a379a9f7c4cd0d664fba766c2c72bba3b34b1c824512060b1cb095639847a397412389032c2558de1bc837b2a6958d610381ccac670a0c161560b86f20df4b0556318e5a1b92b17c01900460282b16c269039558ae30f86972c5558a630f9628ac570f3c3215629879e589e34e8642ac4b0a7c15a8c2aab53187c3214ebb8bfe090a728ce512b523aea046c08d0fdd581e4fd8b9305522ea2ad4c21d2b513aeeb038ebb1dbe182c70b4ebbac0e3aec7284b1196220aa458c562385820ab461156218e86587e3968322ac3b17fc37d561b8d8e034c2749444ac3300dc03d816d0141585e3318818ac2b0084101561386f20dec77595d31ce93aee75d8edeac1701e412155f582da09da75dd5f51c2e582c75d8ee52b52081412e8699039220749cb864307a23b4ab08c4251191582e1bd837d0c36582ab07c37906fa583632e80850485581e728837b06fa581c2f6960b80a6080aa6ad4d50c8958263288818ac0f5764728837b06fa581c03481fcac0f014c72856058436500ab01c019293958062fb8402abff0de41bd95d2abef1824afb55fda73621d2afdc60b2a1e20aaafcc6090c8a239447886e10afe15cc6c34e55818e3952afbc6b52bc157d61bd837d2be718bc02f8202abe30f841cc55ef803e0282af6c4330d5557ae30f83aeabd3152c93255e780aa0f1aaf2c6990cdd578e9de81ceabc31cac26986e4abbf184c275934eabbb0de41bd95db81ba1b4c17055d9807a0e72aebd3f90cdd08f61bc837d0479575663982a91825574e36482daaba32b0c1a38c64ab9f0c643a455cd80f60282ae5c31f0ca250caae4c1692699571e0b781432b8b2ad455983491585570e3958322847b01e411e4e5581d24f0c4154e519ca21f1c3da837d1caa1a8c34c8c7318260aa451b55c18c260e62adfc0352b7156f63978322ab771afc06584a0ab734ef40e655b7839e1b94adac8f1104156ce1bc837b05b60b642f88019272956c630995af807a5272ad6c03b2b5718549ca55a986f60df4ad3c05303f94e8e24093a286e70dcc3aa88da98b7319c1a48c5aab4b07040df8292ab471f9c35155138da2544aad0c7550ef9548601694852a41071e01a81c6ab3f024c0d1814cab3b184c9dd559b8366041c2ed87af0a351cce38485290e6554560599514ab334e6c2f55539a85a22a63d787bf0d4522961be81a0912306ac05795390ba11e8605788a9114a224446584310f42561aacbc13b0ed61572a98c7d12a6156563f48744ab271674ac8c7e92959563e1af9440ab1b159c1f584552601562e3f48489275d56263ef9586a6af1ec49ab8296ab0f06ac23a85d085d71c3c07f82ea9237162c48d5585904a205aa34d4690f01246e1a7891aab070864109914cab0315dc2b88d6caaff098c12e8fbcaafb098c12e8facaaf73f7c12d9112aaf3453412d9022aaef55dc936872f269155de395873124e14dbe0a381491f41406e9b7825d04b6406aabac1110a3955ce3a9947eaae31c2439a556f825605ba95fd43112224afaab6c0db01ae0682ab5c4af0b5155a62bf85810ace2c12ab3c4a70a2955961f294faaac706c42ce85d8aac35584549845514e1558623784591a9d557e1bc812f03415576097833eaaab55746c7d5551b1d5576aae847908ca353aaaeca9308c229c2aadc689017a1132174c0ff05d122ee1b088baaab31d64a68555788da555622a8d50aaa35544549846d152d554e0979446aaa311bc2388d8eaa9f1b2437f4b4b825e2d2a47ac689147202f414b88f503e207cc1e3844e83f302e40fc8296aa9b03c407c802c813f00dc04f554b894e1462a9dd53b026a0b62aa4c07b18e9551e244952b8d1254aaaa2c291032e0c02a9dc89d2a760b6aaa1c65b0481550607b8172aa7f069c2369406aa7b1d4c3be4b098afe162c584553b8da21572a9cc42f11a32244468553785f21c6c16f553581a20b62a99c1110a3554c62e694690ef551fe3e8947eaa5f521414b552d87220e3c2ad552b817a0a5aa7cc4af01bd0ba638782e8a8bb0184032937928ba00b2447d4f9111d54a63d687b10abe549e0c893a4aa4b1ebc3d88ca8aa4720540a648559026215248dc1250eaa246c0a65521845e4e9aa8ec107287153de0c8855ea9ab4e5c46c54a583de0a4c14887bf194932a60f78297194b065c17f4c89845a28e605e94a4864728e4a7b8ca906461144a8e8c890cfa5354652951f8fd61a9aa8ec4590645546e09580ef02e5541e01c9443005953ee01e839aa9c718ac1e354d588de0c8aa5bc5ef0bfe1bfa631c23318c54f2603c8c75806e028a191cc7514720c8c16086a519514e8e3f593ae995b06bc0b74c9f8fc6202a631c2d100593056366872297671f94a5b4b4b845a5102427c125109d2b06095812d005925ce083851a909f0d3c427496f9172223245dc12f2881200609580f302e50c8e51c94e31472535463a82a9182a19fc1918cad0f371f8c3514323994a0c8c56094d518ea1f7c51c9507056a2ecc15d8b4b0552305464f85cf119621444b9896f279202749d1879b18c622ec0c4951a8f37) (ReplayFast.packedGroup 6 0x16ec27596032cc9349e2dc85bf090d34362068df6997b17142758e131c021acc39594d495db1cac70045c78f1e1c02215c42b2d5d17162de85bf0c42187c6ef94871bdd15061e8969f1bdd141656f856b1a5510aeb5496b3085610447718f2f0a8214142a1c72b1e3d15063d987c10e811416797969b1e3213247718f1f2d363c6428285410a860f44b4f8ef28a8716e42dd8d271a5634542b580f715bd15062dc85bd0b760f7c77985011aee159c6be4505882e3c5224dc5bd0b7e188430f8e47290e3bca1d5c49b07561fba281c5bd0b7e188430f8e43290e3afa215d6b32d523b8c3d985bd0f8216fc3a08ec51dde3b5c267872b0856390c282853f0a063b441e583d12cda3afc2fc83c08a0b390c0cd85bd0f8216ec6b289c309e64ff473c8301023a32f41728e8c8a0718840db872b0c120e1c29f8ed12cd259b457686ad0be223649cb8645040a082c281442b9dde3b5c39584cf0c120e1c6cc85bd0b7616fca438ebf0c3e0f44214842b0a7e3b441c893fd2cd259b473c8aed0d5a06ec40c88f90dc9140ea088e1a8857066c2de87c10b7635944e184f327fa59b42fc811d00d20bf4a2841838a8615040c144298b7216f42d785bb0b7e34346958d271a3e10ac21485c70b8a150c2a085050a06060a780c5bd0b7e3934a438f00ad73395ca438f0cad6f16f42df8e59290e3c42576c5b90b7e0fcc6a7856b01ee2bb2b36c5bd0b7659b2b5ac5bd0b7616fc6bb83eb1a855ace79184131efd5ac62de85bf0c42187c72794871e095aa6b57938b2d515abe70284111be55ab636496ab81a20b7ab54c9111d895a9e1109410ad4b1854b514eeb8d923baab51c03b27055a862dd85bf27cd5a2643788970942127c2f383eb075d5996aef85b9031a06542dd938b2cc9580e3c785a2a917013431283b0a79f1acca4593ce9e1351ac39c4ee39e123b8a7c3c21d2ca53dee13996849eaf0154a044f278f761ecc2dc85bb0b4616940b687929e133c9c7848f569e4f3e1cb448f272c06137c2078f7aac0716ec2de84b9289e3dae2f896029e831394b334f099ed63d042808f092d3f16f42df805507c20f0ab4ec3e52bb15a6e2739668ad135a247ab96998b7a16ec2df840107fe008cb4bc5ff097d30fe1558c3ead2b0d041b456938b7216ec2d1569189da1692b47c5bb0b7e021432e8406ad1b1e3c2d3568b8d920b7ab44cf411ed61404784968107c23b8ab43c5bb0b7e10041ff80170bde5272b42c61528315a0e2de85bb2cc15a062de85bb0b7e0f041e185f7003e101ab3dc0e92917522c3734f419e821f143d996810d4659eab40c5b90b7e1a342455675808a077ab39c5bd0b7e59ccb3a8d4108c62a127a0d67d1e8159fe3e287b30d4559f62dc85bd0b7e59f4541845514d159f623785b90b7a16fc22c8d3eacf716e42de85bf1af6350422a848b1e8159e61b18796acef0ae41608bc4aceb16f42df846108f229a2b39c5b90b7a16fc69f8d7b08ca2a0ab38c221293559be2de85bb0d5a1acc6e0966d81a612fab35c8f111c959a62de85bb2cc5599e363944eaccb05bc2d2566381a612e2b30c39127f9597e6da94871b452bde02a83c295e72bdc2b48af2acbb1dac09d833eacb706fc0de8222a98f017ca63565988fe1132490c5b10af61b74490946b0e69595e2728398acab1f9c3a4474b8fc61d2ab29c31305fd594630495e0ac9f0c74120564d809a07aab1ec26911790996132963cac974f149f85649913e2102b23c7bf0d41591613281ceac871cac29956418b8216b2b1fc75f0ab158f60a193c5039d58e637096378cca18fab1ac5f703fd58ae32e8404ac1f181cb15960baa1a072aaffc5e907e955d62d181310b5950ce2d185ad277b04c42b04eeb864e0b7a769c65104ae50ca74fc2ed040139d673a83ae9d3b232473ad5fd093d385e17682dc9bcf09a44814dd7820e145a6e8c7212ae920fe2f785ed08660f1400f8402906300d418f80c7045620c49cf883f10360b3c2f181ce90bb152ca2941e78fbe173a038c0711c2e375c6f3803503ce3b343078ee483cf39d46f380c7006a13049de407180e2079c76946bd8046028a35cc6110d6a0734166883b1035079e6d6837d03ce302c144836f9cba0a0c72841e79bce134c2688eeb03ce3b62173cc6b18160a745d6428984e208f2143c0c72779079e1bc816d02831e3c1b440719d3e385c0c5819300e205bc0a081e683cb39440db837906fa07920f3c27f044d07960f381e5102e1fbc325806d0485089e1bc8ba717520d1c556414184ce3742038ce171bce375c73a8e5106f20df40388e9d1cb901c606380352c1e582c7608ee50c9617bc2ff83870c1e3b3440d8825107605043b78070828339440db837d0e023bac35a8773102e0b340f38c1680e300d46cd860f04ce3b3440d8821103e4e7c41d885d27f201c472e960b0c9619bc34c8ede80e3031c728836f063e1944113822b059e0d641ad82cb0cde0a2414380710d721af43ee814105ce060aad9c00f059d3b36b1a8e509d6b0d245d4490d90d6243274ec31f0506300a421c2cf1086205a737c83b10b12ef61aa8bbc9cd7152c2004dd79d9a385c728837906f60df4aff82d905b656cc01185ff0be2090c7358dd71cde509475a82832c6e088474e563786fa58da735c37906f60b6416d85f10bfe0df401182431cd657fc72887bd0f6a)))) (q (q (ReplayFast.packedGroup 6 0x6d460d842b1c26307477185c50c160e1c46c939715da37dc77181b71bba182c2e285b90b7e3804245872b0d1a18fa576cc1b0b8a384c60e838711b24e5c34b8aed0c7d101e2dd85bf00f6101a60dc64f0ca237ccb478de08a8337ac2a08e0088570eac6cf8deb2bbe10ac7024543a7ce37ca0dbcc190a8606dc60d95df1bd5306e60c8deb183216fc0db85bb1c264f9c6f98ee30f661f0430b8e010e821caca128c1a983b16f42dd86b30d6a37ecb308de29837383470987bb0f6616ec2df8de50f261dcc6aa83eb1b1930662a181b702d21eec3d985b90b7616942d484ef0f2609cc05245a791c218fa172c3d11dad06de2a183ab1b3e30641728ddb1dc606dc6da8def1b821ecc2de87c10e82371c3958501098a3572172d67105c906de1728dd51dc606dcb388dda836f16fc2de94871b4630643038def1b820e24b378c1b036e23e42d386e10e56371a2d3c5b90b761dbc3b985a702d636aa5ffc8f92c7106de31081b70c0e3072172cee303361ecc3e08da917fe0bfc6d182e50e86587c6ed4c1d90321ff43278da52d1e36e260dc4c51b8d0b966f78dc10b7a16ec27793691b4e0b946288c4f0926313260cc4ed1b612ffe6d48dd51dc61f143d987c104321a8c34c821d29361d0c6ed872d17211ff60dc86072c11150e1d58ee30f761ecc0ca85430ffa1dbc3c887970c2a526cb3a826d284a0814122958f1b4a3754b5686510c0e1a646d3866f11d64e141108da917fe08746d14bff8c420a0c17281e88ffb150c1d58ee30f8a1eec0cf87b30b7206542dd87fd17fe30f461f8cc304de1a8c9d3833f197a362c30a96ad2c0a30647bf8e571d6639b47408283063e306c2b48c1c983306543dd833f033e1f149d38c191cfe3ab47348e4f0d320c7c1418c1e9833067c3e293a70b7216ec3bb8e3f1832396a661c04503be364261ecee30f8a067c3d985b90b76372c6ea87710eee376c6d586152cea09b4b0293a71b4a1a8c6d18c1985061a6461e856918812ffe77187c5033e066c3d987c119f20bfc5ff8dcb1baa36a46d187710eee376c6d5967526d209b46d393a71b4a1a8c17282830d3230625ffc7c10f662ffc3a48cc297ff01140ef8bff1b21330e0cd87c119f20bfc77187c50f761ecc0ca827304de1a8c19f8cbd1b164da46618e9b1d023dc47598e6d06fe0c7c3988cca9987330c3bb8e951eca0dfc34c87311a01330e0cd87c105fe3a247398e3f1d560b9434c87311985364665e8d8b9f1e3e0c3bb8eb899f333e410e949a99f332f46ed8f8f1f061ddc61f8eb8997b32f43b887751baa30fc7594cbd9b963dfc3b98ead187f09cc5ffc16706d92fb616e83408ffb150c1d58ee30f8a1ecc3518bed17fe1ff47bf869919552ffe3e2819f0b76362c34c8dd504de4e9c61f8cf88ffb2ffc34c8dd52d421ff4b4d8ee897ff16e46c84bed8f8a1ecc35180451dc61f040ef8bed0e8632f434c8f8f1d361cb45ff82b71a0932f665e85b90b76362c6c8c5671b2132f67bf8f831d2a1a643968d9497db011411081d68ffb3cac29f8f5a8a87381470683ab1b3e10ae2dd85bf27ce103c6f943ab8756380404c83ab1bba1ff42158ee30a865a3c6f086510372181c5f68deb09be15046fd8389197a343610281dc97db5a1c6f5495989c2599a2a1c41b1c090eae3fe80990856150c1d5841b1c590eae1d58e1a8a873b8c3fe860708565a3c2dd85bf12b2150c6f78ed717da39842818ed10372095c328838911b24f34438828108020ffc00f85f728123afc1e88501104e390c10e81fe8cc3198431f4bedad1e37bc3dd81951da21acc35f8eef1cf2385419f96ac8a87150c4acc9592d0e13b45f6841b1f052fb6b4384ed1dc62fb43e089590f661d043dd84ed0f22185c77187c50d465a742dc85bf2aaa3cf43b886991b292fb6395841b1ec9256627896868ffb10ac70680991c6a5a647ad8ee90b7616fc1ff85ef1dc61ff44ac87b30b721f04b43938b294213047c78f7f03ba3dc43a086b3040a1cacafc49598b7a16fc310861f2d711ff61e596811e1a0f447b843ab89da5a1a04ccee327d220749cb82150c1610ac3e287b30b7216fc35180990b8a383434c84190c8637dc1e5848481331f143d986a31dc602641d596871dd2150e20d8edc87575a3c0e2808904f24fa440d825b006606d42de85bb0b7e5a6420083ff00da007c32585f72812150c34c8bed17e62f7c4ac841b1ea20eac7824543904a182c0da8f5b1e1a0e2430f8ee9102e13c43598f8e81331f143d986a31dc6026427687c50f661a8c2dc85bb0b7e10041ff801f0bee502424587c50f661a8c2dc85bf07ce4d647654099a7d2207c9fc88230ffa096c019860b0b7216ec2df84010b4a168c1ff806d027e1dbc32580990182122caf28f44885710ac6868e211d8a150cb4687bb0f665a4c3c996651dd15a362dc85bb2d65150e771860b27d220749cb82150d32104c24d968d1e5e150c3204ec589da3b142098ee8ad5f20949f4c0330c16096c9f454578c2e515a710c42b1a1a388471a80451dd213b4b5d4e219a1a5abc2098e21008a3b14b5dc61729395ace0b585a4ad5f10ac68684ed08263b12b54c40b1e915a3670a84ef2cca3b12b01c5b90b7e122aa6ac60b039538560b585b90b7613bcb464def89c659a26efc6210c3e3854a438e1c9a1b37cc6f58d0d1b330f946934d658b72) (ReplayFast.packedGroup 6 0x2dec2938b7c88531b1c25f41b7836e10a42de85bb18363b4436384bf08562bb470d442b818a17ec305842a983706dc2fd842915da386c30580c9085700d410a95b8836f3b5c04c81b70856386c60d8ed10a0202641728ed70f6616f43e0811d0e923a343988217171601a468f4d27806a4f140e64af584d2583a579caf315e9341e30a821b2729330e69c8d6908c629ea282c21d00d510a6726809907a2141472184290b7a16ec2df83ab0856368cb4d96a11c96391c2808d0707d63462282ce430a0a391c04c87b30f82362c6d18d271c9e577c3a08cc31aaa3c9a693c5051a4e391a6c5ce570a0a104c7234d5589be362cb5a450581320e1424d968f1c7206e4b508da3075617ec2828e570c0e1944721968709d6137c72c8e4b019214043598cbdab321282282ce431c9e5a846d18417197910a604c83d1007a17ec07087b30b7216f40c681950f8216ec6aa8e4f0852391cb508da302e2051456b8ad915ba2b6c29385690a0a2b8437987409aab02641e887b30b7a1f046aa87411986345468f84df1b1714047254d558c2613ac1cf442981320f446cb80e10b7a06340ca8e4f085239643098d552cae368c0b88e4b028a140456c442987a21ecc3e086d70e561d042144d55ad42391c2de85bb2bbe184c7278d272cae392c280853f1a31349e1f284091c9133e60da88bd281e23f2661ce590e56393265ec3e51c91210622b8b768bf717ec4208eef09a63b5a420c8410bf61304627d6671da121062fd84c71dad17ee2fd84c10be2513c01e968707360f9462784c7108117ee260839907ca5a1c62784d3098e2104b3385fa989f3c7c79c840b1ee1210678c8f3308163d6a2fdcf2f2d523e3a281c3610f290fce06880fc85db184c9a741bba786363204cc50301323bdc0dd83e51d7d06ee28180991a4e3bda04cc50310823a8c34e87b308a21f143548e4505da06ec2fb849b15da38743058099042a096465e84071de60fcc2fd842a87e70e1c0da85bd0b7616fc60d8cf9190e325c64e81c907e61264ac248418a061a743d984510f8a1aa417681bb0bee16ec42083ab085632f460d8e15080e33e47828ef30a7e3272420c50305da39145768e1d0f6611443e286a90bf700d434e849b0b7216fc6438ca308b630fa04cc2ed037617e4305809884cb00d40e74099813217ec01a82650982599c67c84c71e0117ee2de85bb018a032425f8cf88a0716fc2de884085db06ec2fd85bd0b7e5adc28182ed1083521cb4f8e428a0716f42dd86b30d6a33e49fe884085db0bb470e81b51c8a014cb5b8609037617f42fd85f90bee126c2818cc3075610ac10a8cbd007259b42038cf91de60e2440c86531cc601e401680c501a2313c4204cc385da3874b5b80350c1208540e6882111e23552281c60911f2355428148438c7a1b92281c8f911c218240dd85ed093610ac10a80391d7e0474421872d0dca191426083cb073d0bb672281bb0bda0874a0841bb8f661f047ab8e4503762104281884305da38745768d8a85db06ec420850310863d5c3d987c11d7e0bb42158cc31b175884b5b4cc38f661f0430984f10e92553a35cc03707db01e405042ed83762104b418cf90a06210c01a82170c160734411941d1e02032426380e883773d5c722805309361f140cf819b0f8206ec16382ed05fa08041018205043a38749d3860b2d1e3bcc1c386b92d6e362c0638035039a206c411941d198633e435f83ed1031313eb478ef3070e06ec03c8c4f04e220ec0dd8819059e192cb274d8b9c8a087470e860b040a06ec24d83ab085632f460d807919f21afc627816704e2027a627d68f1de60e1c75182590392206c40c864f1e191ae642187b30f821b5cb1042ed9eae39146288c4f0d7238747228aed2d6e182472286b505da20ec47c8d55abc23c0235ccc4f018e0b8c722860b006a08540e686b91036208cb5b883b283a0bb435f8cf919874e3cb334c3f8c1608542a0950d0399140e7ab850295db0874ad648418b7a16fc6aa449b8c3e188424d8f0085db0b8c1768e7b018e0b32281ce45043e014c74f449b8c42187c24d8cc32d6d126e30f8621093633e4b3384e50a05126e2818d8b0936187c31085e70c365a7c7228c51043e014c74f82e303ba39ec61f80cb059a2104a0e8aed1b1b00d407445a582d216926c5c61f0c423634b5b8d8b0a05363630f8621098a133c2698cf92d6237bc2154d8b8982187c310966719f2131c26183ab2d62577c65e449b8c3e18847808d8b075632f46c68cf90936130c26296b10a06577cb5b449b8c42187c6c68cf91086362c0db8c3f042e10ac1d58cbd007e3c0439887c10f661d242f085e70b7216ec28196a109363644b5b8ccb11f2240444b8825039a0014251853f2d6205a4b484d918c2613c41cf8069170136366c5842b2d36140a6c5c19b031a03840904d559cf6521c71d4cf98b7a16fc72594871df5332e2f085e72c61330e36b861f0c421ecc3e08cc2908716f42df8e8f290e38f23f8c1b51086206400287f099871d04ae18f00997b16f42df965e98a3087ca284c4f823a10aa61fc5bd0b7e377a61ec1b904920a0c47e4c1f80f208fa60ec5bd0b7e2bda60dc4e92cd12bb69c5842a8b8b0854771442b885638322a1c2ed05b50fb62dd85bf07de0fb464145418c160854b13442b8756367c2dd85bf0a863b8c2a081b71bba)) (q (ReplayFast.packedGroup 6 0x1dec0a5c81502955b161a994b886431d54190488f874a1c3c44751c3848e09748e156c38e5a4c6ab60d6c12276081c8c156c1842a083c86a4fcb8c2e1854977424b9f96092a211c58508455afe52796bd853a2872b33c7b10f7e599ab5dc59929952e7e5e482a9173d0c963ce8324ad73121c35256b7a6fa173a3ffc7ff01855ad60118021017d27e65888b95053727e4157829b142927e64ff82a313f12e5658889df13c20a744f34b1196220ac415d82a517292c4658882b5053e2ca2b59c11106015ac607f850aa76f4edc50656a980aa1122b49c1850ab955e63d89578911f223c2184e938b060d547494cb3821612f2521ca43056a32caa5ac7df296a21b2b48c7db0ba12e86150940717415a3e298845b29715a3630f95faad031f1c3e287bf060259f619881a0acef0a04101567181b206829b2d3651fad59be3bb877324d559b631283b4979711645ef4ba1941a2e841548bcaac9b044417f563ba73e01baaebd63b10352f065e082c114054e7623a87d72c9923beaeb881e91d723ac477939f104a4e740e5564d835614c42e8937da6fa030a5dbc6252c9911de0b68da888bb11dc22e8a0293fb2edc16089fcabf30364afc5669834a0d5448356678dea1d02b32c8b910c5597eab684bcaa47049ca91953cacb301e404f5657806a072ab29c451275d053e2c18e5727b6053ab27c4e32b91592e1e280b9052154366438a3708c6328a9c7d50d22f745ec9c742b9856e0ae4525563d856e0ae45294b5396c60c1c5a955e18432083486e42a1abc20adc15c82a114294dae9b592530d3249425bccb7908aa2e32b1cc05b04013eae08b81a084973eac12556318cda3a3aaf2d5e5056e0ae4523562d80f6028a9e2d41506013c9ea8682b3a78a0acc7935627895600b2b12ccfb08aa3392b10c13b0681448e891912eac13017c0ff50eba28a0934875424ba1de092c7df4fab84c609347d555f986520b7aaf2ca61056a3362af0d62514a20a7450f53c5a78a0acc4f955cb8d324b3aadcd31b0d324c72accc7b10f7e1d22ac7d143041e43629c4c6fd0c3107ae9c481eaab0359dc5035571ab021a6cab85581a29a1a7489e54b9835a52e29fbc07727ed55e6244957383664ebaab8c69922755406a8085d0921321bc1d9487d90fa2422aaac32d048154fe4358382aa6705b427e5521874a1432a8bc1ad0a6252e2a86cbb113f60b045d45509940a0b045e14e93a9023a4c43654b98fbe542443654a98d12122aa35c72d268151a65e6944f8582283aa07c2212851501ea0382ad055627faa03cb95058227e29fec16d01494fb6ab684bea79f1ec43df87409e133c242e8512b83de3982508c6651421448e895840f22454f363c98a11979e0b0450853c5856a0ac45b153b788c62f7a9ccd46b0ba14e3e6399377856a28da9abcc73056a19b454c517b856e3ebe15c8a289f07587c8e44f57a246104c7d84f4180f2028a799c0d505b93ad65da8eb5174d3c9e15b8b3a9e3301541e24f018d6a031c1674efb9df6098412f8fbe9df73ebc131911e9def2d9c1ab8aa09de701140eb4ecb8256037a762c1bf27d93ae6019964a9d675694a904eab8caa1012751d44f276d3a6e30093989d2b1824b184af580662bd2490c7cd12413a3e2b495728f43117c3d04e55806a3952448c46311213a36abf95789b2f15ac6cb4e89806658b2740c03503991d2e1bc874a9cf706d4b1e4e7384aa572a736c56b2b0139a605c93569cc702cca8b4549825215220fac571295101be12b806e821b04340fa4c4f8982313a730c1052ca5396e30996569cb319f4b2c4b4b86be2d2a72bc1a7280d393e3f2891491fb06e447e48bd836a22f2436c7df10d930660708c189c9b16ec9bb4e4b8c3e18848bd4e4986ce0db40978340814f010c0534e478c2e5092166c4cd059901be0378651045139162a584049c8701140b580fc9c7f4eb407e4e3d8e4254ca490c52d124138ee03c8075274d38e62e788d1086138d63ed866528d254fa710c0230032058c0504e1d8262157270ac1b10bb1384e02e83c29a9b063c0c3817088e711cc709845f08ee3532709c47314da1174548447388ea11cc22d8a6e9c03189c1e24dfb80b206826fbc46708d611a454841f583ea0bfa6f9c2b905822efa6f7c62103d537965a38b3d0a562d026f1d51305bd362e2938d8a9bc3197404285990809377e34086029bbb1ee49d24db98106154c2024dab80f209026d4c7b10f721e426d3c7e10e8136962b394129b47048c0c894b8989f131c2698c4f1ddd365e0938d969b3f069c0a54d97834e05326cac2b70582282a6c5c7d72ae135562d08170859b00d49e741b78d6a0b3204cc1b71aaa02646e38d651eca106c7b84099836e3d046c580991aca3d4204ccd8b013206dc28086131aca5a74b3e8f3c9b1702646aa81b70b7216f40c681950b76158c6c58501271605c46c885810aea35ca6c8c5b90b7a16ec57c856715f5362e6aa81b71e82184c6e0969d082e3cca6aac1b71e82184c04c96a12bbe35546c58d911e325a742048f329b23184c7a095df1b165a84280969d1b223c542078f449b231f143d985b90b7a16fc2e18d3f08ae1aa46bd4d8bad423d4479185012d3a1f143d985b90b7a16fc79e84271a7e11b43548d409aab06dc30995df1eca5a8478f84092d3a3ce260dc89709412dee28095ba8857) (q (ReplayFast.packedGroup 6 0x43968729622adf31a7434d9348ac4701940504c35ac4630d46764c479a060aa46234c35855230d2b7ad6f514955bde928872b24a95b0e92796c3263d5bd653d82ab143133263a98cc8ade719f43e387c500c2045cb6956cf806e047c08b96ce9807300c1a48c16ad9f439405055d58692289a54cd6cf14ab575454c4a23944629528cbc22300a6465a3bcc8f70ef15bc62368a50addf1efc08694e1017e59c6b38802caddb088c03082029e131f5c38485271e115bae06e84bc980316443c845458a8a31225cecc07181230345ce8c00add30aa4b73c30718014df69be85caadcb28a41918307144955f6082957c9a07340c1568c2eacdb0134b364545980a319c634854518d95b8e51d8355139d1516059854495332a6450955d5abaa0b041568c04953328dc1558a289447288c1558a98adc30a0c67c544b88fa55ca619d6e118654d464b98439275d33ee72783689873291c9a88a60943730e4a258a1a943b33ec50e4c3998720ab41548cf499f733ec16096e4987330941608c38943b2874548544b949a0aac5424c4398860aa467e4cfb99f60aa462053518556285a622d6e326a234041548c44a6a34d44a2556e3adc62a5ab72c2ad1851287650e82ab149d5b8e9a88a52adc30b041568c20ad23006c01280a09d371efc74d82fd2d2251baaf7c0152bdd470eb1782de986730cc1548cd8a0771ee43df91c29f4340ec0198fa099ff1f3467f56718f8e1f1406a9670acf31ee43d8859f2cf15b7e1198086adbb0bf410f8300aa030204aa243dbaa020f6ab6cc69b26855b5e3ec8382ad2300ac16f56278c4e0f22b12d2950d324a4aac0c6651d1d54feac08560a8ff1994a3f4c6398c654fcaa255cf8d920b72adcd42118e5563e3eb87d919f556062af84af0b5955f602d9196aaf756e434e869b2679551632b8242aa7f008c16f55218c4e0f0274dc10d1d35542613c827f06ba090a979c1c1037a09e2673cce725e614a42918cd099a714c42938cd2a8d35894236845719c5508655f834718c1465e3e387b90f8a1ec48cb53f58caa100a9bbc6c928411fe617487f926ee19fc15953778ff227e2872c7c70f8a3ebe03b807503413396237845513d5290e06c832905b122ae02c83c4911f2e3c2928b8a8ff3439417487f9056e4dda3fcc2e91f5e0ba487282a10f7e44ac6808a4300d22944150868919ca02bc33895e5279a117c5ca8cf482f714a444787f902f654fc45553cd8f7e467c4b952f399b614846774ce799ee334c2978ce6a33f189c78c5197a89a080a872c2e921ca19fcb6b82b514254396174829f053a28a2801c2df060139be1c8838b09e5377e1c896269b2b06441a04bef8e5a4cea510cbef14420ad46164bef853e0a745294bc784ba096c7d24bc58dfa4d025e0c04127612e9e5d382610492467a5d3d197049a488a5cbc24d21c92556abe957a921b07040df81c32a8919ee0d985df0cf619f45f74907972e2efa174c2e92c0d22460d28355120e2434448468b8bf217fc34547598b6e15243ac8954941339bc1ad4a07955a0d1c5d3491394122f32254c4a90a310bee0df81c305f50dce1b98755069e244c3bd49fd8b6a07d43a9895591721eaa494c6851bbd0ba633f82e9176122463e686dd0e69151622f888e85d30ba43d881b3275e1a2433f854509111fe607f95208a8b01a480142e985d236545e442e9a0062c444aa90030d061a1c344829b0f7e51a45e08929225627f417485272b010ba638584610fb6151416081ad060e281cb4888cf120a0ba436b87348a8b0dd423087db0b621ee433889ff178a06ac057889101fe5a441f488cf1196229c46d87f90a16048c2a284910ac22f1a4aac9550d061a1c14d87bf28d224a4296873b2a1125563ed90030d061a1c344829b0ce21efca348bc112521184895873b12e650b44fe9509074612cc363870b12aa0c1c0d68689178211843dc87b1297224841a193cc92ab27fc5e381ab015e159471c492992520b044a989550c05043e28c8515021e0f12930c391071a14528c3c1ef11a9400e33f8f2697df1efcb6642e98e1e03fc3dc87bf114e21241744547a7ea4982094c7590252151a5f5cbeb17f214945f74beb8a6214a45f54ba3a08e081c81e4b9d88be02bc447479fab1e08543cf42e98a160ba424882c70da91e7e10391868e7712a4a1647378e761e7c39b4b9b8f1e1bf2494c929124e180a5ccc4a90a292aae0d985de9407308414f8a4685375b6414d829d056a4e3c33f8a1285374e3c33f96d90f7e27e414d8b9f2b9e28240d985df0d4a19f42f785ed0f623c644b98a029413283c1548ba2940706cc2ed8b97173623b42c780a507fe2aac5018a07141214a41d283eb25e52aae1548b99173a2aac29483a50126400a5cdcb972aca2e6c5018a072dba28125cdc2a917322e6c5ce96dd8a5e0e949584b97972e0aa45004b9f973e282ab6dc52f19d55b665148ba9271e0a7cb6bc67f18095afeb5f829f1851573e18c9654972b14a44474b118f621efcae7429ba71e19fc5ca820516220a6ab6ac0692d715b4e05f81a0972b17049c7867d172a5ae2b68c5312d892e569c7867f00d22e52b67c6a500d219f42e08486ad9b041c78c851aad97106c7fc4cb38a3632cc28a56c980fa08fa4b7c54912de398a8e1c561031e1472875d1c321d55b1e059888f81fe223a40ac753024e) (ReplayFast.packedGroup 6 0x2154acf574599025d0463c55b78c2256daba1c97712ce5d0636e8322ae7f1aacb9c8402ae7b1b3c36587c8ae77243c1205739816a4e9ab9bc25b27d2085440f883905855cd605a8240ae6719fc71d8c74ae6305b43f956498d8a1b0c3e441b78c2a1c0207dc6b5019606dcb2484a081e703cc07d9484ae5f1c4c3888602ae5b19fcad1572b82425ca617f946d0e365aaa9e2c72127895c9e18b934aae4b166c2eb57238e2a1d02b90c3b72872065c226571f8632088ab8ec7172255547e240867d2a3d0ef63af875b0f6e369c37986f119660ef40ed571b8de6369a452c5bf017a2292b8cc3f9089d5c5e3f08790ae2b02240b7571387c6525ab88c6eb1b4d5bd67288e2704163d9a5b1c4e529392cce38a851a821f17b42f8810f196612f401083c493c3278459989f305522d8a61acc352de9548ea918b68ae1f18ac3e44c3984420772619cc3318712ca630b839e93c32ca416082ab13c12ca659482ad13cd5c363f485daae1703d4077837d290a068409694fcae135694016948500a60a5aa3ad2ed28ea42525c8cb6513ea0b045c857078c6e2d228b1c2070426458aaf2c1bf053110a627e842909e94cce02c83c29be715bc249933297c700d40e680e3a786038a15cc6c7096d0ade15b82b905820ad45f142b7856e292a62ed5e5140237cc5eb4bfd952e0ad45fe4bc398d62eb41a28c5c856f29ec15b8a048e7318dc39c42b997860ae46765705979a58f468048038a4226aa061c1a90186200c1c148ab8bf222aab81c06b009e01542265523970218dc5bf409183460d5c0489522ae03011c1cd56ff8cb20ffab7dc5a10f314f160888e3d2796343c9e256bb8f5a1edc3a0564d8f721eb43515609820a0c0204cc0991dc5563e0d995538fd24eba9f7c7e70d514efe06495be81db00f403540e781da001407342cd8c220b32928c60d27dd33fe3eb8cfe89531c642544e898faa563a5ccc719173124560d989149a57183c7444d1f8ebe5aea39dc7190e75346e390964c9a1f18bcb044cb786c2554a0c1c5b303052036064880c96d7343c68d8d2b0a3e347a5a7cb4f196e0c241858cae911f223c5b54cb7996e0c1466d515f887238027f9d3bf2df610642058ff2a21349448af820b221144f691a922b08323f5a873c40b2451346e687852d1a35343e6888d150a4e343a660cfc719824044128913c9f8b3f14134825721cd3f167e282531f615bf632a83fea8634534a189022adf73ffc20692c2ade74abc1e892ccaddf44dc8c0820b26355bae313843f1e3118a60298628a37f1ee43df851d21d3063c2ae4b798d6641fa420cb7908da2102660cfc7237d32c66588305061633025b8c4df28ad2d3e5ad8b71060e2d3a7e3d0e904a63f1a874cfb704ae43a258acb1916460c1c58a4d4f88ae353a658ccfd061232c26b7cb6116a20c1c5c7463b8c7a18ec6b756e9898e134499950af89a6133c26290aead9f1e4caef8796acf3182c9a456718c16183c97546298c5207fab11c20b2bf548de91b84cd2459568635a86e6aa7f1acc37354cb8a5214bc4cf4d1b8a46346a5a9cb53172152be2338469138d2dae5b88b6d0a4e2daa447c88f0a5214c45c3543184a2471aa0bc60f0c0e450a9ccd2e125de131496c5351838659c295fc6d32dd5486630781cc996b34bc1838cb499cf1f1c3e28c63aada12e2606c22d025e0d7419f4c07845a0d7c13b414b82961df236ac0d30da92e5672b9417109d2856aa585a88cf704d4a9f454598ce0aa4603417b855233ba086c1b30f621efc9a840b382f61fe43df94cb0366043460680b2821b532c0d98a550cfa05ec3fc87c70f8a1efc0598313020a53840868c63004e02fc0d08331065209ea059ca5529962aac33d867d0ce20c8c05985450ce20aa450a40b38646532c52a81b30f62594c555867b0cfa19c45168a25142628c451580b31729318e16992f318c6339ca3751978fae149c9cc8d8aa1cb104c90c4e9b831e065c04393789a07195421a83fe99cf074c13c4c0d820a30343e387c50cae090ca80807d0341318e16992f3064e318c0e8827e988f311c1608d02981f16543c84c0d9f0e09e254cc1ab1531302636e852d0af654c2488d431257e244420d92c2973b164ca564a9981261604a5741ed809a07b21bbc6652b4105ee3fc87c50f7e295433e817b013a026c0d7837706260414b2d810d2dde02fc2f9955f1d350dde0bd87f914aa0ddc1398a99232d0dde52a867d02f606bca6585df0cf61ee433c87f927ae300cb3c809b0ce22e74137955d06ee0c8c2a28a2886ef0c8c11096fb2dd20dda5cec1af232e09dcb79812f2a892a660d7809b02ae5bca0bdc17b020a532c0d990e482f705ec0d98a99182205ec0d98c0e82f71fe460494cb14aa1a94b11807700f219f4555867b08a21ee4338833f02f62e74191854598ce15142948c6c973b0aa43388323142b30346038529173905ee3d886712dca5b3c48a817b148e28545248a3d149a339cb63417b8646273c513834702f55b3eb728a292dc60c8c0bdc7d9145628945168a310e1605eaa65ca991822303e54c8a34981309ccb6791969807164ca654377980631dc6348c0518b231241bb8c6e98070aa46048c0f18060fac90c56fb8fb20dc451d8a25145a289cb7d8a32982331c41548c1099ff1f6467f4c4398862a4a1bbc3770f9a5bee38585730eb1))))) (q (q (q (ReplayFast.packedGroup 6 0x50b242bc857070529ae22887af2ae524d65359799126a320c8e6c5b50b661fac6ba84711501320e2da85b30b6e512c69e4a6b88a25e6449a85b70b6629ac1db8c8299c31f94ab94cd58fca5c92535c5b70b6606cc2ef93af0f5e1ec428d8197089a338453582c11a9124d6bcc85b3126a1fac6924c318ca63b8249ad7992f42114423d85b3275e34940c58c312f3e19f49d2844d08d616bcb9e83910b6616d449a8a810a1e0efc8e687c8986316dc2d98d0919aa297433e93a52c560aa451c8c30af3f16dc2d9846b14d53496bd1979f1a495e8e235846915195e862288189275e5e763f585b32f3a11a4bcfc47114b95e762d98d2508d62a32bcdc5b10b665e5abccc5b30b62326abcbc46b15155e460cb851caa4f06442b054f7888e11243dc94f6a9db15642ad87b92a4d356e09d94ec9317262c23589369a8716dc2da8d4294eb29d42388d5aa07740ec22347638ec61d9c301578f8c2213243ba953eaf03091445e575f950611c46bd54af808e0e7a6a1cd331a861b746a24eaf95121b745434e2b8f7e10fc28e48fba95e262a421c6651dcd194e44a86530d2e182423d88432ebe102c47d84151c563abc30f95eb10ee239c31f872b08325e0476a4eaf9d7a3bc41d0c4df007a0e82715c6091ec65e4478148fb90865d7c44a86531c56105447d8eaeaebf0f3c1e98efe9087225432988431c565d7c20a8eae9c5716d42d88ed51d9e0f4c39584c51c5614cabafc84308f623ec754c3cb2bb123ee329847b112a102c47d8f4d1e3a52846ff84cd2f0e225c47c925108323aa46e2816d2c87010cae648fb88f6225447d84d3098a52846fc48fb912a1cac32986970c12590c45888af11ca23ec31f85e70dc93abe7b18f4f07a6131475748438ca61a5cbcb83d308162254395860908f6105420c975f1d863b6c6d7854b2bd217fcbc79453116237a447288430c923864102979380824e52bafc6530832105434b979707a62254304847b2ebe372426f979307315d7e23d975eaf2f194c23d8ed5082a10647b197819b8a137c9a7577f87960e72bbdc4cf1db55d7e1f093baabe302ec01653d98fd2175a757cf631e9e590c715d75f2f0d34ee3958d3a9c4b380c2698f62901f133c26a8dfe8ca73dbc3298f7d1dce203c23d88950b6a16c439584cf0a6622b443795eb1e160f84aec46539dce203c23d88950b6a16c4a508e0b1ede1cac2698533115a21bc44b95eb2f0257c478543f58b6e16cc039865307e922d62db85b30b6a16c46b983b71a8d210e30484d3006a590c45688b5115e21bc41288fb2bd65db40e695f71d7a3a2c102820b2efd203e23d83cb07a6576476a447b912a5dec23d880f1f0a0f4c7b7480f8c2e210c71883cb29f6203c7aa84df082a3de2407c4c1082a5e1c7bc88a109da203c704803527b1210e1e983cb108653ec7a684df1c49210e30b8605007a1acc1e983cb0736130471497871c56228444b84ed104a23e44218dfe9c570f4c712c4151ec5210e01a88428a771fa4b91447b912a18142f7977b0c2e3abc23d97970d2e010c22886a51c4a14ec2d8841508163d8c78e807b24ca57a405085971e9a164c0b48d69099a37fa29dc2150a75389634b80430b6238a420a840b1c56387c03d92652bd202842cb8e250b2613146b457978c2e1814719869d042a3dbc29dc72b0a761924bcac8b111c914ee39585b50b6214eab21c5b50b62590a23dc61708f638cc20c8da088f7181423d9797007a5e52bcbcdd309825e5c44b97871b7e137c20a8dc8af2f13042da85b1115a590c6e257959ba61a5c1cd979387c236cc6e297918c3e57ac39585a790de169abc0c4c109be5e1c7ac4eaf9f0a3abc20c8dce9d5f5dec30b8e311f0a17bc44a9781027e10542058f791e4a57a40b4816d1eaa3824757877305995e06bbd80431f0a028403d840b1e495dee44a978d1dce10646d785ef08163b0caf48ecf00f65dec44b88f92f02186402080a088f716dc2d8869d27d2030423d578f8b6a16c439585330982134c2628de910ba3b3abc6cedb2f171054773545389c6514abc4c4e310b95e1e2d985b50d661272bc2cee107a63b52421c84310555e0e01b95ccaf0305a40b68de924a23a82bbdc6b30b6616d4bbd577f9cee4fcc720577d80f600b2bbdc49d2ecf131476a575d823a3a2a708c0790059225644a97671ee9225677688951c225d747ae8f752ef316d42d884c70a6a5dacbafc89711595d76bae85ef1f1a106420a840b1bb23e04af48f2caebb5d7c6ec8043293a137cbae5777abd614ecbbac8b110e95dce30b839caee301d403d93a4aedf1304a7d55eb8b6e16d4af5576d842e3a02bb5c5b30b6a032424f576981a600b2bb3c3d31f155d960c38516aec71c54a164895aec62254796576388163e3244ad75f112a3762bb0c4ed07c25c02bafc4191f19225603d889502d25d767c084151f1922567768047014111ee23d8895103d5d6e2a784bd09721c644b9539380924e4abacc7e928b55d5e3ed85ceaeab50442f694cea96b06b4a5a45058076014c28257538dd61bc4494575186f61c5c3e4562b810a58aaba4c05f2e915d3e0d985d8ae9b1c543a146bd80321af2012c01b004a028a9aad35504055d2e049809515595d2631783c4ae8f1c7428d5735872212aca425543865e550aacfc67f276a5cd41494855aa260b6a427c125109e) (ReplayFast.packedGroup 6 0x1e241dc843f07761f9c37e447b888e24d49d243bb8b6a16c46bd8d7f1ab21b1c33283ba887f006c1ca87890fd21bf21ddcee71ede3d649c584c71c150ee600d83950d8e1ebca16419daf22113200dc39508a229c46a8801b0d8e1b0c0ce83b914d614621dcc3950d8e16bc68c847a833b0e5400d86c71aa216bc228847b087e473200dc19d096611440ce93b9135e22d400d8d5114e216c42a591cd076e30c20cec4511aa222d41dd8a71077216bc2d8819d134a129c8e683b713150eee1c8838f071a40ea0cec92907765e7c3b1860307ee4e940ce8b8d0f9122d600d8d5114e20ee41ca85b30b6211446b084e10886473200dcd5114e216cc2d88451003623ec1db88b51a4526be1ca86132f0923ee22885b314e216c400d8d51077235841ca91cd0ca71394bc64443876e5c9200dcd5114e20ee41ca85b108a2006ca7694f707221b1c253850f076e0efc688844314ea4e92221c3950d0223ecbc2401b9aa229c41dc83950b5e16c400d8191033a110c220964914ea1edc2ae84a7134a350200dc3f71aa229c41ca85b108a2194c00d87b70f721b1422683b713160e3c1ca86030c2626ba00dc4511aa2194c1c78a7107720e542d785b11b36006c1db844d237e129c2ab89a513ae360a00dc5af072a35446cd84510ca60fdc1c7801b13ae180a00dc01b0bea0e74bc64d9b8d8e15740c781931c5659226a8ca710b6a16c46a84d838ec6180c1fb855e850f071c01a82869b0316442eb43b988a255cc1dc4891860e22426a9c6fd07292a2e09d8d5b09762a2a1dcc5b50b620ee46a8c45127725d7a6a1c5ad2b2d349609d8a8b8ed60cf2538c4512ae50ee622883b90312065c5388d25275e16cc2d88a8b1b0e350c2358d229a871c54a1c4d2594e20ee40cb84c1072a16cc2d884510e4a34946a18d23076e3544a8194389a8729c4bcd8d2587720624b294a718772062422893af077229c453a8d2508a22e34223854b0e2a06742d783952c92350a6a8c61307cd350e26083951a8217d437f4d41871e0e5422889d72f3d34a61ca8f63082e3b546e28613293d34965388451077229d45c691cc98635e8452f4b8d8f6e143c49a4a75833a065c2d784510f9229d41c683bf08820edc2d8898b09661d8a53ac51d0aaa111a538c3b9032e1efc222851a93af184cbc649bd93e211c45c649af8b5e5e2c6cd87c90aa23b6a47dc613073e006c30146538d0a0efc22643b9872a0ee447d87bf0ca61b1ca1646538f7e49842608cb3087e194c259892891f70ee4228844d076e16cc22893b91a4922d623493b91b09194e2d985b108a255cc4de447bac921b1c45a43b98772114422683b708f6194c1ca48b58d86066428c4653a74a11341db84c1073216bc6cd8ed50ca63b3c28785550f91194e2d78d9b2c9213042618edb0aa21f2438a86fe88f70e542d884510c261a847738ed51dc20f4c34b95731a510ee61ca85b108a219f423d83b90c2612cc2a5843f0bae5e5c1f38d291dce1a5c77043b9872a114423d86c70f7e498434086850772180a259c3950c2612b63298ee688f71efc8e68519087e29aa1dcc7bf0982114400d949d077253349d79691030e146c21f8ff2877319f43df85b12a3a23ea1cac39508a255cc22888b5072a0ee43d784ad08f61fac2db84b31a7222562388a66896716dc44a83950fd21f9423d87eb135e11c425949af9aa61b746a8465388163b0a259ca730dba29c2256c58f2a96061c2ec447b87720e5445a847b08a20ff461888e30732163c25384f687fb1ec43d79720877717e42fe83bf2f3d0ee61ca85b507720eec3f487eb1b0211c454343bb88a255cc1ca43b9872a22d423d88950b6e16d422883fd07721b741dd85d7275e16440c48d45095a4e921ddc89507720e542da87eb0fca0eea256cdf9132d0ee62288395116a16dc2da83b91a66163c2eb87eb1a8211c453443b987fa0e5445a847b08a212b42c78cd51cde175c70a85d92a521fac0c2818907ee495c22685b5096611ac2388d1d13660ee2259c5b515122a144eb86650b163df2256c39508a216d4ab987eb14e90ff63928395116a22542da84510f62175c2c8858f1a8619f453a83bb8e4a1b7475784711b050e5661883fd1bba22d423d85b50b6211441c597a70ca612cc1db83bb135e356425784ad072a00b449483f9016e4e92259c38b0b6a16c425989af1ab212bc256839509be24a4a7b844d07f257c2259c4b3094e2694bcf4653af4e0ff46ee8653112a11441e585b70b6a16c41f0955b1ed23c1c7aa9787113221c445783af104e14cc30d8e530e5e533c10f8e96af4f225423d86532f4e3da42698e08af4f1304bd24e258f62111a6fcc4c1293a011c4078e250a9637e426984cd1e9937e66ff84c51bf15e96023949caf4704d40164b99901e38924cbced5099e131476d854b1d9d0ff66ee88b50ca611ec77085b70b62265c4ca85b51a7e0f8401e949d094e2e64ab385170f6e1c740c7937b0c060ff42b04ddd88f63772bd0c4711a515e7e4948447089a0fdc0cb97470c055e5e76a83cd1d795deebbd8ed49bbb57646184a6b831e065c6ee8560926b06442208560916b16dc2d985b50b62114449a8a6b1ae6351c8e688b52e4b5e5c69151cd8a2e14540cb87bf089934662d985b10b6a35cc3df942c94d729ac641d1cd0b6616d46418a8108d63462535c93514d6)) (q (ReplayFast.packedGroup 6 0x5c9a164c7090a521ce2144c125069e0532113c5ef077507961608a2e83c7103c970418b86fa062c3da87c71ca2078c7538f6d044e0b24713860f0fe2370c1448e6704a607947b085db1ece5bd435182830d3223ac620857f0cdd07963f88dc303c63a9c0b681e48fe33db41648e271ca20de41be82071a56206c9cf8d1912ea399a164cf6d03c63a9c11e8e511c8e4e4c0ee826d1b860814733828300de20b44148bb71dfa106432983df1e69089e1bc837d0ca2193c733960d1e3507961bc81e31d4e0da43c78f731eda18341b282450ede394414482731cce389c3288207050623ac33786991ecd078e11e818b03260d0c0f181e5044e09ae0b995df02dd089e16483430f7a1ed43cb81e5068608f41bc837d2bbe370c7b6826b044e1fc413e8975ac1a104c78d47f1847a07942759456859307940f18dfd068608f41bc818b03261fc4aef82c88fe3078c6fe834306f2062c0c98f6102e6051cae241e583c637f41bc837b06fa3dcc3f88e27006a18444be8ecd1036208441288f11eda1dcc9288c6512ea315c60b8f4b2bba39f406386b5063e07924bec3430f7a1ed43c947f19ee60d0c3de87b50f2639441be87f11d623db474c8e668fe3078c6fe834306f2062c0c982c9ab8e370a0f1c23d03c6389c30b94a106f20deca9a8e7d05923dcc0f18e2706861ef43da818b03263d843ca877518ca31dc18f83471cce2b0c758817485934e2c11e41e3847a4e2c11e83430f7a1ed40c58f7303c63d2c27382c90bb63d843ca8775192615e465342c9847a078c7a584e701a63dcc308837906f654d473e86b506861ef43da837d2b923db43c98dc30ee631940198c191a5225d462b8c170592206c41281e583ca399a0f1cf7306f20deca9a8e7d068608f472881990f7a1ed43e1837d092214640f18f6109da3db43c9877304ce319463b8c9319322ed41a384930fe22b0c650960d2779078e30883430ac61dd4bc7879518ee315c60b890118ca078c412834503911fc67538e67063e071411e8e510f7a0de43da8f6d04fa183c32895df0f263dcc7b396f50d6a1dcc310897d0fe134a6739939f10364fc268cc28300dd333e2ff84bc997316f4a8c4c8589fa391427c4c8389d630c6309949c98331844b224b9380725da25c6c3e11cb52a66236958094eb1dac6ad813b29ad29c62378a9886ef1f3c1bb4a6b8bda17e438049d7817a5cf4b2f49af8e2e1d222a6c54d096d269691b906291f723ec800498b882e10547ff49358c16072247dd2ef08324b4245ac7bf0c520bfa206d22b081a48a23ddd4fb293a0f842f88cb28f534c9c206930c8f4717b41e347638382579239dc269080d1bb61be87eb0cfe1f2218ac7e7062a1d22361c71705f919de560816e86df51bc35142519f8a46c489782511ffd08f611e836f1dca1f1c3da837d1dbe1a8c34c8c12847b3b941bc837d2c1a3b04361823d04de0224772807106fa0de4b068ec1081e3b640b486b8847b3b941bc8677287e08f476086c3882636b233bcee51cba0dbc126837d172517ee3108642890b00e471f815527a5101e9709097098e4b62150c6772d8d067e3768ee30bf611442428e2d0f8a067c3d985b90b7e1aa434e8407043a0a5c15093b71439101e3618f7f0bf61bb42428e2d015217bc203840b1e451bb62fd8ee30d3a1f143d984510d5212147168c190f7606340ca86c304de09cc756833f02e656e2361cf7f0bf610646e5465380925dca2fdcf3d1dba121471685c58c2e5a72242cee30c16171424283cb0ca617ec34e8f3c8bf70f9476e4485acfe17ecb508f230b7216fc7bf840b090a3cf2329cedd0d86126c32188e111d221bc41281cb000200d4702969f2d363c147a883b30a023d922fdc5c50bf6182c77145fb9b960eac2fd86532b7d1b0e12e8f7e8ca703240638e7f2d063d42311d02b220243e42d7c0c9099a161e35984a2826b04d406f41eb83d608a2259d5d7039512b668780bd2e9111ee38a8514872b1bd43768602833b0df434387c88037006c1ca861308f613acad7401b8966006c25693e7033911ee228974f08f512ce2c385ef003612cc9eb819c8b0f114423d8623072a161c36286c70ca6163c2d74653ab1e1bf22c3c45108f6161c1ca46238fca36022c3c1b3275e1764aa987890b1e1be2254c03901f911ee2d885b7003632120cec19d1dcd110e09c97a2887f00dcbbe43bb8bfe1c021dcc07f0805067620c8dae82fb04c40d78170803705f41ca861300361ebc1dd819d07725e342a5942c877312cc0bec01b077611441fe83b90b6205f46fb8c3082fb006c3d783bb033a05f41ca94f50fce1f8c37c43bb887e0ee60ce801b0f5a0e5422883b90b1e17640c286530ab90ee600d87e50fd2354a0ced7991906114400d83fd2f3905f600d819d0fca1fa41dd83950d921ebc36b87a90b6605f43d185b508a20ee46bc8cf11aee5d3c2b1847b08860c0c18394e1197111ee2d985b506860d541a48af926be333a221c77b0c465b5a0cec5b1077616cc228801b0f5e1ec41ca86c70b6a35cc221819c87770e54363801b0f621eb43d785b50b62114423d83bb0aba38740c2818f09521b0c28c8d291ab22bec2c38f4f098e380c9c58eda8d87006c22887ad072a1b1c1dd85af8aba06142ec44a988a217642da85b1095232521ddc3bb0b1e1cec21fc5b50b6232521ddc01b072a) (q (ReplayFast.packedGroup 6 0x1fc604691d90d32181c34783cb0832475420d91db0826474c10786210c8623849cf886f1a32464404295ed0fe24742416d1d90baa061c11e805307c64744245882d0a96475c28b8501150a2e2415d8cf4905b06240c3962b052a28e4414c1ff0c5a23223f8c827291614042128e6b23ad1d6668391ca8d1f023420991d3083247543478759003e20a48ec80852322005c303811f00d6472c3f881e922a91ce627087389053104c04691d30eb2020c03f823d1cf206848ec8085003e1a3c303841923aa041441491550fe20a52414c68f011a104c8e98759010601fc11e8e790342045c8e5808503d246423f8c2050fe21c9c10f821d23a2472c87883d10e62543c9f447f18c42187c8aa872723a11d66046883f22aa104c8e9841b23b61d64347841923aa1fc49f490f112ea08848e581e9232219743558db9086e25f20f4c20f0d32098c31086071a320a0c4168829272e20dc0f48641060e58ca3f8c68f041e1a643108607083202348ea841323a6206c40e939f272e346432191912bda1fc48e849758d1e20fc01d806b011a455420991d30836476c3ac804b009e25d48c8865d0d5636e44bed3a92c1a08fc136833c92eb083c68c8283105a20a46f7483f8d1e181c209808d23a610648ea8699107e1414878483fa7d2085441f48d98342232608f82fc90bb101434a9634907f1c9c8e8861f103a4e5c32187f187a247623acc6590aa21012393c4332e911a56b158a3908011a3e04691dc8cc301fc21b84008b0f1544b7f408d88360234330858729f6417c27692108b0f19842c3808d083653ec34a868f09da0f4490646958c0e417427584df20c2416c82c83d100211a3e303938b2e0213b42739213241a004490346618b0e023420c841308360f2c1f291ff20ae47bca5084ed271618142f89203240221748fd91fd0023140430f83850e5613143598759002200341d9887510de21c447888e111b219843704587811a1064209841b0d1e0f9420c841b082602342c3868f8d1e1a5409a91ff072e415a34ad053072e47a2347d1f520aa0e5e2769700826b20fc219839d002a005cb0083c4811b10642098135002e02341cb868f073a47ac900883f23ed1a3e90083df23d50e5e1cb83e5072e1064046858787c2478a1cbc41b082610643f88135002e02342c384c100620224329839d0c261a540428397107e480c8fe90f71f8e1a3a1cbc4c1072e479c6a090f28d2b00c48f98d5121e91a3e39586b32b6d161e2c3839d0d1e137c8f291fb107e47c2347cd2923fd161e2c384df183247fa2c3d1e507be47ea046c7f1098210642c384df0d1e023439386530d2a23241f291fa91930f2c064875907ca47f23acc6b30c3e1834280872b0942226444b939717fd1a561f29200811b1a3c3f8858709be13040da82691cf6023440d882111e21a5448192088d2b0e1430f83d10d2a4812393c68f0c1a1fc42c384df070a04d4260841321f243ec87a80c90d66140404284a121c64e6c0dc86510bd6187c87f408d8d1e1fc42c384df070a13040da8e7b1036208440e889711e24e5c393920901921acc0468695075a1282393c60d070a187c34a88c924091a5630686b32c2e54fa347c7f10b0e137c275813509821064209841b240647e4741920f241602140648501232a5a7490a86050c2e187c1e8910111d6085469595a90c8a206c34a868f0e4e4e7c43788971da60ebc3ac849e91d75abc47445878832106c47592130c26161a475c41b0fe2130420c860d0b0e185c87e92111cf6187c410881d11e24e5c90683d111931cac4754397a3d213ac8f64135826a17bc32587f109821064209841b0b0e13ac26f88c923de47f48fd92032bb20f8432e838901921834359920123c6464c1cb48c9826a188e2f7969c872f140430f8cbc826b1064209841b026a0e5cb4e8974872f04d420c841b072e161eb4e91fe872f032409a87f10982106420984eb072e5a741e591ef23fa480c1f08405080648048f1853d084a187c280897d0b0d0e5eaec81358fe213041c584190826106c2fa8613072e0e4c09a802d0096188c8fc9203242a32642028403107e482c29e842523da483c06483d10a023a72311c38b0fe20e5c2fa8135005a012c1c986170832104c20d862312ea310473d881b10de232426f91f524224834694840307a25842464c39323e24824201883f084a479490283d1119134a68fa883f23d1310662090f88c470e2c3f883970bea04d4016804b0726184c30b84c101c210642098491011a43d487b8405080620fc29e84250c4502360648389006206d473d8eb9011a206a09ac7f10726184c30b86050bda13040188413083634a409a91f323e243d48fb8d51a3f2350635982690e5656da09ac021018a038420284030a7a04d4212810b078e188c6a0920b241e48548f683d10c3e140473a4623a1fe43ec87990f90c460f4430f850112fb25f444c4d419cf6206c410881d112e23c49cb8587241248148f2872b07a2187c4754d2989be12bc20291f4993347e47229212988343f472290f498330f7c8f44975a3fe47bc72291fa8fe3106420d94fb0fe225d24bec871075d25d61e594570832106cab2803d07c247fc87b920123fa478c641860f0c3e480c9f8872b10422074478939711d758dc37447f1aaca00f48ff91fd1906134c90147398d8e152c25e43bb8e2e) (ReplayFast.packedGroup 6 0x2f240d58f6684834dd47828ed9066e196c1204f57906e340482a905900aa1a9403585050e4e00f446ccf57225d090676c833720760df460e8240866f507c25693a6848312b49ba811120560904199833711b1416601b94969f8b0d54ae24ceb99d60aec53c4f7f9efe20dc7a89055095a340476c902b29b25d2402a806b0a0a00dc01c803d04fe244442e843302fa327c1b443db835a0f6a7bfcf511a0220dc82a84ad26ea3c14ba48ed929b240ec1be805500d6141401b827f1f8a1a9c9d28c9f0fd6416438185531efd416608881af14293f16282805500d600dc13f84ad20764dd40888f051db25364ba4837d183a1204a4987e31f8a056c50a50578692302282acd01106e3d44a959053a9261facb5c50518a6214ac6774cfdadb633f281dd4c72a562bda815c017292d3f1e3af971b09793f1608888d9282a14627bfc019002e056c09e4f7396720d245a64f6d8076525a700d52b1c020a5a7b4c3492969285650a85ac9ecf11d41ed4f65880a24427b0d11d041e43327a8c8371a1e01540358b271e9f00ec01e8a509e975cf425e4b2b96b60aa45954b31966227c279ec5ed0bf20dba79ac7eb29592cc659882a916c13c8e9d18f189e370d74a474f0785fe3c1631587212bcd3bf68a7820723193b969e981709dbf04dcb6f43db8a6218f41ed4edd8fd21d2267ac62b0e2a579a65eccbd2bc233d276cc67d233d3b3615a8b609d833ebcb694b279676278c1548b269d7311c422b89ea994b54ac68d962707920a5c3158ca49d632ea44fd82bb16253a9e5a08a2f057631aa680cea71a013abe36387009a0331cc6808a369d5b2d0415f8a2e9d4f1fc415e82c113c53a7615882b516c93a6652989f5055e283a74bc2f32cf92f2e3f0874894db11b4238845714d928365e58a0c9cd754ac9fa8e6a906f01a441b4e958bde587273fc22f04f120de1f183e11cf220dc73ec2bf057a28a241bc3e107c639e435288369cf31a947394e7581ba4f2a739cd83169139ae35582929ccf1fa4a664e5d8e921f843804e5b8d8e12f2729d671225e181c8964e478dd61bc43014e45994611bc51b4d839b061a74ae54e2da2861cb48a34e2ba8d64cf2680c2bb16912e466808b909c4f06bcb8581209a03340415f82bd14a5340654b82bb1a0133b60c4812097fb5c145fe963d289d20de41b82bb146d2dfe53d8ced16fd385693d907709a64a02708d52b0d5533b615d8cec9c0b4d6cb124b8b8a5a147c5c54e039ef654ca6fed099099e424a6fcc26d03bd37763c781b69b9709b4a07400b849a002a475c8eb0a81370e0ef87469b5b070402a838d006e3842005c2830ca237bc00582289b370884ad64d83a59a1a6c9754d8182da4ec26bbcd77041e085486f4d77a29a081c8c54d5b88164b026a9d09509a64bb26a8c72b22f1286650c82a50546292a50ccc23057628626a0c5ad0b5234a62a584f89a3355ac2d64ce38cf616a2528ca51219e083c8964a51842a081c8ba4a4d88b2338a046c5ff0119287e527852714990a9e1538a51143d30ae4c082bf125d294615282a314a1287e50f82bb1855341e71d80a296ef11645bb4cf5997a432c1079110997b08548b14c99a2221cac88a4c418cfe02ca4f2c9e7060e27925a8cb61060e2d4260cc27f00f209da5ffc26f183d25f63d79646901b131c4064975863e56cc11548c98432084c8a147f18fe22cea44fc7e9107f1c543a448378d4a1fc4639482d8e2a1462414c30918911fc615f8a288eb30414b1c47398686096477d46ad85d21a8a347c7212d650a561f2806a811b08c48ce406f80de081434783cb083202348ea83e323a2477430f829511d2209469590f1043a20a214ac607040a4faa037c2950d1e0f2c20c808d23aa08f473c841b23b6104c8e991dd07c647648e8861f0d5a475c280806f0fe201fc3ac83b3075e003421283ff0a7a1ce4450849f0982131c24290508e731a3c1e5808d083247541f191d123ba476435691d70e724554303801123c220949f48aed21e11d6604687390eb245523f8c08d105a1a3c1e5808d083247541f191d123ba187c8ec86ad23ae140420991d300de100c21283af0eb321bc4708879104a023434783cb083247548ec91dd0c0e0f8c8e886ad23ae00448f0869927d256a4878821900761d62037c08d0d1e0f2c20c91d523b2477430383e323a21ab48eb801123c2140430f841323a617dc32e91910fe214f439c9155299e0a040378833273e21dc44f881b0766003424f84c720a2526c9f490f08fe3104c04691d30cba19542fb841923aa19843f8882d8e7245523f8d3a7299d1ce604687f123b91ab604691dd0d1e10648ea83e323a2187c8ec8295079608f473c841b23b6104c8e9854b0cc255b439c91e10e561ab40418db9080217fc21284bd097e130427f83af10ea22c429c46ad811a104c8e9841b23b639e411e8295083247542a586612ada1ce48f0962b2322477434783e323a2187c1c281a1020e045c25f84b923961ab426087fd11f23a52414c7f122a90a56046841923aa0624347823d0826474c8ee86070d321fc48aa882d08fe1aaca538295106e521caf9883f27bd0a5635580530312061c4148294907f529c18995f2905b02348ee87f122aa1a64303841b23b610648ea85d50d1e104c8e9882d106e10cc2454837840a47741e591d12b52087447496af21e1)))) (q (q (ReplayFast.packedGroup 6 0x16844b088030ac601a40448451125a253c0d487392d6d200e3ef87d313951ffe4b08b1912c210b439b89690a3e24e2216c80315562d5440189f70e6e25a4013801d014204fc41b8945085a26444c1442d8e6e25a429088030fd627dc5aa8089004e0074050813f0b3a20dca668945128624cc228896107d602bc1d281a90ffe10b2401c02716aa0074050894d12821cdc4b48b550c0217cc1c5839102d216745d986f91006248c4c2494d929a250439b896916aa18042f98027071600741c6838f0722028409f81690b3a2ecc37c8923135226b43328bc907d6306c4a1494d92821cdc4b48b55004e0074050859d106e270c29189a0900714a4401494196aa009c00e89410b3a02824a0cb55004e0074050873712d2253409f8837128a266c29089911281266e4d48b171265253639b896916aa009c00e80a102d220dc5d98e6708fa266c4d4806912c20af44a6499b87160e44203899b1322271433289c093230fac4c8482f8d7e20ba6d1c1af02de32960c7812092c7258c2928968983b147c29389aa979b267c29689b696ab263c5aa4bc787a64ad24cec35512c1263e1c5838d0722263c4c884131fee14047f8499b933a19944cd499187160e341c78391178d263e1c5838d07224b6428092b69287264c2ce8942928330744a08983176627dc4c78990928b25142ce8bcc983b26142ce89409837512c23e8e24936b1f7c4b049a7936a19949cc498d9396147c4d64727934e1c9c28f898d12c224e60348939129f0aec4a749a7934e14944c28961163301a449982bb1299263e1c583910a422c644c74bcd934214844c44b198cca2c649cc4bc9871a0e3c1c893070a024bda5e3d2bb0a024ab25b3c8f9000a306a5aac73712d12d460ca87c896471d1c191482f81960b3e18f82cf105e509a590c12f06712c5e1608960894b16d42d984a486eb0dd41b8830c92d706d4307864f2b0a073a0f1c1e325792596591896512d52a6e07b84f492d7116c4b58a9b0ae6159c4bb8bb312d92a6e1c592dc92cb2c840448b230ac605a4496873912ba25b45d9859d1536259a4aec46f03564df239cc0af162e259439c895c953718042f984c10e022a6a592c0691a012c8e013801d01422c861c5838f16352c767e295d096374b8495e84131ff12c6630085f30df6564c3804b17815a24b258ac4f90f1e13d218ac717062907b631281ec95370e2c1c8947b25c5282e3db8792940306acb5b49f7871a0e3c33e8481088d27ae1c783912c7d279e049838b0b023fea43ec0892d6d214604996b6906f164c22d47a18de639ba39cc6890e711d2e1d294e70a4a1e8239cc38d071e02f42274737871a0e446eb4727872214ac297852113925d8c4d844ad8cfa111a22dc1312a590f6e1c5838f12210f660d683491d1d0dae05e9352866f1b3c25b42cb862e52ca120cf511a025cb416588371ea2116c1ed8d011db20cdc7bf903b06fa307402a806b006e00ec1ec8189023e06cc0d793b526ea09049ef87c90fc612b4393836b1df51c9e1938efa895b089458d8b2313be2c645908a9b164a14c423a8355172a44641938b1688b718ac7828f1926ea54aa1ecc055106e01ac00b83db1ea2340476c83371efe0df460e845b07b21d2cb9d43d993be307476c805500d600e401b903b164a0f64a6e8b2087b32c645918b1b066e14c4ac48727032212b405e8b1d07b20c0c6528b148e4f235c43588cb10a2041c1be93b50e064dd43938b171d2e557c17e8a9b060659a2393c34913d5116e41b8c1d1ea20df46808ed91efe0154035803b006e0b2c1ed903b0e4e116ca9580bd04824e8c38187c90f961f8c39b8b5b16c2279c5b385312b0e232c428887d16aa1ce44f5c7551b4521f61be903b0e060154035803b020e3b6419b8c1d2abe0cb477b91188e6f0f6c15a89e288b70f6c41b8c1d1ea2340476c8f7f00aa1c9c1e297490bee3804acf80ab0e96537439b887d056a27ac4f489f113ee116cb68487d96b62d844f3809527391cde02a883700d600e47a8903b0ddb041c181812085970f6c41b8f511a023b647bf8c1d00aa0b2ca958e01078a02ac0c8818900d617dc31580370072567c3a594dd0dda0c0c6528b4f162a096c3938b51273a2792376c6ed16322c6c5928b23163a0f6459046ed84b2096c39386ed1d9a27c2393ce9d13e91bb637682b5273a2d6a376c9eb13d25a3c4f343d98a625a3c749834302de2a6a165c8370e4e0f64165802f292d0f663938837183a34049ba8f051ea23dfc12086ed20b207141ed83a30c1618447468b1b16422c8c298873710fa0f62393cf7f07b61c9c5894321919621441904727906e3d4481d93750606340476c837d183a3c147bf82410f921f8c19b95a50222416402a838d04b2096c12e87271fda389c1b5472786064f7c1938fec8597340441b8ed91ea20df460e93751e0a3dfc12087c90fc61bb481d84ad02220b8c82c83db0d1a0a04393811d27e6280412e825b038a1ce45e38fed1fa2031c0e6881b10760b2c18e836694032c6c5908b19164a2c8c0e58531103e3a4c41c8a9b058a11d4a8b89ff1ee51c9e680883720b21a9439394a326c90f6e41b8f511a023b647bf837d183a0e8c82a937520b23c1412087c90dda1f2c3f38f57038a08541ed49ff835e557a1edcbc90d4a3a3474c8451140227fc1ed8a0a97930ac415d8bbf179a) (ReplayFast.packedGroup 6 0x18343b986510dce23e49cf883b12e92c5e05b80bb1321257e2bf8573193524ae012892b0552257a560c1af297e03dc6524a9b880a113a4e4c577139127de253851693df01746fd40918aee02424f5c98d02e1167e4d48170847f021432e823e8a932d7c2a48b89058227ba2a4c9ef16be152415a8b1e8a93158c5af859f170e1f7c0d6846f0b9e232c45b888b0b322e144f58b750a92398c5ac8b4b165d27ae5af89eb08fe327c4fb49eb96be27ac4fbc2a9165d27ae33e952b147202f4a638de1089d279e05d802c93c306ac60449cd860e5b5a4e5c34103420a2ca4c41838b2e060a4e4c12729125994b3443af8c3e0f4c31f88e111ce21bc45983af08aa14ca4e3c07b138b010c05149c38192128a150cc0518ce31a462482a118d927063e786652a7926fe3a9856911b6232c28549b98f7e1ec43a149b78b1e176c0c3954a8c930d8c0bb46478d8e1394a2245e18c92178432346278c4e5c3a258c4b10d92037a00ec01d1c4d26d600e8e469367007479e49b1803a54ba046c01d011926b600e8b92872b00741ca443f803a10fa1b7c01d06dd110e00e84428cef007433b49ab803a5c22079c01d01e526a600e8ac0877b00741de49a7803a5cba4d0c01d2e15267e00e94ee933b0074ba9499b803a4d424ccc01d1d3524a600e8928932b00747594993803a53f24c8c01d2a99263e00e9436931b0074a834989803a5172492c01d1249261e00e946e930b00748ce4983803a3b124c0c01d281525fe00e93dc82f300740bc41db803a076a084c01d021125ee00e937892f300749bd402d803a00b2301c01d0c050ff623e83fd28951a5635586952dfa5ce24bbc0352bc525b63dc86a892d3064c5a8496786be534a14ac03d05290b263ea82c88d9f1d7c607454d8d9e15324b2c60b2ed9258e10e975492c31c44b88413587be04d24adc0491651006e00d8df492af006c764495380363cfa4a8c01b1e75253e00d8e64929b006c7114945803636ea4a1c01b1e85250600d8f12927f006c798493d80363d1a49dc01b1de924de00d8f36925f007414080252909043608693cc906315fc71a424f849e20c2486c4d32dd11eee012890d0f75249e2c8945a921b0a7414f892e8f771eec48680250552249a499c7eb2ae524c63f588ec921b1eec4a9476380363a92218c1310b2e52fa0c1c131035e550207fc107166500964ad802501fe24c43b18463127e24ea07fc92b12be009449e895b126e0b0418e81bd03821d8c49f895101fe0d0c13b893281ff02bc0d581bf0382569414887bf0ce21ee40c88197121a25e407f83032cb503fe3ef837110da52d44348563112610c421783a307d2146c2af89b3137e1c3c07f8182926f256c16081c3037e0704ad2941f05221ee46ca897a8ec71d8c0df81c1283e2662012c02512b624fc4e38937058225fa49fc1bf0382507a49ec95b037e0704a0f893d12760aec4c0493d857a30aa49cc12514e124c6012895b0ec624e44988936927300944ad876308f211944ca493188c224c2499c95713020d144bd492d8eaa15cc1f594d08ec702f4344876292330f8c28d402592b60704ad280252d2206f448c40258f6252b40de81c1004a246612592f305d100960de81c12bea009248acb97223d1eee0de81c104ed1e7691684c720c51e0601e87ba8eff1e043ce877e90fb1a249fa485193ea27bc29389f0906f00743f3947c885751c42154815a98e200e782934a8fff1884305820b0c891e861058e548b1322f401a80e28ae315c42c4857d1b111e561a78c768ef33f94948814520f91d360d381a50346293a39bc1a70b0211bc4284727854e2782300cc9306aa2ae22f9cead16fd17363f3874086430d2419045598f721e52285c7d10b9905fe285817f291113ee3b0835f28c913ce38583070e6910b63f1876106c21e4a1edd2ef258a104c80043918eaa06b482b438f8cfa1a8a1c6c7e512290e2e3f1814f98821a8a091c5a109f500ae44b88f92a7d007600e8964804f1de4466401d8e6e10b4013801d2eb225b200ec02712d20074291896d0e4e259a00ec02712d20f6c015801d13921c9c4d580fd1259009e4b4852706460f6c49f89690a3e009c4ce8977029e259a013c123085a0e441c5838d09e61b5c27a80e10ab20e3c1ed8027003a24f405089e68ab315ac0d387d110290e36091838f034e25a4292851f0b8226144c6838d153226a21c7c14f12d2147c4b3414f885a1e82091c14f136a048a0a7c9690a3e10b41c5839109e6259a091c9690a3e10b409189eb0de62682091c42d0c0217cc1c583910e0213d4070814f0246160c4bb414f834e25a42928989138a1ffc0a78089131d048e07086d7071e0e44a96855902461d346cf881312321dec4bb47ff88a21ffa393c391085a0e2c27986010be606ccb868e4f0df5116e84984c725a90f6e22d8969085a564441b8726871b1f442b4842d07160e341f3893308a211fc0d58993015e21f41ed445b906e116c401492d983a10b430085f307160e4429189231392517c37c445b906e3074216845b0c0217cc1c886ff12ce148c4e489c328be2734ba18df2906f10b41c583911535200e4db842d0c0217cc1c58391179a267ca6589b1130e517c55589b90df2269a39cc4c3211d10b6216896d0e6e1ce44b147ff87160e341f3473987160e341f3842d004e2d5400e80a10ffe)) (q (ReplayFast.packedGroup 6 0x6744da4ba78cb216ea14dc73d0e7e16ea130c89d1bad097e0d78d8e84b30a04012828b046e3caa126c46d146902a65ff85ef015109261248259048a50a2124c24d04923782126c25f04c20924122825927263ffa124c259048a5064b4285ef0536341c60f8f31174e38941248f1314421cb4955824d234d092612482611f06471a712d5a31741341e122825928320a6c0208d0680bb01747124de184b2378479f4f4380fa02fa79fcfe304c649fa79bcf371e7e4aa4397929e9e7f1cb439892a09e7b1ed43e386a29e7749f41e892729e735664ad14f37a44a4884395921c9e63088412c4f13a34609349534efb8d563fca74cc9b92b452d863f186a305361fe44c386eb13712d7e4bd81a084b708044d481090341096612d8dd504b1287e01089aa90a30644158c18902e50abe15782b505622d845b2852716bd0abe1228e9910a20abc50f491582c605640d0425984b23c4c48a425d872a527212dcefb04b3096412e8247234a096c6ea8fec9e5f0b5c3014f2b92f627fa78fc44f09153c5663d86029e27092413090ee9e23087ca674f0d823e045c6ae4b29823e045c0d04a1780d227e2501c07d16510a7650182b5053a285a18ac7e7285e0c543e282029def35740514ef593520682777c0d100593ba602796a89dcb184c2728eae9dc73b8c7df86071f793b8e305860f20453b5e0ed87909da325ec9d54a3f947e298c1838a469d9b26a40b94ba5974a2ea4764c307064506ee0dd81c69d8b110c2ae4ec1828e1ddc5614ebf8202037a0f6c2e303d930ce6228a1b0a5230ca759c2a505763012740c279065a09fa308c6111d013ab64bc85169d4b5dd4299419b83360c8a74ec08300fe2e0274dca17148e0a8c4f44c9596fe0b720cdc19b0a6214a464a4e97893613da5f5cfad221e05148164bd397d62f645e9852717a93a4e09b8133005939be3a2871105b939962928c6c8db3179c36c86409c4b144ca71403f807e044c08c8d5d1c4a02840a889589cc75bcc9644e5986f604140d04e55862e1c5c5e54e47816e12324d7c7e9135d38fe1be81af0e0601944d44e3587ee1d9ca93844e911308dc09b8889274d389e19394149c4b24ac6ae803f13260282711c58f2a961ebc2ed4e1b8fca53ca706c5bb13de457a6fdc1b31beb041c0904df380b6015c0d04deb83224f849b386810899378e30493809bc309149c94ddb8c2e0124bbf4dd5806e09147a04dc78c262d8a6e0c151034136f627795c89b77424c84784c9213136d605e8e589b6302040d04d9f8806100432c855c9b330a34aa24d958c1e07224e5cb3706460c1c59d40998132272a4f7c09913dd189e04c86269653026459449eb813227aa42ac09910a9364604c8ec09b1f02647724d7181323d2a4ffc09913fd007604c801c833b02640ce448581321212631c09918c5359604c8de2934302644d04d5d81323eba6a7c0992e7931ee04c9648989f02649aa4b8f813252aa5c5c0992ea12e1604c8e3e970302649e94b7f8132544a4c6c0992abd260e04c956c930302644c649598132510a487c09928091f2604c890e8f8b0264a2647c18132260a3d9c099130116fe04c93d48237026408d45bd81324eb22ddc0990f91068604c81a08b732e2c5c045a5835e3534090449b81325cf49f643ab806600c481642e58bf21b2c18096dd299d067e3988322832b0d54a5a4099832a1ecc04c87c10e823b8c0cf8d9905ca570c7a442e5833e06543d980990f821d043e28d990d423b8c2dc85bf05ca1a5c7c7872b2aae353a172c19f032a1ecc04c87c10e821f146cc86a11dc65a7c2dc85bf1b1e1cac7888f8f08163cbcb4c96730a023d7a0cfc1951b323dc479c840b1e3e5a8420c8dc6832b065476b419b98fa149c63d419581321ecc3e0874101323bbcae18ee2831b14946ae4099832a067c0cd85b9031a16ec5c782e51b62026409084ef0b4902660ca819f12b22e3c7688d9b023a386c76b8deb0192313c01a8d8d27820262172c195033e25645c78ed105ca13bc6f580c9006213040cd818d024203a46cd93c11c3602664108ee30132082c41542e5875603845c78ed7033616e42de818d1dc60264172849b16d604840348d9b170a082c70d449b971e3b8c172849b01321ecc3e087250e922dfc6cd8e1a9a1f20749cb95a8989314b42918c949857323c2938c8a983b09bca0d4c1b8d661ff2607c5f90dfd0b961e582e4981313acae04bcd87a22f225c7c1951aca067a5c2c5b90b7a2e142158b8b97162e3a5e4c501172e57f4add42e585ca16f42df8af71d7d2e5e2808826972700ccadb4b898c2256825c3c5310a4e348258fcb1f1a6d2e162dc85bd08562e025bfc0352c452dd62948d58951f149c6b84a7794ee15ec5474b59806e584c03546a987ca1aa2204c01f00d5065620485bb0b7e06541ff4409acfe580c2044b55802a584a204c409082a103c78a44099e5610247a241958bde17dc2dd85bf2d324f9c2008b55002e007c1ce968728120f2c0ca8b59083636d46ed8dc10c1a3b8c0088dc696b3158c6ea83ab01c213da0cacb550ac606340ca84f102e22d647b88e0d1eb637547868501028a36425acc41508365a746de4b559dd2106c6d849d78d1216fc1be89d68d4f261c3534b51931e26c2597c70f2d612ca6040811f1f552c7e23184651ad12c662bf94b492eb343c71e483b8d6a) (q (ReplayFast.packedGroup 6 0x32e21abc22d06d10d461ab835118ed43ae37887b2a1c73fdc16f465b8cb6195c14d50dfa45e48cc1e8922695c316045704f619ec20854103916aa19f10ccb008f188e831fa43a0508fa52240340a190a6a0b339ac82c4767a7ea100c20087670535405e80b81432169417ea2289229d770cc475d82e0a0bb021413d48c9857e232282dc033006a3e6282cd62b1a4a5832464c2bd149d151e4648546960f2bac4ed8463160d415e494844ca0ab263c14b50538f6e1ee4318500383f2265217dcc1f05f52f1e2608bc69f773e840188fba9e4745cc10792de830f061c0b746d98c121b6274dc10520052ace5558f228eb71d6c74d401187a2004233bc7bb0ced26860d789a0942319a45084a079566281a4e0c2711b010b9636982e48fb315cc4e044f38fb213ca4d8d5a513611ab612486ac811b17bc046484f8b16213a4c2c92b13090b1612482c485870924161502d808a40b25e0c26f17813c4e1378f12815309bc0544e358d0238d2444c0b511113f1e1f094a29ee71194a584f2f8a96137c2f78405004617c425e47c583c21f1274dc7b71f8d00463048010848f091cb7040db81b65d6a427c34f109d0ba612482e89bfb04cc7974d8f9d36363c6fe4f09835e519c7684e9ba5ba4b8c26a90909a0b49ec8d692e325c220ec8ec47f992561fe250cc07d01022e024f6ca1913d92cb627c84fd0b2e12fa4f6cb5d13da0aa45964c219d360a9415d8c208813005c2044c2d8d923dca612cc251e1230b267fccff0fa23412828d117042a4a4a816d6ab0be24e52815c4cb25b540761ff84010bee007c0ff4ff784f20c9c13f4fe38b5a16a42a784f8933f1f5c68242fb85f6267a58ac35f282a2c527e8c26d2d293f16309969c9f5f0d7c1214f2f8f763cbc19f4d6b81b206825bacb751ad52fb6011813717d91d0e3f38742958b2b4c1848ac49563162c57d48578fa6215a553cab105462a9a7d5d05119b614b46684f2f846a3cbc19e47958f2a316256ccad90a4e2b7a5b0c9790a311fe64c387f893671f8c4d986a30cf22d827c7c081048535c697494771b752f6627a898308510636295853103192ade55b8c6706aa32025dfc9831ae12ee65ec8bbf060e2ee23e4d65b0fc63cf445489b31d321f244da4a4b949616ea7c1c7e713653d6e5da8f5b17513dfe4d3971a8f2f1f8c3cb4f738d8e037a7b8ce3d06353d9e041840097f325f4b2a4bbb869e2eea5e8cbd11ece2f542978bf89ecf14ac2968bd89ebf0c2c1914bbd868e2ef27adc35515593d5e3b094649e8b1ee43cb4e979cb257e4a364be59fc2106c93547c59ca21f125e8cbd117ca14c45f048918c4e2242347c37b0d1e3a5a4b5c38712d525d69f08f448d1f25d43474e638886156a724c18f010e042264acab506a62b0a1a5c34b15692f1e25d892295670d141a88ab286770cfc0998c9506752c1616e8e48879f398c58292b1079e4b7a582c3cd178d1d9608587648c5319fc3144aa986f20682550c7bb136a1e4a350c7e30d421ee4b674a9f95522a7c1838aa08acb15945824f4b8b7a260c27c4f318816401a73ac25304d23f22701d1bd04a644ea6e1c5ed0bf21be2676c97b005a16f409049cb93963f8a666c6130739095e7de825721d9272e209927483b307640eb85ef002e100a414c9cb06460c2c4144c2fab8a0d441ab834b19992d864da93ce94ef065c6764a21806e01aa4d2c0812aa91fe632f86028ecb12ac28b429f86821d94798429d80f6113a131c327113a367c32f42599cea4f7a125c7b7185d0926124824b048a27e2124c24b048a45ec12c803704923d04875826305390926125917b048a092453b82591e7a00dc0ef82211d321fe435187eb1e9608743d7934b0f5a288414e892b16c21a94030845127ee02949fe86bd014600fc32981611c0610fc03a87030abe318c14f89a49623269c3a04259a2f6096414e83159622568a14ed17b14ee092c12287f90d461fac14e8a210a623d2a131c3190446014c18a42598496091480d82210076077c6e1825904c6288218ac2232caa1f0c18a4dc38442370a131ce2b04c63892617c65f183d1dae3b59620984f18543a34a778496091450b4a418e26080a15ac6310c050a7e1248343056a0a7c0d58c2f2c62309a4d2ca4114ee26927a8cd4f28893d2eb5f82b52d7925b63d6896c9c4b4064396901c912327bc1e345b998f61bfc2f68722885710ac2dc470bac2a0b72159c70b11210abe3c38e2484b33f6c131926284970abc15994a7016a09641228c752852092a7a4c0570401287e00f8a1e9bab23b424542af85663754a4987eb0fce1ebc12c8245285209044b982af20353d1e5ad94b916d90ace12c82b29e8b056c4884f3f815e1cda65cc7c5040109668bd948d22f60964a0f81ef03e6529c02b819705020094124824518a200741b64259a2f6523412c4a1f802a287a525ccb90e3a180a0c0c1810e6d290653f8a4b14f22904b624259848a09241b3836d00ca0964a95806920a645ea4f0cff107a23ff2490d12107a244b23d2c1ab13c21e944904a41949629f41838a4094ef29dc2b2856914fd3cc63b486029e57299c2308a789c5755dc7154f1380823d02712c78d0b7537867ed872b1fb9363e26984d125d1341e31383c4934b2694a3a872d25d1307e38f871b0c052d7e140802506fa08dc1968b5e97ff1f8414080250e7a) (ReplayFast.packedGroup 6 0x15942b749d999862c7c7954461960e276423c8b0708c2276258fc479163d05d64d4817498b70b7462d82da8ef31de4847530782e604ac09884be955f15d45574a0581262812237c46f2de14bdeb3585e2940f0b7416d80d928810d2e5038c5906962ea2979d681149d323614796c88adb15b46468c8ea5d3045c0338ef6a5cf5aac9b9810513fd346e0f78d1aa5b7263c9d352d980c619da3e0c1e11ca21f0296ad56f258b019c95ec06300592dd63d78b74a57706ac5145281864649e6b6196f70e5e1cc49944e499c920be27f0cfe1248d497e935925f0e56499a51ec30b061228f293ac045170949ce6b582d8a3e3162c8f85261825a021a55dc5670b022aea92bd3a508921a141e3523780a603b2918d28f25261cac94b4f1f9e3e123a916c02301be12bc2025037a64a1cac9904f4b939e160451a4df79bee00c401a8fb69bef40dc0198f9c9bd737dc7a547799bd61de2910d0b52676133499649e792560f7c4f3848aa43b07c44ca520d8e3250b278fc3df1e3d080e4ca8202983f307c18d4f3b9e7649ea905c9231869481ea0093fea40b11a4229846b14dd48064e9844ca3fb0a4c39351fb845e47a28afc05507c6457a60ac62b1829344e3818d5d13521fca31ccd130c7234528fac241233e54ac0594c47915657ca511cc47144522ae51c88aa9a732614a6d91e8915722acba485ed2c95115e22b8a7b08b234e28f9c1890bb547c62ba8d8880b301f402c80be93a3274415fc2bf15a147be2938c969bd7051c0a48f9c856311346f582b09c233844b0651eb943a31142968c34a3d324bc1484f4ba6ba11c42368a5e965b3d2c59651e7802e4e528d9c7d70e69464e8d9872b235d33668c9927a96df2dbc66c8a61057a291a8f2ca392c560daa8f1cc710582328a0f2cc9103ca31aa8edc09b23b302740164b6f93d22d6c1608b6ea3af531c9e595f2983f307c66f51d598d652e46474cd9857e0aec66c48ab94725d244c288ab052135f62d086489abf06440c4816e8dab0a4c4c282910f7e1ee449780d10da925a649793a6866b50b43e18d5e85df0bbc178833512d2068258eca2b18ce0b0463f4795963a1e54ae24ce9a6d2227427a49e7889e274e05b89e68ab31ec42ac446188c2274a66fd6090635331e29785211af91dd66dc877498472dd428c415f82be05540d0496f99d2308c663896f19bd35466a89174a3a754d49b986d12ab90cd60d08335149d04260848300866f1d7c19b51d180423a7a646c5671919357e08385190f5e357a39cc73918e139164af8ca68adf2c2c2b78b009abf1edc3df8a4a8adb15e42b68c9a96db2db45b54b958f5a176a4eccb0713b211945744b758f6e1efc3e18a4a95532aa416e4b6d831a2dd2547cd5f151e35b2126c24d1c892b7e0b181591b212b2659c8a9d068e2cea1c7c38f0d492b165b68b5716e62e545514a9f958a2a7a1c7c38f090d2b16562830b060a2b22563cac7060e2b7a8e6c72f0e6240928e5c47f2771471e0d987eb0bb5314e1918c71060e314a8dfd62f269931361918c6b060e3132373c66d0dcd076e0ed8792920f092448351ad983e4d2a47dd74511f536c603e8db098970c8c625830718cd35960688d64a34f008405f8d6a8eeb10dc0d0450bacde49c43ba9268804f1f44013850a8cab1954932429d80ea0a7282cc08520b14696b718a289c93065c72451a3925e0682873d55d2cba5bfa7ebcfd72469400e3db86309faf48c4207922899cb35740504c21a46a48c420d8fd6965730845954b779a9e12da549d36d16ee2a0c2918a9296cb19fc801495b92b609e2595cb2b13d12cd65b282a91669312633f89b096ef14b428f8a868dd30c8c62486e893e333945bb89f091df23bc0e54ffba46a439c9154fe1a4921cac9264e13894e143c8904de389da0e624eac097012a27521e0d7490781017602e844e9bc3041c71e9747040127964f289f498572d0c1918527168d1ba661583228783346c1e08e130c560bfa371d3a11bc5199e34480bd0531178e37485e30dc5024633387cf012132066f08fe098bf531c28ad3cb26ea145428b862d2c71316e06c833e949f35ac16f424d88e20932526cfa9028640a2524c55709ed262e20d8fe48acb15c42bd85648e73317c1a48ca68c031804635445b88b6134439c476d8eda0f1a48ecc5b1901225644a891c88ab262c23784551491262e5268a4e912b262c97384191ff5115e22b8894856b263c14c8231183e0ad2558cab11afd46762218f6693932af464d8c711392329a8c9d281098a49e23b6c76d0c4d061e0c78186a32305940ad81a08a9f13f42a784f8a317110c2b0517d82c2055c0d0424b8f7e092a815c5ed29291a2e16f868b1ac935ae06a8d6a9b773c9c9da89f89ae335c46dd84d5205524864909128a2f71fa43f286fca2d72ceca5c8b46a2c7081c8be514d9f32425c209908aa25f182ca8781ca86af09e41ab827ea24319541ff511f8cca35b287fc5ff07fd43f6afc82df066209ea642c4f909fa32142a59696a1f7573c3648aa981b2035455482daa1f30c8c87b8b3d0c7231fa87bc63d2e0d153e2a784be9a5319542024c27984e50425d3cd2909f9195632a8ba6a1eb00f464150f38a9612e2878d0f108e2115c51650f1946e116464349bd937a11bc23689f294db29b4a8647ff8ffe43be305960a916b263c45a4cb99716)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e063dc879a8d430d8cb7d956506c61e640b496fb28ae1a845d987b929be48fc99285ef24ca4d4453687bb013a026c4bd85ed27a2282c09f8da71da21e040348063096e00b476580c51d3e2c3cb60842a961f5bbc98990a5263e1334587535187c2111a765c0ef1d954d364bd891485630ac49eb4a0b8f5e282a992c09d29394c36a2b827ea5d32d5c16f52d981363b4278ac6eb06dd23be30788ee9daf303c30a8f149b5717dc2f794b71dad26966d589a4a127425c849840f21154aee01b8b8e934b26940b84657aa86195c2dd405d832e0172956c03902414a76120836a99333264398872f229d49fe3df8f05089d474608989a085df0bbc5544e178be217b48e88e16a3e305dc22e8aaca3df41b485d90b70e8e587a893d127098e40c28dfc89d2b2e54ea60dc3891835468e1f295c0a3270f8ca6350eb83c239440df90eaa313302429d45d98bb2176c3f58488a26f2b0c6eb4eaf890e24c4244410f8a761c54bb1810f1d5d439e36b8746a1b71fac356508f8a5e0f7281bc3190f9140761f58f72a02f0ba4ad14ff18ca208aa7f1cfe325b907ae31281ea8efb1f4c3be4fe7a59e4ae420792ca9e8b1ec47a24fe3ad964b82663c4932ec62d0a5eac2e912d227e24dbc58f094e26dc2ed87b72d252db62dd82f110a92daea22944901ae04820c6cb6d16d6063466341cb8066072a5abc019004201aa551c04f017d27a65ab8aa313d2213c5b9446788ce2f5222ec45d26de405a22ed0811fce051494e445388ba114c5ef47a38f460e727e8d03726312f565eb846d17a9119e233846917ed3dc626f949c9ecf3fc49568413256d2abe2c08aae979f1a74b6c4b2d89fa24544bc8b2c97772eec5e741eb850601340f54f5b9fa20db20edc7b903b53cf64c981208f731ec43dc87928f3b1e749174ec98a5e0aca72ece5d0e8d036eacd80db1bad3ace31383c6983f366460f4e758572037a4fec21b04de0a423eec3710fba27f231dc6dd169918e6a91863b0c7139960df805f005934fe30994ae9a33020c2014c0f8bda303a682d03b23c9182630492ed0c1a4baa304c6070c124bba198c33124e52aee7598aba998747bc191462d9d9231521a8c3511eb50bf617c82fd0c5a533a653cb1b26ca56f41ed4ca1ab0649b410a91129937154c7b34c2588264b0214cd4c70532199ca9049cb939649fa5f7cffd25d6106c9724b2792f626440904acda4ce41c40a28fdc95872bdc78c871d2859293e3988bee832727fc56181730326293a561c1571cb20b6a370c6090dc12aee5618581194d2abe5578bf087032aec1c04aa79cca319a12bd43104ae39d4a1846e18e561b823dec7bd0f25285e0d08d6b1985258e3ba844e89f7328410a820f21b50e0655e857519350a9630995d88547065c06f89d283f719847b3870280e3047403840c3964e0a8a038c6a5018601c404cc7e30d5901c627c80c320aa0a9404c86bd09f612fc2f8941900e1026627e8483054a16a482a84f9018624ac27d9661070206bc82a964d115201a466f806300ce045c18d81fb184a26a404c836689f701a41f18f708703030c50b42a589fa13e406184830b2e285c1be908e8187030c82a84f909f650543f188a90d4631043148cde8187415427e856309f2091423f848308a21304181964d11523cf415280890702026c04e815902da058c4b1867f2926303473489950f9650542558983015601a45538d3f14021ce40618c70954f337c7778d0492c713f4495897b00c62b7a1c0c2a509fa0e0433f874d9c761fca1c0c4831fc601a4af78f3d20aa11fc18d8105023e3642152c8a920aa13f427c847f098224ac152813f0b2e06bc78d941500d2018c033831b19be26a41c08e590cc23bbc13c96a712c60a048a683db0646039c3959193100a4dfcb1d938c870311fc1c0869516350e06454905508fe337c80e8b1a854b415427c84fd0ac6120c22883030b52350468c84a7163601a418d90e707b60a943a68acd070252d455342a586460a8c615872b0549439e0338b64a19f0d8ca3245d18fa21742847c11f022e019c7f18d192345415645485cca007155c20041db8f26400c0ed4f83823e045c7a4c03719c930a6033802c984b06bc96c42a5854a0aec6128c289c8b008c2558b6084c338f413049138492244a715c0a502c63bda64ac1ef2a550d461a88c949b3f0924b034ad39b3e156a567d4a71e920a4a566cad3159e149c5664071823e022403892e89b2709245894d3f9f060c8a4afc95f1c8929c62d885b50b6e34fa0c0c18114e1349e0cb801c994345241039188961f429498d8d27226d257e4af856719412c2e95d8c70960338acab48b0b0ae62c02584cb09161e16046c94f83946a149c5184eb38afe162c55e4b279d662c9a151c9e314520a8c5094f2b815a2572649c0ef0f81305e60b82a918ed286650c8990991f324c6478585194d324e2bc857f19253bbe1458f429d9b05a48df4211842244ea75dcb39169a0d2459d4d278c16349a005c20f001538ae2c091f09adf1aac8734cc381023aea658c3e3219d323649590549077095441d4ab383662aca58fc4ef173517f62fe8f82811b24ac04646578cae3232194c1c31ddd098e194826284b706fc12d45b98f5e16e204cc379013126fe2d989be92eb055c4ba4aa18fc22a82583ccb11add2bce1818e2a8adf018c766456595e6) (ReplayFast.packedGroup 6 0x6ac28485cb119e21ec1eb40278026124407b802706ea048c2b78d92804f04fc00984c10752039c4028897074e4f1c01343a7969a278c235810d0356159c2e588cf114e1c2428683a700260ea409f84c101ce201446688871296251c24c80270db620641f7866308390ea6086810f168e159c07b83cb216a0f5460484df07510f5607b810d21210ea600980f713c611ac08685c1035e0f2c4a4818b214a13e427b848f090e19f48f78b571f8e576401e81170bde274c4b14375802603dc086856706ea42d4275909086eb1b5c248801301ee13044f1846b021a06ac2b385cb119a221c4678905119616c40d7813f1296251c07380c9100a201c44b884b004e1bcc7268323168a1f5c04784a10e66362c38486330c6a0dd440c875707de236c326841c811f1adc24c87350dda2d0a013c13f002613040738805019203dc08689e308d6159c0d581af07962d3404586bb004e54c43368b131d760de40978f1b013a2e3a045c7d1112e172c467887b1296251c25084a30ea6009c331866b10321c341d38b3b07aa0dc430e89be8027278c235810d0356159c2e588cd11ee221c46788a310f606bc5a0842d0646022c24897631686124c24a8b45026239345a6808f00260f5a047c6df0cd613743bf842301c20d0cb8a408b885a0c8c4f1846b021a06ac2b385cb119e229c045891309fe2cbc25d9483166d022e5a089e308d604340d585670b96233c45184d901c210b419188a7035e5d8c5a18b2f05962cda009cb41085a0c8c24897631686125c1e594fb169a1f444f1846b021a06ac2b385cb119a221c467887b11a617042d8894b128e0e8c1d483a5074e141c59f841f0116023c3f7801307ba238440b86410ea21a34339848f1d8e237a20fc9e308d6107c1f4836b018510b65a089e308d604340d585670b96233c43d908f1682278c235810d0356159c2e588cb116e170487b84d70dae1cb431d87e309e610b459c8129168a51e41a1916a89e7135c0868567079653ec28e92dc89af1c945a089e308d604340d585670b96233c45183cb09ae1244a7d84f3168a393437e92e289e7278c235810d0356159c2e588cf11462d0426b8491120a21ec2498b4307ae0e8c6e88b3b09e62cda28ecb41021a278c23585670356172c46788a3119622dc46485c111ba43dc43d86d70c7616645a284931686041c1eb83a30a3a09243db90cf162523765a089e308d62d1c08681ab0ace172c467887b211d23265a0849109ae18ec2cc8b45257e04a465b8b388acf15fc2b38579169a2d145a0818306c6364a087c8ed0fd63402086c3cb021a0c8c29785290a622d045a18b47035e2324083838d0b3a43e47118b4d2b363f1c5a2857325c9043646e810d13e61f9c1e58b411bca14840d893a3173a043c5a1410d879627cc5a08de50a421fa40d894ad1cce2e745a191892ec603fc086823d091210ec5df49f3ab262d1c29289139686090407f48dd87962ecc3f08b471bca14943799723168523262978531168224c45a347cd91922a423a7d42f2b3232e23a1c197006e3bda383cf19079d11561c68bd28617558422a830b13e11b065318a5b0a4e297a34ec249120e244c2988b9e8c5f0444623406f85c60c3a02fd21500de480c98f805f26a244040198fd3006a4de4830405f80be456490a862126a24404105806f24060a1612490ef0a8101be02f915926a2440410392170c1e0a148fc806f11c2478409a921523da483c255c69907a256a2037c28523f201bc9a89101242e017c8ac8207273e4e145db91ed2bda46540059214850b01bc01293512202485c307805f22b2081c124935d1fa6478402192150c421a64142881b103a4e7c9c2939711fa2edc6f78643232a47b402583cb00f21ae43d18dad2aca25e42554285a42e4784207921326a24404307805f22b2081c124965720c208fe1f2839680df485c9b6805f22b20a0c8ca828100de47e482c8271047d01be90b92150d32017c8ac8621050a4d44880860f040e09240da8e871d060e1c32791e100de206c40f881d10324fe49cb866f0c861904207874f0f9a0f2c383921311ba537c1cb86c109824efc830406fa6a2440490b860f00be456410382491d0a595c9be405fa42a4d6c90b935122024854124805f23da0854742806f1fa600fc830936f07a2483a02fd1e10d3a480c1ef97490876017c31783c7037e090410f93df2be6311c71f806f0d723f4a34ec69d081647e234ec05f0d3a06fc09a920301823f4c021807b087e5e0c1f087a312f253ec255c4ab1d951a768f09215242e1a64029869d007a01ac10f91cf146e22a43a194e12dc91a768f089f326fe48541f2821f2406483c8e787470d3a1cc454b49f3a6fe4d448809215042a0f949aa89f2a6ff0f94352537d807e41829bdc05314414de6742803ea6df182c6879656a6db01bc7e95351a42a4d448e78747033e483a9b1c37f18e54d760379216a6b71a6490b53558d3a480a9a9c54b2c554d4611081dd23c14c969e180e6a63f0f4c9074a9d953a0d5459d530d8fc63c9a0bcd4b70dfe05e43638b60a24f3164aac8c6e9d3f1d74a784859a73e21626bed12722511a864e994ba8adf0d8c3dd86a10c263a7c6be809d2bbe4eec0d7856e9afb3a7c1b18d7d26194c4e4c795449d3f4e2c35047bd8f32057c9b187bc8d430d8cb7d94570d4209fa587d4930485)) (q (ReplayFast.packedGroup 6 0x141e84c937f2132431426c90410c161a34aec90c70a0e3e9c26b8413083642ac85190c1026a3cbc84e90b3217614041e8850b01da08146878d2a8a17431430f84d92082182c025805307664124437820b11c217ea283d5d90bde431c01e839b1c1e141c02780512bde2454284c5092181141eaec85ef0bda431c01e839b218a1364820860b0d1a03b410285072bce427430f85092182137c85d90b307a21404ad488e111d221bc41283b3000220aa284c92b1c1e103c20a90a3215601ecb2193d724ca10dc4bd917d0305141e86384f3218213dc20784a724ca428a279c4df2a71137603d892b006e4d34bc1445988b2081427988e110de431484c83e1213a187c1f290ab0796136482088eb050a3e9c004842709b9116627988e9104a238443790c521320f8484e83e521560f2c26c904104920854a6a89df08b20022279d0c521320f8484e861f07ca42ac1e584d90a82410226ed5492145136626e84f303a613641e595d9213113e61e890ba89e750a427984d9218a08843a3824917fa18dc5d844f389b20f2ca14822120ea141412488a90e8e39845d244d989b250a403484d9044241d4174824909e62f5c3a386a3120e54945dc44f3a18a1a6486344d989ba081410e9049218e431431086070d32190c470939f270a002c827826f1f4e135c26c90aa89bb077484c44d98b8a4262251c4a31655135e20c90c6894700ec2828b5718922dba24cc1350826428a24bc4132605053e3f5814e892b12542c5857f15b912565708d2c8927305c51d405b83c23944af7805700b62452222c2230f8a5bb2216caaf1559108e0c8818902e10a66a63866726660a6220fc6831d3d1076b1780fc807f0df401f43ef943a286c2938c4487bb034cb27437d8f8e1ed4351837d14a90f5e03d8cb087ab13c469f43bb8a16489490f877124450ea61918c57060e31da1d3c379030a0644097927486f7180c0fbc1f723590dd613084ba86b70c643a34353835e562a1a6c1af1256019c03181172322167a1a2c92b032e02e405a8ecb18510bbe0d7892b25a906660cc82ee867306bc495817302ee01dc095803725790bbe63b8bb5068a31920ccc76f1d6a0d341a98c58821f01a43a395ad125606bc090806712f63c9c393809b1cfd04360d7810f0332048412f901702190a8e104821722e9097e0d7892b06ba3c6ca33809d12f5043608680651e4d043608781af033204841658747285e065c08693c91b462d7c5d0410d825e04320ccc3190332097c82a8f2684bf066412f810f022e27fc09783790e7a1cfc1518cad06720d04b2682ee867301f432b42ef83320b5e18c8f26854706640d7811713fe0de43a1419984be06bc08782cb022e27fc0cc8319025e0de4495835d1e36519c48b809d02e60cf49af8d2515462e3cb5d944b0b461384151425f835e043c097837912b20c64495825f0bfe17c416b86c916221f9c793835d1e36519c8ec425f863206bc08782cb04be0d7419382e913f23c9c2fe8ace84bf06bc08782cb05ba0c64097816f04be5aec9e786bd181a568c393425f835e043c097816f05960b7435e81af025e043c1358d9b06320b2c16e8b570046045c4ff827706f20ccc116829b1546111421e83e6833304bc1bc892b0fc20d8465b8761117625840b7807d05ba1af43c98b4b05362674551401380262cf2087c11d01de04bc1bc81af1256043c094801f1702474403a936106ba066438b9655174106661bc812f035e03bc09481990e8e50bca158bec833306bc1bc812f01de04a4087807900fa097a094c92b1301043e0b58129021d05fe09791d3067104a607a80ef025e0de40d7892b077639646f9892f13a63d0ca17955c821f05ac07b80f501de04bc0d7892b02fe274c4c6897b025205ac1bc936905ba474c4dc85f90be21b34042810e82ff24ac0b583791ade05fc9b482dd23a626e42fc85f10d9a043e3d9810e83174da4737417f825e04a6a17833c821f22749b482dd06661b34aca9432821b43ec1a0408f98460664525408b949a4332013cb7f05dd004e08683cb00262d1c0878bb3169a2d042c280270b262d1404795c10dfa04a496986c7011504a62488cc6811f023ca7d92e2811f2d145a089492e821fa404797631686124ca7d92d2811f022c2ff85f11621022e5ab84bc804f2eccac886fd2e824cea009c9e308d606bc086813f079617040d585670026172c26080f70752233c46580e7114e22dc404885b004e022c5a685a1265a4c64757848f0cfa1f8c04784a71bea2d14181812922d609241ad408f8b4203dc2e081af16862cbc59b837b020a0484181916b1a9e0d0c983408b879604340d789e308d6004c07b81ab0ace172c46788a7004e022c19188cb116e062c0478b430e1205fc5a281310b2e4aec0be408f821a06bc4f1846b002603dc0d585670b96233c4538027011637d418d82411c79022e1658b37165e244a013c13f002613041d480e7283a23fc40289e308d604340d5856701ee0f2c24880c9074e009c1919763168612640478b4d01161b5c37284f90c0a5762047c6f30b4213da013c10d13c611ac2b3801307520e9c064813f0982039c40288970356172c467890501ee06bc3eb802709421acc0474027821a278c2b38375004d0e9e248813f0982039c402889713c606ac5a293c71386060c72686bb068654c45a6437588d6) (q (ReplayFast.packedGroup 6 0x1ccc12488bc875b00d445e87f7048a4ff494d438789a6183c06486b30e66128445e88970cda23e43ae41b581da1d2470381b507be4eec2f694df09e6579a0dac24b0c1e03b40c98749036a115c3278387213655941f284c109be42c43598501075a206c410881911e218948239237043e41c439786e4875b1acc30783ad210a1fdc5b3891e875b5cc42048249040a07220c9c0ed0086064c20e90b6832703b412495df267e064c99781cd89be55920c9c24b08ae1b9c26683f10d66032401a81b5070e22f44b5881b0c36225c3f784a1009613fc1d692fd07be0f1a076c457081e4cdc22b840f0826407c01f8457081e4b9420593212aca115c20792e508164c840768fc5268903b626086d709ee115c20790bd01da092c36b803525ca104c80f804308164c847bb860f0e6a48443698193039a208c410941d11e2039c2f1813f0e5e497c08b811f19c9064e102829500a2013caf781af03251cfe01a80e92b7e4f0410288212f022d62076c24b08ae104c207901f25ca102c990866d117a208ca0e80e7027e22f4410884d1eee0714b4e83e50d721fccaf785ed01da471403b8075040a33e4594828124ce5bb4037c72f00dd092e1258457081e4b9420593210b8a452239ac0c70d6a59ea125c45708261cd48968ffd04960d6601f90948497115c2098ffd08164b3439f927d1e2646bc12a87510f6a1854125876f06b2477441792d70d8e138438043598c2a01040de86c926ee4e54a1784f92b32269cb2a8c5b19522952125c61524663c4c8d78041037a0dfc1ac831d063e47749ca95d32d16092c06a8f8686b3509c42c83588f8716842cc92be8f6b115c2098ffd08164b3439f875125da48cc96f87698e8e56f23abc31d28291d4693e8f13235e095402081bd047a366c11092ed1e1a0b3c3f991dd02b2058c26c8959257645d401683cb07c630f406e92df256a20cc96b8877172d0b3e06386b5059d1cd622b840b0e6a125c89d840b0c2e52848548b71262e0324a2b931b0982194c1e595df26520f8497d85012d1223e4928873f25251cd622b84130c9e1cd42e2956509be13b426080432bbe40f48a78e2f22864504b4e83e501921acc2f684f32bce44cc28084a11142225c41a87fb11f2494488e973127fa2704036807700ea102412290ed165208141ad82292222326454382a9062113ce1f284df1bae44dc8af84d7087613cc78f47358b8a3ef222bc45726061cd48038c250eae1d4439a900708364c2c6128457260609a43b4879389d6468a3b4d309200e4924987872f2aca130426f8b930d664c123aec4c52a7d1d4639a900708364c2c61284572606047401e95650b8a428464184df226a4c3c6f393048e6b4b0439a803f21411cd622b93032aca03843a887350eba44d4329883d284a0ce23aec457260655943a8813f04921d747e2930e8ebb130499288bc8e6b04fcaef84df02da4c3c984930525121dcc39a82cd0ca644d23a8c45726061d443abc5c522691d4622b93032aca13043f986b92d3a0f94052806d2372184c20482450ca24c3c10288bd2612240c0dd881b1046208498280c7273e507447884df23ee08ac073930b063a162caed85e306261cbc92444579ab6114424b841526161d2422b90a08e93010c20ec4ed02d2107222bc451092e115c98446e78c1a1acc26685af1142225c41288f90dce22f222bc40b1ab6105498595df261e115c89a865316e24c1439a92890e7f09cc9fe473581921acc269925111f2225c250850107c24bd222bcd5b0086102c20a930b08ae0914129826727fa3d048d04457806a102c6ad84152616577c98784d30c1a010c0e78823283a1ccc98284df29be4f4422b813f01cd115e49584512c5e511435086a508ad1cce41180351019125e24b84191e61125e24b900e8b731efc2dc472d83824c4a386c0191c8916fe1be85be8ce71f9433946df82023b2a02ec7bf00b91b6e05b97188d9b020c801405780ae3bba0fec2010bf206fc2f692db03f90de60ae837d1b81098e3b48262856b24ac15a433b86f20cea06cc0d921f916e63e185b88d771bccb8b46b78b1e5c32339c75f180119ae3f48749135e290232fc0891401195e2c7945a8a8b1514515464d8fc60e3a31dc67d090d05d63dd81af02e918d6a3287e31eae1d74587463381ee3b4230ec3d126dd172e377836e8b3f041c7a44585953a2d321e2c5190a2e18ac1e24567835e167a2a0c0c50192511498b4527a24a182c966451d806e0c64035450d8982417a284c27f1f5e09e2225c6a508962952283c90d244113e6a1795990cbd136670b94108957082c84c4459abd2152c2ff8661097a38844c1420b8a0e383c862820b1f4e1164255848f0912135c84e84f91c1e082c7d384590956141c247848909ae42749dd85ef29be431c01e838d2176136428585012166137c284450b9a3a199469044d99bae137cacd44d7925600f402a87a30876041c0d98d12895742ac86384ab0816428a255c20b1f4e116486393bb29f617bc93284152182165cbc1445984163e9c86284d920820f2c22c83e107ca427485590c70816428cb2184ab082a57d486044ab8c3e09143558425042a1504b07849991c221bc004420b8416135c855420b89b24104863820b1a5620749cb8499213a431c86284d92082182c25590ba84170f9426c9041218a081410592372091) (ReplayFast.packedGroup 6 0x3748718e2717a906e60da8d7714a200f420d8c8309f506d61078219036a34348ad41b5840a56b410782411b965a9c0ee860522a606e40da917922e645b434c86511aa20e1430f83d10c7e23849cf881918363b4c35a9171063a50548aa433f86fa1ebc3db87bf067e35922dec37d02ba5834708828b0b7a1f0229ccc8d0e4d002e8429077210e002cb4e95650bde184c255853920f2420437184df002241fa371d077210e420c20d840f1f2e41ecb21818324c914e6005837d20ee04d483d83e52d3a17b4af39565210e104c2078f9709e6420a005d08720fa1a5c83b803d21020f4c00580551f8e0f843d18205073a0e6c27f8613098212ac39585e12f2a14e2005d07d21020f4c843869720ee00f4005902f0c1e41e430f86e30c7e1cac2558c83082a420a371c61f070a421c83b88e10dc6412c20c87fd081610547cb907b2106577c07d8b7909551b8e470886f001640bc10a861f07a6002c8179087050a102c371800880174214005907d0b8a41da005d0771bb61ca4821820f08a21a9484386990c0e17ec470939f270a002c8259077272609bc7cb80c1146d1ca683b821d03b91b969cf938500151b8e21286ab20f51af61168d388d6315dc3a98127034a21a4431881310be23dc0a694c308261df2357c9d5140a2ab2348ca7f0cca29ea337cc991c5a443231dc37d008633922f4c06100ca3a4a099c7bb045a222419f827502660744016854183e247a229ecc190fe609fa283c67f2951136631d848e89ab1ccc30844cd80c20194016414982922ab2265c7830f121f1224bcad10576276a1d6c9d3089105261d690871f4a052485f4457af2609ea1d8c3190dfd06d66e581b51ffe4bac8d882211b364bbc08e9097048200c495b92e107a21cac1d89177041e0a0c3718bb687635a9c2f68d9b25de088426c945123be0b8c748431f9a024ed406142558ee6095418f83b0883b121c038848a878f058c03d854b2bd2116433085ff16590ec65048f00875b0eb40a3814320410eb67f6814525490e86970877325c50e1e6688b69057629621acc507121a1354265933085e717cc62489ec85c30aec3e642cf8256155c667936684af20ec16792c2849f047c9d7424b80aa0f84035423f9e0a0c0211eca1f00d5080630f80b1225e23840008908836b09cca0740b18c3e0f4432240498e6639ea002c1b5202a00147de93870162515c260865307960124a508c831f46409480c80c90d6607741f090050a02128444c8871172e08747e140b1800a02c47de41b5800a3ef45b880b1a03e10542e2900e800b03b4002900f082a407c058901501f73cbc1d040b1800a403c20a901f016243d481240b181623e8c0e280ed0dce14f4b158257047a22f2058d0190496401400280472716403c20a901f09da0e5ca5080ed1e5e02c47e790150bda0f2c81281b5098a08fc5e48b7b01f63f0c45082e300a6080441282051b29092e002900f082a5d8480f40b18bea17c48078415203e03b406883f32d5605ac6b789d325cd001607680b11f4606d409a9005203208fc9c590252aca183c26084ed09ce407c80a87710d661d7447c8901112e20942508005039d08fe27f8501202a139ca2485f12f4902c6ab280ed026a4014228860f1b9a373c26081b51f8a409445e881b1042207c9cf886f11e24fe411e901509be407c80c87710fea178c2f485e70d621abc39787290cde3f7434888df112602c4125823e81630fa421294c92a2a1aac05882291f91092e025804d052a087c7e1423f876214a41da423d8e6640620dac1c52afd03b612581c503263a3422b841303263ff424b80ed049606d411f8fa2836b40640da8793204906d645e8733039a40520c9c03700e505060b481b480e7115c125806f03264bb4076860f04920e1c8d78073047a0d640e2860f04920e1c0528277235e00d40e7881b273e3fc418e8140847b46bc039823d0c1e0714327816902da425493e8277006a093c71586bd039e477440d86c9273e3fc461e831d22ea0bcc1704387925608f403c86b927ca04fc0ac8163212a256401a802d039e031407141b5ac5e36f20c9c45700de03b4125803f212a064c26992de832742540c986b30d6a4b5c8ee81b50d721fcc05291af00da091445e881b273e091e3ab8ff0836b0374495823d02b2058c0b687c312b249f401682670ee6519c5da4193806a064c0b695b524f9064e01a86b9014a46bc1228cf92b6e25ac140861b048e45d478892330e5e4b7a037c457081601bc98d8457081603b4aef806f2652010c12581c5032613b426f90a9262e00d439988bd0fee09147018d812525064e22b840b01da577c03793290496537c9e88ecd2152134c01a934f0bda0f2c02183e125f6064c98b81b509fe38f41c3929302da2704af78249237a091c67c967723050e1e99487f70ee6206c410886f11e2209c2f1918318a249e20dac541288a58bc35e813f048a16220c9c501070d01be076824b0c1e01bcaef8f89008655941f2803f0982137c10593350192064c937811f022e33940ac92bb040a56fa0c9d5bf040a082491b918c80df064c076824b036a5594b4e83e509be17c41e384d30c1e3d4c1d6881b104620849cf941d109a1cfc073800f018a031c09f92090d721fcc05291c100ee01d420482451fe22ca4102831d24b201bc17043f18142306405243c78496)))) (q (q (ReplayFast.packedGroup 6 0x246e08b974f035e176c3d885d9089e252c0328240817706bca7d803d12921674ab188ed123617643d88117129624c403080bb054e113a498c1af29f6167401e85d91236045c498892b092e02f452a494b925610ec02a8496929303dcb80494792f6068238cc5930b3a24ac0d781071bf603bc07a8485009e274c1e294530bf21c64b66491b925606bc2ce956311da03dc6fa8ac10f5a1ec4090803702060404593843f180610a41f285d90f460a7248bc59d17661bf248ac107035e4ab424b491391d626b206dc107036610cc21b80db034124362dd875f104d167e3e7891a89932a945be8b5d032a2e0a1acc2e9274e2e82108c21106b242bc255421186b2488425584c92159082688482110412085c8c14211842243521bec37d0b3d11661be845889e70df427943c786fa0f1a484c37d1651135e1be84d682530df4094434d86fa0d3226ec37d09b9241e1be8f0c91d70df474e48e986fa2b7a473c37d1b611d0e1be874291bf0df476b48dd86fa4aea3a7c37d0e9d236e1be8b6c91930df4759402786fa009a198c37d0661224e1be927283f70df40fd489186fa38aa444c37d142d21ee1be8a1890ef0df4672415f86fa057a3bac37d0ee9216e1be8d6490b30df45bb465586fa195242ac37d12291db61be876c90970df4709483d86fa3d4241dc37d1a5120ce1be8d6a905f0df48c8465b86fa196a415c37d22f9209e1be91208ecf0df43b3481986fa2f6240bc37d112120361be8cec855f0df4157480986fa341a14dc37d0535201e1be8e0c84b70df412d449b86fa126a402c37d13dd189e1be862690030df44f547fd86fa21523fac37d1b2112161be84848fdf0df463147d786fa35723e6c37d18f51f1e1be8c4e8f830df45c747b586fa2e12381c37d0e051ece1be8b808f3f0df44c1479386fa26023bec37d12b11d761be87b28eaf0df44bf411b86fa046a2ddc37d0b7506861be81a08ae3552c25390e88acb159473685711ace160c6b042898b06069c72b93db05111a2e1be868b0046469a3a8c37d1b62090a3a4ca0728e51cd616b8bca8dc70c5c38b96550dc51cbe01c83f28d6b30bc35a472986fa06bc6ae86768dc73c9cb8e8ba08da70c5c4d746b5955a2ef45dd469b982228d231ad60b0c8118061be8f828bbf005c011831e870b005c1c245c386ba08b413b821b03a6074435e44fb80d21222099c761111204cc05081d1180d12860d8859d28ce20048ec8176892f0df40d78ef4879b53ec9c44385804647ea1bac37d00ca33b218fd21d13610b86082801c832b160c0ca42bf8116081491b42a786fa00f41f2969d2aca10245c785ef0c2610146dc8a4884d70df414792f284c35a9c2f894291b3600ec5ab823d23d21efc9e7822d1d360c6a107c6a514d906e61be803b125606bc074803f0226264c6d8827a836b123c82b40e992563c22045c205011606d408e81b9041e03a45288f2325da134c10680c300760474624941f00462d5c60e8dcb0c6a01c4177860124f908361028d0081d300f4130949d040a06d461c808b03720474061820f0f3e098401e8efd09a603a4106811f09be13ec6808c4900422d5c25782950bbe327c4af420d840e3bf42698205048208348a080c90d661404250889910e23aa45cb40e9849224ac86e8903117a00d48c28823283a03a406280c722ae1b4c5a880c284c30df410281b518721e7c045811d041e06e477e84d3007a047c120824904d6437448188bd006a4614411941d01d2031c8ab8261282a0dd4b30839302762e3a135c207040a09ac15f829484d708140da8c390f3e022c08e820f03723bf42698241041a5b04ab886a5079a31fc1c985f2849f0df477b420f840a42540ee8ba2837306d46cd8a510c2606e4aec420da2c644ca0dcc1b51b361e7c1f296c1041a06e4a95824f0f1e327c67084fb0b86083a127c20507ca06e4a9581b5041a366cb608613007a1a9479386bd14da0da4127956322f5083e1709468841b06d46cd83e500c6184c01e811f023a24ac7b0820d2d8208140dc820f0d7a35dc352869b2b71083e1a88c9f1e4d08364d4826a83731a9415341b5840a32f40ee808b036a083491941b5a2ea022e1028219041e022c65e81dd22b5022e1be8205041e022c10a81b51f523c340dc831f07ca43546bb86a50816434c7358726863f0814107808b042a06d47d4803700d60afe027831e837329440dac205041e022c0ee8fc1040a07746cd8609023a090410c8215041e06e40da94911cfa45dc8b68d51208a45e48b4861f09a61dcc97b863e837308143cf81dd1e45022e107821504320814120808b036a083c10a820521b207748b941b587a243448ae8c3922d9022e0da8089041e085410282bf0372022c0ee91690286411215fc20f0432081408e8cbd22c2526c25191670e8e1cac5c886a507ca456a0dccf4f036a02241078219049208140dc82bf22ca128c34c80630cee2ab41c284968cef06bc33b438584f61a9423f83e50d564d9215fc37d040a02240da81b90482366c0ee942904f6280c25183e705de0afc3c0847f00e22aac35585ad12210afe15f89db057a274215fc2bb057d06e6124827f155a357c6dd41b58112083c10a8219040a09040da90cb1aee1e7c868811d0d32181c1e8861f2052294401e81b921c2134c395863f11ce239445988f1286a57dc86b90c90da6) (ReplayFast.packedGroup 6 0x2e64b808eda8d9713044568533028e245c48d839701a6104c76197890fea43cc36589729237130448d84d329f637a248dced501f6104c78e4917aede1b42474c5b70b6a59b2462c4131d85203e0a38533099e130440797011da922b67b78ee70a66051c46288ad1e163e1446ec5b50b620f443958ea52bd523160a384d3099e382c1cb8f7c915b3b9c09a8f290a66051c45686171f0a38cc9f4881b112e5e1c2088f5929f6137c7be48adad3a3b9a404c5b50b6214d2299c53307ca3b9a299c53307ca3b82299c3e30a651fd6219899721fe5e22299c1470fea1cac1e585b50b62202475e88c50a6622b444b84132f0e3bc477c80fb08363c0a462c147098a133c77c8f0301f6104c77848098fea1cac1e585b50b625dda3fac3e51da91dde72f83f51d851db62db85b30b622f742408bf08e3324ac4d346d1aece3b3a31cc8230b0f23142c64253890e161c2e98808828f3e340a38e37127a1714776420b8c0e022c9f541479dda051c6ec893d1f16082c79681351e1e4fa440d886f0c7257aa105c147082637620a3c93d006e094c7769565007e082c0a38eb70da23cb438c840f1f011c667768037127a094cab2803f07ca082c0a38eb70da25a742f68f8b09e65cc47ba95e708123c3c10286990c391b4601b962d0da25e0a0a3c0350982183c2d985b1039e206c4118897118a5dac7ae84df1f021ddc0a3858c84a709141298f411ce11b4649e8f8b026a3c3c122827302ce38dc2558699042a4dbc31cc3d11ee916260b181590efa23a225bc4b7288a164cb1744b99152285221ec75519910f3601f809d01d10e86033806313263b421bdca1126ae2ec216bc4c105ae53ea1a9c2d91ed60b6a16bc3e500d21a94793429981da4c9a0bfc7ef10b210f4244867f19ce5ad425c40bb817601a405d8aab1a01038e01a80e3039d05be495892f045e251a05fccad025a0bba05dc0bf21b602fc0b78bb306ce05fc05f816f023a18e42ce80bb1766066414c82d7122d0a6670a82b682df02fc0bf81170c72167405d8bb3035e04344ff8743281e436c7938065043e0f345d080bd1a72551c77d40bf8c720dec01d81af02de0cfc13c835302fe045c31c882f06f606bc0b7833f0b2602ec20480150532547c3f59493017d0a66b158727017a0a621a9c37b007606bc31c816f06a50dee0d7817f023a18e40b7833f1e3601ac3e0805302b60dec130d6a70bde09847c7827a86f718e40d7816f0f82056c1a9c27f067f00dc0ac87c082df09140bf8117023a18e42c9859d01762ecc09f892b0632088403289590dfa05bca8f80bd13a60314197962b067e05b42a28c35188a288c70a852f07410cfe8a688d90b120f6a197d5f504f105be31c817f022e256403082210b2602ec0b7816d065e3d0c13c432f8d2a09e414782e7053312247f9416f82fe045c4ac8061125601944d486390b3a2ecc18c8221023a02ec0d7816f0fea09dc147822d05320b9e3f586a285331bf419181e50912385448e90f10a5e4b220bfc639035e24ac14c8197009e1be4090801d1e8605a40b5827b02fd09d60358275125614147c3833f1c9105fe14c81971256013c00e854505ce06bc14c8197024218e40b585930e321674b3186f915ee02ec5d9832f0dfa05fc0cc8cd882ff0a6402781af032e048407a806b0c7205ac495801d0df23d0c0c880bb2aba05fca828b210f6e1b447c3861906f50b9e31c8299032e013c495801d0b3a0b9a197cbb3021a066479d4299853206bc31c88dd103204840c785930b3a1c643f780bb065e01ac3b6891b195a24c412f896306a6258461a49638ac624cc18a84511736248c605896f055228ba4b0cb9b124524c63b690db1741246e3b6863911ba0cbc0d7881902420404495802d0532026c48d85d30d5a122248dc93317411db631c88dd065e06bc40c8121020224ac01682990eda01e471d94a72af11db614c86390eda0a6431c85930d2a0cbc49581af11ba2064090899901763bea197c6390532164c05d8017006e10041978ff30edb174ca498488865f019406142998c72164c38c951f0532019468287268533547c0d7863911ba20642c9859d0e321fbc05d8bb3065e399ca6692570f6258ac22682992bce370c905432f8c72237403581af10320484080892b005a547c0c785930e322ecc197810d0eda32b41b388f514a9205e84483d121290cbe31c81af11ba20640908101125600b4a8f832f0edb026c03c8358865f18e42e981af11ba2064090818f0e32164c5d9892b195a246c219876d102e0cbc4cc491b817618e446e88190b26167438c81af0fde245c4918121020a313486f91e50a8923764958015003e040c0af8ed08c7302ec0d7892b0bb65d643d7863911ba005400f806100a61df4768934b02a220a461048dd835e176431c86f90bb61ec43d68bb31256245440c81210b4a04140809455006e10fc016844f013601e4af385f91609206649580f50226125a37cc1af1256065c02780b71e7918e60d785d92eb25d3c05d8bb3027e24ac08e86390322013c05b843702e200dc46e8743005a08141108245018a394c8919093006a595c41093c101ca130437e8d8e8c73045c08e974f035e1764bac8f3501762ecc484812b0262246c21993672c56566c2f785ff10325a9c37c850d12b218e44988bee92b324ac0328061092d24c65ac882b04ed)) (q (ReplayFast.packedGroup 6 0x29a0aec00f09ce5594053402b801e029c01584c12ac900ae053800f2aca00fc053800f028e16cc2d8802b09be091c6ff8f6f1ec6103c3b88f1d0b8a5524bc1815d1c51091e0a3800f0056137c12388dd0e56095c015800f014e0f7c9dd85ed008616cc2d8824b0bca579c1ad84d7094e361a12bc1470b6616c47818f0b0ee2103c77897830bc604fc2c388fe848f00fc053800f028e16cc2d88f851c123de43b8840f1e4a1714aa497831c620576122813f0c7222f2015c03f09ee029c007814700563d547a688dd07ca5a7477c849b0bda13ccaf3402b807e029c00781472f0e226445783e50b8a5a743028247005638240ae8e30848f37fc714815d81921cfa015c5b50b621cac29b400f9256003c053808f028e16cc2d88daf1dce3b6c3b8802b081e3b0c03d954919625e0c1228ebd027e05742c68de91182231c437882511d222f47208e190a0a09cc19c415d8b6616c409f815102ba16343be88c110fe225c12a9787135a3b3a015c00f00550596028804f06f103ae01f8e0880575dec0a3400f828e3b540758de909a600ac0078ee702ca029412282cd1c3201045e082730142397c750806d00f6095412b88851cee20d412342cd801e05940528245028e03ac6f488bd103621fc3f9825580f601e43bb40eb80560f740b2402b82ca00ac01f8de88057051c3688ecf2f0e225c47c86b31daa5944770400f9daa051c773860d02ca16cc0b4816d1bd23a842698773001e3b3c01585ae801f051c0b2816d1d4205a46f48ee7027e3b5426984b5001e397c12a8e77013a026c3dd815902c6029c1e380dd1d8600b41fa805b100a22047208ebd10e223a2007c7730b6e16cc1378e19006a1fdc166881b10462084767887f283a23c49a980eb123e3b0c00795fe896b051c773816502da3a843b98ed502d237a42698249096a16745d98be6896b16cc2d88bf10b322fea24dd78309ba02ec21b848682cb023c6d740a7828e029c0b2849b003505962698936814f059404789451286051c4ab8043096a24fcbc388a11136225c412888311f212dc276801b24a21d8c4e0816d129e0fd44a080a7048a09cc45e894c896f5e1c44c887100860e6c1e589532bd6144225ac165011e25144ab80430b6e16cc2da85b101f6137c7b8839b0bea12dc69b8d611ab212d435044b792ae0594047894512a6137c0a385b70b6a12dc699853b1a7624da25bc4df27a2010c1cd83fd096d126e047803f128905964ab895102ca250c0a3808f128a010c24d801b099e13141cd451187c224ea267c5b3099e17b42f786170726254c4a6840f0dce250449f9265094e24dc46e95e71275133e9dd84c592a60f8449b88dd1275126e047894512a205944a181470ee216cc2d889370936139c49f9787081e226c4a088c300f6163409f93e28937254c46e893b07c253ea0b2c147099e24da047c08f1286059420d895082cb023c0a3894312ae059449f80fb082625021c4c0d31c8505964ab841b12a224dc0b284ed003601244a6865307965de20b2c957126e1314bc38899115e16d42d894fb079614d2047c147115a1b2c407808f0a6605943fa849b0a223d8c09a83891e05144620d88ac8937106c79041d589ce5c020b2c08f101e1b2c4568533028e059478b97871142209420d8f21072e194c6f88e7b1c3d059604786cb115a14cc09a816529f607546eb841b09363c0c0a383891ec5126e2da85b10b2e07ea0eac13503aa559c3d789b683ab19cc2998653115a02242db85b503aa1aac6a2866d04f22f6a1c4c8dd1ef107562da848103aa0e24544866515090e262da809315fe199457e41d58b2606c45ca8e1c82cb16dc2d985b50b6205946b98d3d090235d454086690cca024c5f48d790ade2be20b2c1351bad023e40786cb028e22b430685330b6616c4761849b1d9e0e2435997872736023c24384331d7a0594b1589bb1cbe19442f5861f1dc105964078ec3011e14cc0a388ad0936121c2198435086e1b2c20d8edb0eda16d42d8855307f205942ca81d51ab1059620d8edb0b6a16c40b2859703aa07ee57d809315050756bb281bd034200ec4bc41659d9e5e1c44c88711d7a23a4720939b0d660e2430685b50b6216b44d18d591ada37443b986630cda3a842f58be104da059430d93a70f8d023e45686cb0936106c76d880f1d861db40ea8673011d0756365880f1d8616dc2d985b503aa355c06d8d3483ab22b424d880f1d86106c76d85d50b6e16cc2da859d0b3607546bc8d3d15f21994240891a83ab375c21981fa811f16dc2da858f0b260754240808f0d22024c57841d595c6024c533408f8b2615442c785d3037a10d42198e3507f2023c35781d51d59126e456849b08363b6a24dc80f1d861b2c29981470936121c21986cd1da9126e4078ec30a96340c33086cb028e174c2ea8ed50936144421986cd9d7a237477045118d9a209c28881a08edb203c76186cb115a14cc0a38e1908363b6c48b8ecf26a6152c72f93f110364e7c769831d0eda39dc95f95db2cc238f421984870ba6212a3b6c1471c3222b4365880f1d86245c767841b1db64fc441088f10a9609a404485b30b622e24332876d1b0a358c2e988ed1606246e0498a8c8edb152c9a982790ed9245ebc38899115e3b5448b872b1dc1245e2da85b10a6d203e20988ac8feb137ca7d46cb8a66051c260880f0d96) (q (ReplayFast.packedGroup 6 0xc7c497816f0d121a54043416581d607ec032816501d1091e075816500d21e04a1e416581d62ecc12380690a0e0abc3c3878d0b322ecc2438a392a564794682851302c9091e3c6880b06c64e3a0fdc1fb06c6091c9c7424b9a9a06bc0b8819112b1091e0fd8363013107ee0fd811d1abe061c4ac80ea83f707ec1b18247271d07ee3cc81591212091c0fd811d01d608145d9813f271e2954126856f013a24bc05e9207018a122c8928be32119091e3f1878108ee1a8a0fdc22101d5072e07a849683630a2c12d4165851620bc3c840eb81d60576793930d0d59051e0828037112104265aa892b10a2515401b849681d70d8c3c080eb0e4e03d4077892f06c61ee43de8103132903ae0a3856f247e0d8c50587b92df61e640d794670f0224ac08b8da70636057404e833f10aa018c01681650c3209dc075828b018503ae495810905aa03ac0614165822e21540d7833f183a22ec8fe94110be217b47888543068a0904751415d835e519c78d8cad04fe0bbc2828260828f0d8c3dc81af28ce0f340c38f1b2ade09fc13d9411007617bc4d5875081d724ac1188603048218c2065c105092d029e1ea8d552b8100ae1e283c28037078c96e400f8fce1bc44958f14801b006c0078ed50c26006c006802b1dfe24dc0658ed48037006c006802b001e029c75e861300864eec61883cb09ca072a053c01b0056003c053895701d600dcb8982050492051c44287fb104a057470c8f7b1b363a847708e8b06fe1cc4188415d840a00d4a6a8ee0828f255c015892b006e09544bd87f30176252c24340eb814e0f8c4ab40a7803600ac00786130086032c07583cb2ef22d8c49f401b801a00ac00780a7003637a46f6861301970f7c9dd40a78232032c015892b014e051c0a888051325051e01593e3014f00ac007807500f601dc72c870326d2586c0a395df04aa3b3c0538e76828f16dc2d985b50b62156c69e8a811ae6547c6ba82c119e1032e006815d001d0036065800d0056003c76789571dc23b541e895eb10f221cc412888304aa051c27093e508b237a476183f51cbe31d478982451c32394c132414781963b6c0658ed51dc20f44af58873110600ac12a800d1d9e24ac3f981471bd205944d6414781963b5477083d12bd621d445885b50b62134429a40cb819603ae0078613277600aa065c02b0086003c00683e51b8e24fa006c00f001a032c309969d126d032e76a800d8056003c00684c10986131c0a3938b02823b6a006c5b50b62003444c88af01d6032c29a40eb801e184cb4e800f0c26003444c887100564eec1e595eb12a5003601585b70b6616d4bb5849f093a00342f383b510ea22c440483d101d5051e015800f05da37a2053d391014d023e4db87af028d00ae015800f0c263aa404741478f5a15c2015c02b048e3b9c015808f118a255c1e581431d7a3b841e88ed4828710cc02a825281970f44770408f811e3b9c015808f01960b340a381b1028607ec125847f04ae3b542d985b104d2165c2d08d890cca3612134c02b011e032c16681470362050c0fd824b08fe095c46285b30b6209a46b08d690b32447a134c02b011e032c6f482cd028e06c40a181fb04ae003c13484c70b463b3c3c782cf1959092e0fd802b0196051c04782cd0362050c6f485b10b6e16cc6a38ee70836231476d854b0b2e3b3c69b84c71da907ee01580cb028e023c16681b1028616dc2d983fd09062ecc77383791a9219946a541439bd207ec1fe84830b6e16cc0a18ae715d63b9c20d86651db616445774143801e16dc0a2814301263b6c7508a6f0f1e210c53941fb801e16dc2d985b103f6351c574814502863b6c750878f0b5a3b5425397791d9d07ee2d88abd08fe003c2d881450286024c76d8ea115221e3c4218a9483630b340a3802b0b6a16c40d881fb0b6e16d423e8ae5012629a20d8c2cd011e051c2db85b30b6a06c4125847d0b2634f2125c5b30b6a16c46b98a710b3211fc6bf88431af506c6166808f028e032c125817708fa06c44ba817086f3164c09881b102e10b36047802b048e0b34065808f1bd200ac1bc8ed5078e16cc1ee809315b609a456b43dd8b6629741348a58878f16cc2c78adb012629721bcc2cd005616c456e809314bd0b36065808f1bd200ac2d985b104ae02ec69185971a223b54134c4c71d9e152c1664257811e095a125c5b50b6229c423f8d7b15060b04679408f811e051a0e5d7791df1051e065802b12ae072c015814712a1072e00d89372ef224fc07d89410826250a0a3c41b1285032e00781470056092c13480cb0b6e16cc2d88d091a16164c56a809314ad032e00780cb039610cc166c8c51dcd09a6015800f0196072c12bc02b048f091c76d424b80560f8c065424788363b9a0e5c3df07a9032e00780cb02bb4e2c75e4147a716255a065c0cb1dce3b84af5886f11c221e4412861f0c0e051c70c82690396085cbae41479dc2003c576820a81974e2c00740a78d7e032c252402b805636ba047cfc5001d00ae00786132d3a2512007c0a7001e5594047802b1ba6003c0538147098205746df84df1b8a37242078db7026a36cc46e8dce82bb023c015815d1b3a051c6e985b3048e1b9c6d04247801e091c329415d811e00ac6e9800f028e05746df86b30496130427697871b8a372444b877111f21b846e7424b801e5c04123c00f07ca) (ReplayFast.packedGroup 6 0x5a437b86130c2a051c00b81591e0e1cbc0a2945b0319051625d814520362eaa0a2c9211ff24b74848814515721cec55641478d9257e43c780dd02d21bdc25d93b30c2617bc0b180a705ee0bc41af96ad05be008c0ac8121036606340a3416982ba1e3c36486ff02d203740ac824908aa3f8a0b1c17502c61b24974417582ba056406e86c92bf21e3c0ba86f709764ecc0b182df00463aac48841758d92070c4c780b282d30d7cb568b1481bb1c840538e3d279650543c786c901ba05a425e96eb297905a6364878b0f0a38f43138721014e070c37b89291e310576364815d05be0064309878f0f1606c40b485d708fa0e720b4c1b10d92057416d8175014e184c3c5878517161bfc0e188db05be0084011801902d211440ff905703122c9a0b4c1b10d92057416d8175014e0bd4309878b0f0a236c0b482df0032056410781fb270609b42e281b8841f06c4364815d05b605d405382f50f161e145c59415279605a4a9583ee83ff0f8478241fb844654ac39341b18f161b240ae82db0f0a184c0ba80a70e3e0bd45c586ff11b650549e5816905be035401096ad02b2005c1e4838d0242122c536818906ca0ad40d881dd04da01a461981b9a636493c8c091bb263a07a480541b184461c9a0ceccf319a633da0bac6130d92057416f801902d2070c494839d131e1e2c34582db01aa047c03488b482d31b240ae82df0c261e2c0e1898700321aa41ce415d82ba1b2430981c3130e1e6a0aec15d003230c40b180a70d9257e43c7815d01ba4ecc168802300320d7c193861302b2005c0e186f32d3a33541ce81690eca2dd41db826282d34e4c60a87230bee10142238a6d198210b49919301082640320b1c35f05d105767e286c905ba184c3c586c903861a9c1af83270c2605743648985174105761af82f505d2029a0acc01702b20d7c05241598d92005c8e141558f8a07fa0a3c405163501664958986804b0a04012898e802f016400b815c820759343cb400d801a0dca079c00d0f55029e3c587850b75021e228820e80b3029c00b8059022e06bc1234059814e01640ab80870f0a1e2c00b9685035e24ac0798147105639640818e3b0889040e0818374828f01d403280a280b3029c02c815101de06bc09481130fad016602c80eb90a251544ac40a780b2092c0758153010e03bc02c81af125601a4053880111d62442075c0f500b201840ba4059835e021c4958bb30b421e243c1805901d603bc9c5815501e616ec4548069090a1e4c4758e471fe503ce00b82e881d70164043878f00b7061c6af895880b3005c0d7805900ca045c1274059806e005c0439685002e028c03a8f41028e021c3c18789088a52341ac401792562ecc09f824506c615bc00b805900b60194111805300d21934729827f1832123c6f5803f005a031489280e32119016e02c836300b63d14075879b01e61c9a02dc05906c609fc04e801702d203a202cc0872b5a005c1b180610371005e04381fb0b42016430a80170762016400b81d1043607ec04387890ade2ecc36386c90dd61f34059838510fa141c7f986df125e27f200bc059010e18540fd87830f1216841b1892b280656acbc9801704f6357c02d82370dfe553ca5b87cd196e307a02dc789125617e4265836f0a71016604381fb0f061e242d0859906c624ac13f8c19013a05a40ac805b02c601642f685f70bf20dbc3938bff033a2d444bd954f0e3a39d202cc16303f60d8c13b80870f0608dc02c948d1a0101661b1827f03f6306404e8163125625ec42a805b011609dc043878906061b5c5d98727166222a41c786a513c6337c18d91cb08a22cd40d587c300b2465c6e8854882c70d8c13b808703f61e0c3c485a10ac60c0c36b8bb30362058c11b80b30f3616ec50e91eb188a1c148d98e891216234c2e4948108dd08de32d8aa082c706c41b18c19125609fc04e81fb02b2058c3be802d04ee021c3c185a10bda17dc2fc8243196e0b44799954f0b12267414d41b183f615bca468bb300b654ac536848b010e0d8c13b82310f062ffc5a58c19125609fc04e815902c61df401681690f1216842cc81b1032e0a3c2dd88db01be2164287832303ca0f9c1e792c90a5a31f20d8c92b0efa00b414b899b0f3e3afa02dc1fb06c609fc0b1809d04ee306404387830f12168449584cb00b63c44118828b051a2ffc0d887570b7607bc2dc41fb810e07ec11b80eb86c609fc04e856f01d624ac649897b10a208ee0298496846f185410d96052f2619220fdc3631e8a1e6c079872702cb045c08e812390a22562079c3631e8a1e6c2b7892b17662d2c149952b052e4d8442880f30b7a122c5368d1f0ada4b2a075c09b20ba244204cc5a1296d021e04c83630f02021c52a4099810e02645d0408781d6021c0b2812303f6092c07780f5189224bc0f8881883f70594b99812282cb06bc04380eb06c601942ac951b063d048e04381fb01d624ac6d4812305264e9c0f88d26824703ac0fd808702ca1e640d7943f1a3e094c4d2824b0bde17fca0c81231bea12fc11193710f3d048e07581fb010e05943cc8253049606bc4d2823b046e048c6b882b6846f24ac0218ed082cb06bc043892b025e22ec1b0823702ca05cc734899284a7054c07780f5125e1eca123c065049d05963b08502810f091c64f938f0b3203ac0d7806502ca05a40aa80ef0252))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec41778cab002e2afc0348a3703520bdc62a82ff03c20b1c17582fb108e21143448a3910a621844b3822518c25084092832507050b1e0f98c7305ee31545d8892b058e28e4118830706460bbc65589b506b50b1e17b8c5517620b1c639830704c20c8a17fca372a56321c17f8307064609840348ca30e9631fa17fd52b00d20bee51b8c8709fe31fc81d845f074a122491d42f797620bd60f7912b2a4a5294a3687bf045a0a5c42d8a76858f28dc6518c87015e0b1c655801718e62afc3ef8736858f29b46518a3705de0c8c0348c7f091a14c492782c7157e31cca2c819518c20c1c11694a518a90bbe1778ca3017609846398abf06aa1dbc51b809305ea0db4052837b1fd90bd605e868929b228e46308225109d0bbe17782f5157d0bbe2e0824d271e0c6417742f5ae3a0c6451b82f705ea516463042f78b82093217acc7306aa160c3e98a371cae232c46680dd111623dc51c8c87015e0bdc3d38753085e32741f48a74858f0c0c6398a370176328c0d58017195629541778323060e31540f78d1b294a51b46618225045a0b1c2e8832118c10bbe49582ef0136027401f8ed085df31cc00b8cab021a31841a487550176328c3ef8a3703560bbc46688f705ea0bde873877a85eb02ec65185630af6092c07b8c9085df02ec65187d10b9e158c2bd8ac119210bb63f086ce85bf09fc134402b887600aa16ec45318b90b56076934285a327c425689bc857f57642f695e682c7279451e81628087010c1f840df91ce25a2026c04d0c4a081c25940198032037c36f8e9306d10ad601b803b04fd083e10a860b0c69073e5d48baf16322ed20b1c9f514a60c1452240b1903219da008c0111f8a058a008c3e504d61b5c10781cf0162194c09a89550021073e36b82b481631b5c10783e504d6559426f86532d3a000c4aa8605016200d40e787331fb2496c20992448163444c88384131f590046b4e83e50006559426f86050ca602c488591052222004488940b187ca00d40e782bf103a1ccc9cb923d24b21cac05842b5841e55940b184f70e8e5a7400185f52aca13041f28653007a2b04168897b28c6048424384d903120b5415a844f040a3f1a16ac3e509b2123c454969d000617bcab2803d026a10144b984af13560672168d56509820f94329895504d6102410282b5026a021413c8aad17d62b34168825707a2490215ac2b505a249a47ef841124950b4613580352432208c410881d283a23c49cb80e7159a1cacb2885e30d321b6215ad10f1f5a1044883420f807a0f940b193bb29be17d43a38003041e01ec191872b01da55da0b1c26b056a49ac9388163244a1e641dd85c524de445410a8ec101d62d320b1d271056a49ac01e840f249a5594b4e85ef0bea2f949eb926500f65e0c0b1843f086e110c4bd81af106653e215ac3e504d6194c88a926f0c16559426084df24ba032415f95be851b1a649b7426b856a418c16a826b181212aa135d073056a09ac83490632aca0a3483884df05a23e5216ac2d520c5050e1f18142856b0ad47ca906f083641ca15ad06320de0ad4833840f20e50ad61359069056a188c93242b584d641a409a906520e241bc16a959d095641cc3b882d10aaa41b43a383d10e5634c4003867305690b5613583e520d109ae83882d51f2a418c228907308161054833906f01f6577c83584ab20da1d1c13542d5883241ca168d06b0dae41cc1679065002241b2167d69d0bda55941f283d72bce13cc27b42cd870a39aa0fbc92b0bda17dc0fb428da0e25a7430984ab051a41b215bc06904d10ad62478deb20d10a3620984190836419c831906920de03ec09a906b00224192135c72b20d20f4c34b801120ca1a941f08d2e84d3092475842658fbe1f444cf42638f061e242dd426189f6563a12dc1851949095e39580350c2257ec41085e711e2594212ac045036e005c07e41c78426071a129c92b020e50b40908055081226b2128c689233d093e0c1883a82c757bc0288162848f11ec3638cb2846f1f9c35195990c0208dc04e809b0fce1a8c33e972d1256091c5518063022e125a123c7e701760e3a11bd5a32b32241c63a421b890e102405d87f2841f18cc3f941ff8f6e1c5446441fb809e113a0f8c08d05f5070e25886fa833b15140e185250a62067454382a91875077e1b48ff706d9070e0e185291885070e0ce8a83055230da0dcc78f0a7906c6124904d211207ac8224149849209fc0bb814882f705ec53e4175802e02920b4cc4b2dca11d46294163809e20aa0aec4371545051e0f889a0828b28e42a240dd94aa08b49c740d592522a8a053c0a705d21e2c35180a71e4e01a406e40a78d920d7c16f80d500461e3c16d96ad0f161e140e181451716029c46d86ff1b560bd430a81590a12235409041458d920d7c16f80d500460b6c3df81450bde18540ac82790a123664135811f05fd0516364835f05b6395437f40dd8f161e1406e86f1028a2e2c0a3815d02c6056413c4163828a1b8c06e415d81ba051437180dd0de21b240a2871706be0b7c00c80d51f0e4e520a3c6c9064e3bac011872c828b0374378878f0f0a1aec36482dd00320e7cae9835f03be2274193936902b23f8c22d82511759037606e86c90f1e051437f815d19d1051606e86c905ba008c3c791bf0bde184c0ac8f6481bb1e3c3c580dd02c6029c17882f705ea) (ReplayFast.packedGroup 6 0x91e07f80df04ba091cb5d824f054e16ec3f482cf07ca123a167c7e9049e37dc1db8a6c854f037c12e87af054e20f41678df7062e1c4c628824f049a554c0c482db852e2952167c3e506f10a9e06f824f09be0a9c1f282b1aeb2123a153c0df09be4f646fb824f0499091e14d873d09ca3b945c6875f048e0cda12ec0df005e371c9e7424f81be568c33c85fd125600bc9e7861304b907fe7df8031207d059681c80311f71052681e80311f7903e67d98031206503c601a80331f423e447cf8f931f462f347cd40dfa0b63ec401890308107020c0d040a384922eaa043c7db0e6d010e49580f9132203c406f401f8fc2531c0ff90eb2e99002e1bd816509d613c400581770c26010c61c82df04fe09241028aad02925764b4e832507c21054051400b82ca184c01e839d0016271c1bd816509d6139400f803d0f760f945aa80a50d4a3814731956304922f7c5fb958d17e5002e1bd816509e2002c0218c39003e091412783e507c214f47029563010d093e1528164810f021c947911725264a0c828861c840314041004165808604740218c39003e0dec260824f07ca1a94702816514da558c29e82491419093e0218c39003e0dec260824f054e1a940b29563049214f416e42a7849e0dec0218c39003e12241738eaf0a7a0ba2127c0431872007c1bd84c1010e121c0b2c00b1c0a445c94b9293246200d4124820f0bce56da021c0430e8e184cb4e837b003e010c3a384eb27b205945fc8a6c82cb010c1bd801f0e8e13940b283e115850596947837b00861d1c278800b2526139494692950e4a13040b2928315da0f4430f94352f2a082a051d2a52546446c948928515ea3fa2021c37b014613c402140a3849e0f84051424f807a0a9c034824e854f0e74309839e849f093c005837b07960f941938345073e139427581772e9e0f9400f803d0f7629b44b680630f2e3b14153424f8016007c1bd824f07960f941938345073e13acba78086854f2c04185921e849f56741cf4165a5064a4c94783d10689028e152839e80930c9c329401f803e0f9435283e100d2556c393401fabb2184c00f811d073d010e79b8322803f010caec86130ca60e7c08f8117003e1024473821f04fa199c6cf401fabb2184c329839f003e0dec27b80430bde028c3dd83c700920dac13f8d9e8093047c01e8437054e101448480610885010e00f95d90c2617bc127837b0f7600fc1cf84f7023e045c3eb863b078e21440c18a9a803f010caec86130ca60dec276803d073e002c05181cd003e17bc127811f022e1dd40fd806b06b6092402495c325563fbc209928a8093446495089032531010eaec86130ca60dec276803d073e002c05181cd049e13043dd849b059e07ec279836b089e0a74035851d13a631d40508205018a0914250819d0376446200fd5d9254e17bc12780a306f6010c00f81fb080a060cbc18feb0092106c9514049abb2184c329837b09da0734024800a8087576430992a90ca644741bd803d00d6081402184ed039a002c94f84d52535010e158839f02ca010a158d2a3254e106c7f5424f81465a74344867d014610e43d887bf06f600f42f886130c2e093c035802109b225cca2d859d0cae599c25f84ed2bde002c87c8049a53e4a9c7f5911d25360124954424f8c260ac2051c37b076a0eec05186890f621efc01e839f056201ac4838601049e3ba2158d3cf0165028e1da977106f657642f786a505620f2401e87bb057e4f2c02a802d2bb217c432980a301421b7c13b80dd05b50f26223926503065e0a158d5d90bde5dc43dd84df09ce0f1c22382b12f050f1e01e80551bbe0afa1ddd59d076b194c1bd95d90c261a941da84ed09be002c1dd83c7252a4a3c7f29297222e012494643c784fe092423343bbabb2184c1bd83b5073e137c35285ed2ae6045c3d785192bce0edeaad8a54876b0ed41db92a508323fa21dbc415082e3fb21dad29513164a421d8c06106410c9687a8324875b32fc28f8cba86f70dec01e8c31073d0d1694783452526445c94183ad006a5a321bdc3b1187253ec1f2804306f50ec61d88317007a0ed4029811d18a219dc2f6934e876b30e47b094fb07ca3814352806916910ec6a7d83e500d20ec44998d00876300f461894fb07ca0c8c91886a504990eb69499117042e486a1cfcf3716450e0e18c8fc686f73814352824904fe2ec21bcc31916ad07ee02a81fa86e71eec6d180371da10d8658b8a76868b486c3989292814f1b240538700864f01a40ee425581a61b1c12a4325a7161de2190c8eb13210c460828f32860f29dc87d42ff80c6019c74942fb94c634bc1608cda85df000c91583d32465075637e974109550356495898f01a906fe0df8053052a087405bc011007e25541f281d5007a0e6c1ea8747072e000c4a48119132221ec47582791cc602dc177848f2a722f4a177ce4f06a20db48728fd4816f55dc925926924b614fc5fa4003800648bcb4e86a5016e000c917969d007a5274927956324c610642058fdb2c86491a05bc003016e5a7491740b7a49e37ac536922f1256000c01e949d07c20bbc17f8449075a02dc17d962e85ff00f4495964300f618ca17dc92b0c650bbe7ed82ef249d0bdeac7935885df106493142c78c5e531a0c9c193218506c684590970c9e06c2047c58f011d04961778cab0fc2049441f8c96824b)) (q (ReplayFast.packedGroup 6 0x24ac3ac89250475057e0b5815f04f624bc3a8412982d20d74094803f04f504a60b4812f01de06bc1198128839754dc9a5416984d2051e08e816903960d6c07a80ef2b320c7cb3a971f0226051a0e5c169021a03dc05d892b002e0d6c01895992d5a089ca4196ed00d2568cb3a81d303fa018408995c1066a264c0e585452bce391c1e7417b98e60d2463040f391ee03ca0b4c0f7002e03bc07a80bb035e24ac0348061022600fc4c988191342239c03f89d302d2367c49589a9022609d40b5895b122105a608980e102d20f14248854504d6000c14682a118160a94298817a854b0aa453c42a18a5e14ac621428d9f5633f2135d6e5189a314c123852b04d60aa4ac388cf114631dcba0857b09b505a60c6800302d25b9412382a90541051e4958146850b55dc579800284d71f7c67f4257802a150212ac0e11b1d08ae1f082be84531bcc176421789c60e220e0c191038100a6014870c83fb13a412a41f7862607da0f5c9e7091d076e3dd81da838f1d1c94041bd837a237a0c4c1890e8507161e58706838306141984193838221ea04bd74b141e025c4ee41458afe51fa05bc7eb2aca0a54028946309da516a03cc2a50e8d01d61b3801706c901ce332859e80db5e0c03687f300ee01d401b890900e649b2036c0b7079601b4305806f040a071405287f3007e091403c807500ee242413590df05de595c40d922923324e7c47e828122be088c8c995f3058e37ec7828fd7091e1e6c50a40b78fe601dc03a89090fe601d403c806d00de3fec03480b7294e151205bc145091101b60c9806d016e1fcc03a807703d61fcc03b80751212071c052803f03fa09aa0e3c06f040a0f8415f86012b3a00fc6fd8003002209ac35282571bd649520c9c06d0c1601bc102803701120f2cace839b098202943f9803f048a01e403a80771212004413580032cae0f441e9881b1046208491d925524f2466c9cf941d116623c415f942701ce178c27f82890a6d02de05b8601007e000c00883d324a502de05b83e12b3a01bc1028601007e000c938825704d502de036860b00de08140e2892b2bde1804001924107a2187c05b9253050a58a4213849880db01b43f9807500ee2424925406d80de01b41f082bf2b3a1fcc01f807500ee24246fd835b0022490c7f086a52aa101b601b83ed014a091403787f300da01d403b8193038e07ae01f89090021071e1029243236e4bc410f865103d645fa0c9c7f300ee01d412289090d2e01bc102800324720f4c9b7803f04d501be05287f32f061804122807508120f2c0d883e51f8e11240c98035038e01bc10b924b2472490c10a960e842f3f1c12281c503fa494c9208ca11d724dba0fec245042a4dac205936f247501be037926c838f5e0c3f9807500ee10240d883e51f8e07f410981c683fb064c05297830c021fcc03c807500ee10241e581b107ca07f47e38245053200d44b282170e62206cb4695fb273e46d4978861b1c9623f414094ce83fb3f1c122800303fa4c6c98e92f9042e0a320fec1c7042e01bc99e41c788920b4449981b32b1e396475c8b52832706c43f9840907ca01d403b87b32f06064c85c909f081642920c9c7f3081206c401b860100ee01d43d983e5038e0e4c1358fc72f06112403c892b03261d1cacc84f927de563c7bf90f514da2aec853419386461cc40c941c784d630c43b484aa83630294b1797830c021fcc03b80750f6606c403c806d048a57bc91a91b1212e50ec1208213038e4adc40d882103d64e7c4269177045608a40fe831d05020b8c08282fd061e5a2c57941c989c2396a0d8c6010fe606c4204807500ee1ecc16741b1814a1fcc03a807900da0914bc195ef0c1e00dc01f8a210796090410981c91036208440e939f109a4e5c0d8807304261a642f0936f0e624ac20d8d1a9048241340d8822903fa0b8c18682a913c50b3e1e580a5048a5e0c01b826b048201cc10a869926de489a153c9e11ff1093e3168c72848f3014b73832283ff06940d489ce82cb1424aa38ce0829315eca5a40fba5c2425c26992ee81f309e413440f1802e1bcc07e40df8fce547c1c7408393a600b404193a481af4f3c3408685072900c62f685f90e263972017c44108950006000824e801309ac1d580351f59000606f80f1005e1d1c309824702920f8407c861f07ca37dc49583cb00021c940ff81650c0e1a5c20584e50d8e18fc41b88e110de00241d9842509fe191c25d80d70d860a9c07d903500623ed2153d3d913b20eb4087806908c221045f5830528d1091e123802f81e2037c0178ccd0e8d091e078803504d600cc06f8001005e1c941e583e11f361d1c7d1861f042e182c32288e110de0ecc2808dc71f3d03c606f80010e4a091c07883cb07ca0f846fb824f054e05940198f9f1f463e6c7d28ee30a020b3a0b2c001029205940ff80f90a02181c167c6970c3e169c1d942a7849e091c06f80f107c20f946fb8725006a00c40a4816503fe03e47718501098e1a5c1d7424f9f4200d47dd40f181e20a9c127848881e30a9c06f94fb2d3a1bd4017892b06f2274c1538247049e037c18b84c109ee5a7424785ed0be217543a0859b0a7631445548cf501e203e40a4816503fe3eec1e885010a150a9e123824f01be00bc6fb839b05ee0a9c27593cf06325c0a153cccd09ed091e06f8383048d09761a8836d0015) (q (ReplayFast.packedGroup 6 0x1a9413f804a82cf4e2c3a3401f803e4e2c08e81c6819b046c18b8a42812f4c6499090a723fe031c0b584c1098e1fbc98a408d89820a12026c34b17865bec0cc40358d4a083200fc6a51b06013452a801f1fe60b44100821f0599007e52a8035259a01347fa8097011a0f2c455903b04020a0491582511a36033489282232e6e01540f9828b06fe49dc00f82d1006a22ac02a822d207624ac71f8368803f007c31640cd85a209b40664097a59a181c967408d84020b4404b9125044248ac066826d259e46ac0f4808c819b03349154097840a0a049f49737103a4e5c2fd86430bc245bc30d872503de314491580691969013652a92cd006a0b449678d830c0e0134100816704de08b4138912524ee36b40628205023a423404b95b882cf0b44100804d06064b3c110816704ed01361688d832456013413980cda6c649da026d2cd24560864168803514aa360c5a48281224a01348468965103e20e4161837f24ee09c403488aa809b00e489292cd2456086452a80351256092449a881b273e0134680822300aa07cc73289ad259203340678731064620b49fd87b282cf087c1688271235644949668607040a09248b786e51036595c0368167211908061208035806a0f3c1f38544806b00d41008221006a0804aad96a70bda0f9c0e284a28403080473c922b04324b32100d2af050200d41e792cd0c3e081410e916f176e4e14470820b259d023610e916e806b4abc4958249224a023401a820500c24b3429383cf042648ac117908d0b7e26b496492c70e620802117d2cd0492360c9b7421384924b3408e8d8326de4232026c28105a20924117807b235623f495c40358d4a449401a922b042639ca01ad125259e183c14092af04920474846803505ae01348b742d7811a0f9c9bd408daab60234168d2cf259a1a9402542cf9ee62344a0942c785221c9a162c7950d7a295215fd03109a644c2152c3690f2a3cea107c369041d0a86116876a844f12246704209823200e408e892b11d610dc40641cb947e024c5638aca81e3047401c811902262d5ca4b87c1032201ac02980ef09520824078874704d20d7c15081cb044d0a86727806b00a6525c1af813d13ee0a82078ce4f09d21bbc07885171d2e20a400182a18116223a104c11916ae03bc2548e4f007201ac0299497023a0a843cc83d52936123c6f583cf04122cf2150c4ef09da123c6f5874724f20f3c17d413d96ae1f04204813c851b4b2496884d321190a1e22b8276850b1fbc1084283933a1d7213acb09092a14c42948ab084d729b49eb8fe68477505466f423383660df2107c795001507563b781d480b703bc02d42078b565d620f8c5df099902c603180670161021603e8085089d07b60c8950a83cf50343da80fd01a600aa0d2c053048237820c9c0ef049505bea958293052212343d891f282cb16b41908d40826b1f9c1c7410f8922350a05ac0fb29b202e453b80b5132103ee34189b90d0e0e52072c0ef021d03069ed81a50ad6079a04fd4d90e4d025e09f8be2811b3bec13c405f81de0fca028c907013d012e34c8249176100cea52822f03e1009e0289349004e18dc9a083d125fe4bbc7e3835b0645009e025902726924d0402883d125fe0f4c99592ef026a4c447e3835b22be015401e826b0476009c01982850446464cba481071296025c049841104f253ec58693470326518c3cd84b880674d041e892ff25de01547e383d3265624ac13591510096409c01982490476087c08e8117023e0c4c8c784ab0c42083c29787a100be227401589090bd2224a013c04b204e4d249a0805107a24bfc1e9932b25de04d4988915f00aa3f1c01e826b22a24fa440f8839042a092411d82c508220a041ce87a329f64d1c2f284c109da137c21d84ab23ae50b414382230f5e017c08f802680a3012c813823b00a24cac35296f901822982028c26b22a2012c813934927d220749cb821504760144310861f231e4bfc8c99749048210ec10f82850e8e298c2f080930582041c4ac8aca80a309ac8a8804b204e4d249f4881d272e08540b78033049208ec8978643050a1a345b7811f022e317413c88e7043e1514a95808d091a02ec0b28356809708cc1359151047603949bd918f040e00dc035804f00a2012c12092ff0492047c08e84ab01f60a1c02f816f006a081c31282490966595c1408283103647249c281ed111103964958037049209ac8a8823b040a018413a811d022e047c25587d702de00d4b2b802d10460314a0e80fb01ca4bbc09f863a81f71304a6f80fa84eb0d6c142832284d708cc7e596a6847708ec8a8806903ba4bba11dc26b24e20474255803507964d2497783e107ca4bfc11d932a84d70c0c119423b8c3e30fa119c285164505be307967882d7182c4bb4169989200a481d4005800a408a039c1a3012601ca0afcfe30caa006a0a9c0ef2a21054605d8c70828f24ac4bd80631546125a094c0ef0b4902fe07780be821315bc16b40f781de04240bb40f58156197c6af40ef81de03dc0b4827702ce09e2077c0f702d203bc07a81af025205bc0a8815304fd04a60a380c281ef04a40b4814701de03dc07a80bb035e4e5401f949b0bda17bc08e816b02be04143ac81070e8e022c21582279052000a0b5c129028e40b408e816b28da526c01f81dd18421d1c414416b81ea051c9ca85ed01de) (ReplayFast.packedGroup 6 0xb54527830f109a1fec41088e5120224d43208ccb2295032e0ef93de80ef01dc0408278810b0414052836d010a04e409b85a90d6a002c4884085814a1ecc50a80d68013002403480c7002b02dc0048069002a02140dd86a5125609245d296b900ca018403480ef129610ec2198101020e25ec8ed94c701d249841368222810b002403480b72d720054004806500c201a40d780ef016e24ac33e80c701ca1a943cd8a7702423b4406680e9026a032c227825f0bbe02141fc83430ac6314cb72824707520cbc0d585c5033a0aa496f843d2c3e54c2072c015001201a412481af01de031ca598ba4802b1a94072800900c203bc4958065002a159c008814326c9039600480ef00d2004408d4015801203bc032892b25b2002403480c70492018405b800301ca2f4a004c1af001203bc090825f04d1002635281bd01de00440868009081206f4077892b01f2005476840f9944201ac9b2803b1c2203e2086c0b700125ae40638409037a06bc029937b246e4d9489e843710ba04c421887030401002608686290012018c4958067135206bc0778a770742048472c87592b4e4dd46da86a507ca1a8c2fb87e3205638ecb9f8ca6821b24ac0de80030012043405b808b1855002603183cb037a03bc39287e72caa1d3c4be8c2707ca08dc004808b22b6440c91982490ffd06f679c81af01de52cc41441bb835e03bca59410d81de018c0864197aa565ae20c9c4fd1b1e3132088c0b72d7219f4352892b00c2044401f8209089e24441b094fa822322a44b98065016e5ae433e892b14ee113c09a8193073604420c9c0b72d7219f453b844f1256019409a9783115225cc08886532bb209e430980852c5613dc25784cc826b064c14e8ed0822302dcb5c867d0f36031cbc18bef1fc600741e882752565032605b96b90cfa0a743f9803f006e24ac76840c7826a02de49987eb018e02dca4984830ca61a8c11181b3238e55f41cb8120818f1fac06388a90d46595462040c7890602ec0638481043603243f588a90d465954314934b003a04440b1418980ca06cc030880c8193120c3f586a322be046a063c483036612045598af70c56094a053c82921bd012e18187312caa0c8a01ad4b70379007e805804b2026007c395900e803f404400f8f9d0096404c01a81971f6e1844411941d2016134c6c680c71f9a039c09f882111e222cc39990091fea178c3b78771201a137c25d84ff2c8214da025cff500923edc7fa801f1f3a012c05384c109ca40240648188814f3fd4309801f1f3a402c0538fcd018e062426384d12012403436385c680974044025900e832f01247fa4189806a09240dd417daa4a524a0b3c0ef02f9046e86f801c822b01a400e4111953e024c153410d94ee2452072c92b014a062448a40d78d3a47c206ad4ff02220b949e540cd8df2245205cca3b146a15a451940978d921bac7ad4079879e0f9c00e404783a201e4034826900f2059c01e8063029250bc4958121020e04043a386471d8a01a414a8a771f8e5664226804901ca011cbac824514da0e0404b9138808f035402380ef07e602e406a84f10e8d02e606a80d101de011c0a4975912560c5c9b991bf01fa0b642ff80b90916274c06b811b03d604dc20240b981aa011c06880ef01fa0c640ee831702925d6449580b9019a007c58b8a6c81730454077887726e617fc06882d9021a239c0e08329023602e47fb96c8821b09f413440d58596065c30986c903aa0c64ae790fb2ba6008c08680d505361d841958333050e09720eac1970d920c4409041978e8e0b2c0cb8149237e227427b82112d765c5c0ea810d06a50756648831906060524bac8565179e00d426441978292065c16581d50e8e0c6444e84f7042217ca0eac2cb21f5065e0ea831914ed05260cb95a3029107560c883e5007a1f020a4c14903a30c646804197a1ea4f3a0a4d0f50e8d007658e814909462c742a2867f029209a450f8a210f360d5c2a2801d163a0524134867f143e288413c823d007a0c0cb9682e7056a0d0c3528451048222a44b9819714a20a2c118879b0416045c204811d03f220bc1c381d50dfa09520cbc88f1e8d007658e8545029209a449581d1276a507c0cb80b9044a08b4106808b003a27a2106c545291a2c72105cb1d02922dcc66e82bb14c907e641784311ec9074658e814903f22d5c0e841f9963a53742a241d18a8a2c74b96814904d2082c0fc8b4f0006074444782bb0d8107469ba81d083f32c740a482690d4a114433f879b2e5a24ac5b281f9007200ec1708a77294e536412082251c7a2b1415d86c10a8d082e35284510cfe1e6cb96892b16b6291c66d8cdd19ae082c6578b6503f200e41708a7715965364a2c8cc484170b8c18493750006334c0e8c8a912e500ce0e881d303de00ca0a4c0a30a8a5cb4352814f0292325424341498a8a5cb40a78c7d0a8a19fc3cd972d1152593435284511896177c0a48c0d04162adc1098c67032a2b64a5c4149989624ac48e8a2b029208341098b1918cd084e66e8d31170e52e20a4c91d1896052466e8d311a2e14b4a5c420d805213320a4cc4b041a34540a48cda841b1e9463c420ba9b208b40c88197115653a2100c18d000507a60f482151aa64b7a0f9c45105ed07a615f912882170ffc20085ef23cd0086010810b0789066607692ea82d724bc4d481a08097)))) (q (q (ReplayFast.packedGroup 6 0x2a4c5478ceb0afe28020b2c6a502a905661c88a2682ab3404300801702aa0c6405d87ec82ab0c64300938f04e2005c0aa86fd02b2375451c8a5482b318049c7816d02c2177430080170dfa026c04e827102ae05b407780431056295474a8a39125e09ac30981c282ab18049c7809b04e2005c0ab816d02c229541918a3921e205542ee8fd112be323c56984af04ae03920aac5db091501ee03d87671d2a4f5a09cc46b08d228da018c92b006104de49592c4806724ac01941359256062208dc92b02d50466495828281f724ac07d411192561332086c92b03e1041e4958164816b24ac05a410392560ec2041c92b010503f64958360803324ac00c40f992560bfa074c92b1225039649591da81b324ac1d040d59256125a066c92b06e9032e49585e8819324ac8c540a992564802053c92b2339027e4958b16812f24ac21f40859256110a02fc92b2e69013e49583bc809324ac4ce4045925624a2021c92b12f500c63f3836e805b205c848402b92561c4467a81b4804300c4010402380163cea010c50500760084015825b14ee00b401186152d4a01140218a54808b24ac646838512f630b42664043805a00ac011801b2d49008e016802b0a0a09240118a55016e22a4008934b12e60674001801b1749008e00e802d00c2008c015802114ee00ec2828e0105220a5c17487b901d208b410782a4805b008c015802114ee1414045803b0812075cad6839f06e6161456487810f72027a015c505004200ec1108d9b2d4e30e408f802d1eda2d5c2f887c1063638f40154023804600c601695990a0a008453b82972b32568c52a402d8a0a008401d82211b365a9c61c811f022e0de47b685f10f822ccc015c50d0a9e0bca011c03b0a0a008ca0782212d4e372c08f811704e62d5c2f891e90f820364393831b11520c02011c02114ee1414015802305b500ae00e8505002a22a49a5803080470ba41368505004229dc1488a54804300ec2828023008a00840358ef3009e09b4163402180920184011811d023200fc01d892b00be00ac44a8ff3042e23ac016880d088200841e1402b8056141402f811d0e8e47d40898061008a0464077803b03ce010c52a402b8226141408e805f1e0e01840228023023203bc01f803b125618540fe96751bf24da44558097112a079c0428989005633ec2474097963e13bc7218ddd285e033c04b405f803a0184011811d01de00fc01d8505079e017c053942f2b320d6c6fc936905260214488878f09de0da41d38f5a810b047408c892b0109017e0228023023a0464089803b0a0a24ac17c972905a6017c74b8b170911029e0308023079e029c124811d21be00ec28280a9019209b45d240c98daa074c5d240a9808a2952053c0450046047408c803f007614144958df9163e05bc488808591d6057440640458046047445496550a0a4d2c077801d006300c4620879b00360db2018cf6d03ba029a011c0450062008c3c080f103a61e646f1892b004600c4282803b008a1e04078806114160464089803f04f6239c4d68b6103a6021481d8a54810b1e0400e83cf0f32076c2e9848e808b00c4011801d023200ec28282e927265a8c3c08a0b0bda2e84a9589b1121e02a2018c023003a0474077803104d21d1c9c983511e6e3cec0088bfc8063008c08e8747073e1414045811d01de00ec2c281d300360b12011c01d01de00ec30a81fd2cea0f54011803101fa1c0453586c5241a37f4af382a48063526c030803f125600c2011d49b00c20f5401f892b004600c627783211221008eb3a803f04f6526cb3a8615023a24ac0118bcb00621bac3e489a728c2107c52a402381de00ec07e80cf00460114a4d83d50c2a0074282892b0716303c0bc80852bce54ac054c3cf044e1232015ce931dbe0d0414f802b20a50116022805e80df1f8c8e5890c800f01bc0348007002e57bc14a86a4800f02a40ba8017000e18040d88237064606e433740a98fc605d4a49827301521e6c3dc8615050d01be00b95ef1442193449589b3029d001e0818007046e0e2a003c0cb002e57bc066800702b208dc0644007806e0024052978300de5934139800722461f8c4958c310c26172a066c7e301961e14a4981548197593400340c99152337a04cc79701325192063c6130df50216a5b86fd288e090a03bc00b24f9006e008811112561a9405b84d90f365ae4b26801100ca018400485ad0b52032422186db12f600b44c8867b07ee48b403b8ba70ca6006a03bd3770037077c29e4011816e3b6406396b900221e6c00d94c70d4a54ac0ce822b016e5ae421980c71636000c0f1808918a65b947958246803702dcb5c801b08661a9200dc06500c2002405b892b003616b42d4844329ea1edca75401b816e5ae41df8011018e3b6403282491256006c329839b06c24e9403b81bf044501de1cd865311525bb4014831f1749006e05b96b9077e00440638ed900ca01840048fd712220294b17803f0406064ca118222802302dcb5c80c71db20924004892b020a05f440188151e0a08743cd86a5087610cc12c84cd010a01dc3d98a15003600447eb401b9db2200c3cd8009016e5ae43528433102a593410e892b087609642668249018e05f4782808500ee53ac9ef91d7257e13045808105142a035460c81f705c6032c35c87f90c0a033400d819f05a90336102868d2b3a) (q (ReplayFast.packedGroup 6 0x1cda012c507027e1d32009c01318ce009402c80990022026c03d80d880b3005c012801318ce018c6388059145231dc3e88011004f05b42b180ef01ca027408080f501a90096638801318ce016407781af161602fc1a180270ac601e463b87d112e2232c46688b711ee02340128c6b086231bc54c8e8f0cda31cc5d4816b1e3631a44968c58811b158c1a1877f0ef61d5462c835d0cda2ea2012c0bf004e01e463b80252e8101e60778a2906c62ea42d0878f18d602540848ff92002134c7cc402781de04a4211802680b328a4231847918d205ac639401380260024014404f8b2a517a024cc5919123012014cc711a024e3c52a8049079614c4553852b06461c546358319005203ec086404998e60f2c247957a808b1e6c018867f00bd00c600a802b80021d1a007c0011416369a000c001002a5662000c6f32b621f84007829b0ebe047439e8001016200c41bc875b005500c63af800101621bcc3f0804f066e00ae22d815e801f059400786f10de650bc0348045073201e415880018dd61bc40188001004b01a40b24001804a00043c1878f0de21f846048489009216ec14d871902ca011402c8a770056113c1fd813480b301840a08209139501163f086271e3233d4051402582ca01a400087830f1e1f8401285bb029233d479d8b1c804b1bac378804500021e3c0a481f324ed000637586f10002016401280450f7e1bcc062848b0119031637586f1000201643c787bf002e1cd409b8edc811b023418c8e5c80031bc43c187e10b761c6432587150e260a6c5c5878f01621bac37980170ede034406b80c50e92197411c8a8b05720524066879d080e0cf406396590e1635f400082a304ce501c47740d78de2031c00b81b90695034600b86f30de21e0c14d80c70fc22e2c026878f019a0cf429e834a819b06140c78191090a0482063c193282103165c585bb067608d438c40b18de6059481b81e480cf019c0a3402d94ee00b2013c027016102ce8f18a3481471bc408c409981de0ce2046c6a50e4d01f605d823280ef01fc0ae407581de097a032c1651721017e05980c280b70c64092405186aa1ac2026c0d1031500b603080cc804f04741a6402388da0512009c3cb001629541e5800b002a004c1898023271e045c4ac8191005a02ec0d7801700ca01843f685c3017a046c01387f5078900b6077824b00f6054a013c021035e576419785ed0be20a3c0b087230dbe16ec26f854c80470f2c0058013002a005c05d80ef022e25640308065091e0f3c0118473038a2bdc1e2902b051a295402f81e480470f2c05e8a1d188a14c46f592c880270f2c009401586320592009cd01001702ecb5c80230016056c4848021002a0cbc03e816d002e007408b801301de04fc05e80c32a12081403286a5022217bc74a894b018a5764304802d17c62482005c00b00270c640ab400b8016004c05d96b9022e00dc4a586a48027002c01180ef035e32b4ab7948f030e04c4096802102223f1c18d802704fe028c0778323002607a431e804d00ed009e0e4968b18be08fa005c0bb2d7219f40778051001632b46af81ed0c461132005c0510ca602ecb5c867d004603bc0d7813f000e0a749dd89c52bbe537c30282450982060c26f833f0222002c6eb8205018a34140cd802700b642e43b9849280b7039cadf941d228a44fc47f925080a302ecb5c867d01de04fc028831b003a016c14e8221022231d4729802d1242031412280e280a302ecb5c867d004603bc0d78051195a55bc6af812d03da113c32c80992aea3a5471e8c8480a30c4c01181af067d008e011815301de014403a817701ee02740958b65018501d6077802302ee08dc18d8051804603bc075402381de01ec12580ef035e014403d8171004601d43f3972d004209e4a8086a280eb014403d8167004603bc18d8b57004201d43d7827901ae02340d280c681af059c06b962b1221035e5ab9237073217c474d40c796ae10a491b808c80eb03bc18d802300a2524c9e28b5706c606bc211816700ea10a491b808d0f7e0bc438d80c70d1d023666f823b2d1613da03ac16701de108c0d7831b00460144a4993c506c61bf40468ea680a301d4011c0ef035e04bc0b9807b02e1004600a801104d24e3c034811d00c2019408b80d7004619dc3948c748047007435282e90f360d4412e80510046050c4e540d784d201a400e8011022e019408e821f002a4e3c45482e90f360c640a7824902462ab41a8805101ae1174011816917a100561348011271e0ba43cd83430d4a114418c814f060609240e74011a71e09a4034801d05d2568c00880150f360db41a88022832701a40104189a40a0072017c43b005d05f664091cd1c4905e6010822282eb008413f416f87ca06620b5c47f0d4905960ab8d0082c3224c14787fc82af5cb4061415580f609da013c0270956451ca0b80e280db01b488141379b3614f2055c0a50a7a01ee30080bb00f60554b5c860102ae02ac05e8908815718040b284510492005c1a18303039e18040aa823702ca114403d801d06860224181809d0136010c41580ab06461a6ca8b939d145101ee034816502aa11fc1f188a908a208dc1248601002e055c0b680ef02c204fc1a18089292209a404d831b1cb225cc05583e5026e2a8c72980c529261f2c0b5807b2246038c849416b860601c46c791d50856) (ReplayFast.packedGroup 6 0x14013848f056e002400b81b8804f0014004878f0b2258ac13b866106b1002600b802f0012009a017c0412b99009e3c7827b2d49002601287890f1e58ac2ca8008804b001421a8d030b22122a010c01304ed007e0028a5480330b0451d40138326002e0028d0080131f3401a800f036d001e1b1800e800b002c5558005022e05ac08e80090d4a22a41f289190032366c20e85cd000e004c58d8199229a0f6c2158a930e56134c15d8cee8033007c12286a5001600141f183e50796047400480070d1a23640cc914d042a4dbc01240058d4a0024003800b07ca22a49b2800500962c6a004c0190d560024013401f802609a2004c0092d4e17bc2018d19009d0026009810b006e00bc00f83430026002cad6803b016e002403180a72c9a1a944548e9907c625cc01c8063020e00842ae94e101d213f425d4037805e004cad6800b00c6002405b88a91d3200dc083803980de523402f4037800e3082017c01303b9007e00f86ab000e09ea010cb0702c62a7c1328180803f004c0ec401982d6002e00c800b016e5ae433e80210026001c00880c30f360d5a00cc0452d72004c00c929d018500663528013003e00e401e80452d7200dcb15865d022e047c0038437005e24247f180190aae037c9da851509ea063201bc021004f001c13c8010804b001c7b3401f802601ac0298b571892030a003c013006e001c20480a1000e002e0058008800f08dc0038009002600fc53b86b9294e030a003c16b006e001c00989070d4a1144b89848307ca01ec3f98c750086018c04c806701aa524c3e587af117e146c00f808b00ae0154ad68071004a1ce40138a3b2baa28a2012c6e924f5007e00989e3004e2d1a00dc13102a5004e009801f0011004e08a83cb003e004c11b801a803f0884034801f0025006e00d80a4803f002c055401380d2004ca6e801f043e065a00fc0132e5a006c0084019ac1a04ecb154013802201a402c95a3003601940348061004a01640c9827f068609e4ad1879b1152593435284510606002c08b811f023a239c0ef820f02220cb400c890909220734b5a801f0876146c009819b29722722032c069004a01640c9827904fe568c3cd964d0d4a006c0058117023e239c1b48111065a242403b8ce31221016633e80252da901560aa8c74800b0664076816f0f520012017cdb90eea0ee40d0401f834210dc2af4001803e1ecc01f811d03660004ba785d9086e03f4b808910800306cc01c801f0f821ecc3be811d016e00fc05d839700aa12a40698059005e01948bd9573086e2c6c9b281990e620c8ca178001019216aa032c747194e10dc67083cf11f50166244818904c2089c37e81c680ab0e5c0d98039003e1f043d9811d016e00fc04f84ef2b16040c653401f823a02dc010803f007206cc05d801f2ae6516c244805501e201642c7813d1d0209a202cc06b292e16ac2a981fb06d6566402f4055803e516cab98397023a02dc2448191007e04d403088eb010205e451c866b019a13bc653401f819e064408e8113007e00e40d980bb0f5e1ec43f287e9003e01542e98059089e23ac104811100a64d2c47588291842238c10785ef0276101202cc1b30072044c06787b1023a007c02a85d30fca00fc05d97130866032c107891080ab02a402a8082803f1fa43f287af007e00e405b81b3017612240c485d9003e0e5c64d80590b56021402a8053081a0f3c9a581ca80b313bc0e3404d809a0c1c5e3404f80fe2422024c7251556512c13080648063563c1f180fe805301240148c7100b200c46358079156a004c6398a290646013c2918c770dfa31b4ba0807d01261994813404980520124638402980b200c46358a2900f22ad40d1801318e600a433a8465015e1f6c296857d1c72147c19183a301fe31b202cc079156a00c4635805918e215f40148a29015e024c4ae4059806231ac0098c730092013c63b86fd2e8219949a0404f8fca00a42128013124e0162024c029084a004c1308d00806300c45148079156a00a4212801318e602bc02c858f010e31c2018ca2900f22ad40148425002631cc02c80930062013c63b858b0cca01cc8108c592bde58bc04b94bc806301e455a8a29005210940098c7308ca31c4245858126460b3c1f48699053100a6634802900262c92014cc67002600a4009938f14aa322462c81b300f22ad40098c73145201cc0188e1b18ed004e0098045804a53740614025862a053a009c013156a31c40228c770fa20124514824917521a94012817506860602024c5c100262ad4514816b1e7e31a2018c04900b21f94a258c73011a012402c8c6700620c8c31b8a55147258ac076408da71e31cc02c8049156a1fc43f2944b009228a4049805918e60ab460288f5071a01f4a7d8ffe809301645148c7318ee023403c8ab5055a01cc024408d98de31cc63b8ba91452024455a807982a217040094059945231cc6378c69203a223445c88f700b201e463b8249125a1f645d48c590686037413d4079945231bc6398c69203a222c4658da518e2223445c881107d62ecc55a81a3012615d4093814d224e01e49c74059945231bc6398c69203a222c4658da518e2223445c888710220fac238808900b231dc5d98ab5014a068c2ba8127029a449c03ccd0114aa0d0c09940598cca15cc210402598e228a40128c0514aa02b4003823704ca))) (q (ReplayFast.packedGroup 6 0x15dc093953d08260532002c0010352001c004803506aa27344328849114e14a417594e503c200ec154952b0079000e15d8001800a00540008005000e000c006889f146100360078a2f000e00143f48521009228aa000c00f000a001c3698a252eb206cc01487e906060c1406689e3285e0044006871116d6004c000944b00a9004e0028007001e02ec0048206800306cc2b0800100aa0fe4016400d800a001c3698a250606003cbac80cd005250bc0088a310e1e1fa40d98047145e01342b180090176273c01c8a3b0f9e1d142dd86d70ce20aac124800d0fba284c4fd8a27054228ca008d58f03661fa401880ff0e2a201a007c005000e5d642b18009017646944e7958f036600a4009803914761f3c35b8a330ea6049ca608665029628b442b801f01c211f43768d04800b001c0048a3b000a02ec2c589ce800b00440148323000e002451d8017139e001451786fd0016006c1898a25056614bc007401b8646001c0048a3b2e82002c0348029000e00248d289cf007228ec515852f057a0acc15589e3144a284c64a8d1b006652941ab8a2d078228c413883a5250d001600b8029000e00248d289cf064600141818f5f2dca278c082806900330004a314005800e00e40048a3b0f9e0014b34886510c6219c028890511ee23cc519808f0b1e28c4ba782c9145611f451686650cea1dfc99c872b0d3d005e05d8006801f01a45154007805e004400783030016007c010802f0036007c0078303003228bc0088007016a005a00dc01f0016003c181802f002200ac0124017805e28ec01f8053139e069c5138755069e008a007c00f011200640178a2f002200fc00280530052005c51d8195139e06bc07784311e3602e47b48a26802f00a40178011007e00140298017009601144e7400f805e004401f800500a6006c4e78029001e065451d804b008b289c1a38f4b2969003e00f800b001e00bc00880258606008617a96e4801f014c017801b139e00fc002800f14760a245138053003200bc5178011007e00140148025032a284c18180b4801f00bc00d89cf003228bc01f800500a6003c1148029068628cc0608d96800f00bc0108007144d00860228010800f00bc0298011005206b40038a3b007e0d24010401b802e014c0088029035a00bc01f8a3b00360d0c1ae8a2700431d54011401b805e28ec0298011005206b40d7801f003228bc01f80050036060cbab8a33119a199444383d90842289c1f5812f00ea22945164019805200fc1248019058227ea00cc01f00320084022c35d00b1008600c801700420c8c0148053005e056451d40218032001c0178a3b008a014c01f8005005206b4bab88cd11ee00841a1835d06ee289a010c025005e284c00c800714760114029803f000a00a40d69757119a23dc010822d144e0d241bb402f805e00fa00cc019005200fc16089ce808b15e40294019804a014c0d3803f000a15f4bab88d710d6013c014819510da0b0400880450031013e1818029009e00fc1608a12809f00a401f82c1009e0c8c02e802b147501760148053034e00fc002857d2eae233447b876f06aa0ddc0058a27009e0c8cb8e8a25049227ec116805d2ec603fc44e88ab285e03e41a0405d9476014c0d3803f000a15f4bab88cb116e233c453813f098228c428f81f5165e043c5194059845a0082027c053034e00fc002857d2eae235c43580590052017402796d680bb002c02c87250022007c181802900ba5b9408281ef230e012cb95405d858200fa02cc02900a600fc00c86dd06aa20c2027c2c1002201160258347144d00fe02780290492017c01c80530fbe016401a80170086012c0228939007d012e1af804a80b3092402f80590686012c03040598016007c02b824900be014c2bf94b506060bd402d40578492059402c801e8097015c010401b8ac6006c05c4005800a0c8c228958f009d0016017800514621c24027800914761f54228866500520dc405d974f234a012c517858f14661f643a9869301e5012e39284c12e82148c5e24005809e00bc002804b07fa28aa017c2c100510096140801e802702ec0ff40098012019c000400980ce517c670838d2aca00243c7802f002614ec03e80db00e5004e670945f005e0e34ab2800900260abc3c785910baa1f945d9885912460094090802b00ba58641918ab9145e024c0be402599c2517c004878f071a004c2ea802506b60592012c11700f600bcab282af0f1e01cc3ba85f70bfe1c8c189800a8027004c004807119c2517c01287bf0f1e17541c68bb322be1d044b9807700e601ec037806b00d901dea2f878f19c216442ea838d0fca248c033817e80e72c6c1ed95c3033101c6670838d2ac90026670838d2aca007c1c68ce128be17542c887e500ce00bc4eb800f0012282c491942d0646322c0328c790c6e14a496f4009805e02f4344800f0012303c131805d24fe0484628952a80df1f5c3f9406b820a3132033c0690015006600c8034800b001409c4047800a011a032c0051921018e0028b4880c300140bd405f800a2ec202dc005049d0166002805a80af001406e4055800a0982029c0050165013e002824c809700148784045800a56e2021c005157d01060028c54807f0014630403d800a304a01dc005190d00e60028a36806f001464b4035800a32aa017c0050911009e0028c9c8013) (q (ReplayFast.packedGroup 1 0x740028313020a00640034005800e002401a80bb00860d5419187d3000206a4020805b139a21a4431881310be23dc7648065000a00dc0478027298a) (ReplayFast.packedGroup 0 0xa4005806900020b0402b800300c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35672 : (runProg 6 (evenMask 217) (s35672,get4 s35672 0) p35672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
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
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h38 h68 h72 h76 h88 h90 h96 h102 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35672 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3395,(R Z7000 u34 34),(R u1 Z3 1)⟩,⟨Z967,(R Z4789 u72 72),(R Z7615 u116 116),Z967⟩,⟨(R Z1919 u102 102),(R (R Z5418 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2537 113),(R Z6152 u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3663,(R Z7123 u108 108),(R u65 Z237 65)⟩,⟨Z1129,(R Z4889 u72 72),(R Z7696 u34 34),Z1129⟩,⟨Z2064,(R (R Z5550 u26 26) u90 90),Z2064,Z2064⟩,⟨(R u127 Z2846 127),(R Z6444 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3849,Z7226,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1393,Z5183,Z7799,Z1393⟩,⟨Z2191,(R Z5750 u96 96),Z2191,Z2191⟩,⟨(R Z3016 u90 90),(R Z6584 u108 108),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4542 u96 96),(R Z7378 u108 108),(R u15 Z732 15)⟩,⟨(R u24 Z1620 24),Z5296,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u38 Z2363 38),Z5860,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3203,Z6699,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3493,(R Z7032 u118 118),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R Z4811 u72 72),(R Z7640 u116 116),(R u68 Z1010 68)⟩,⟨(R u38 Z1948 38),(R Z5454 u96 96),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u49 Z2598 49),Z6204,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3706,(R Z7149 u116 116),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1186 24),(R Z5062 u96 96),(R Z7726 u108 108),(R u24 Z1186 24)⟩,⟨Z2107,(R (R Z5580 u26 26) u90 90),Z2107,Z2107⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6495 u34 34),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3882,(R Z7248 u34 34),(R (R u76 Z614 76) u108 108)⟩,⟨Z1469,Z5204,(R Z7827 u116 116),Z1469⟩,⟨Z2244,Z5778,Z2244,Z2244⟩,⟨(R u127 Z3063 127),Z6615,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4656,Z7436,(R u79 Z757 79)⟩,⟨(R Z1763 u102 102),Z5324,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2393,Z6035,Z2393,Z2393⟩,⟨(R u63 Z3234 63),(R Z6896 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3560,Z7052,(R u65 Z67 65)⟩,⟨Z1074,(R Z4831 u72 72),(R Z7658 u118 118),Z1074⟩,⟨Z2016,Z5503,Z2016,Z2016⟩,⟨Z2669,(R Z6255 u34 34),Z2669,Z2669⟩⟩,⟨⟨(R u24 Z369 24),Z3742,Z7169,(R u24 Z369 24)⟩,⟨(R u24 Z1202 24),(R (R Z5113 u26 26) u90 90),(R (R Z7745 u34 34) u116 116),(R u24 Z1202 24)⟩,⟨Z2136,Z5648,Z2136,Z2136⟩,⟨Z2935,(R Z6538 u34 34),Z2935,Z2935⟩⟩,⟨⟨Z683,Z4152,(R Z7280 u116 116),Z683⟩,⟨Z1499,(R (R Z5228 u26 26) u90 90),(R (R Z7848 u108 108) u118 118),Z1499⟩,⟨Z2303,Z5825,Z2303,Z2303⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6644 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4700,(R Z7476 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1812,(R Z5365 u96 96),Z1812,Z1812⟩,⟨Z2454,Z6080,Z2454,Z2454⟩,⟨(R u127 Z3258 127),(R Z6922 u34 34),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3614,Z7106,(R u76 (R u68 Z175 68) 76)⟩,⟨(R u24 Z1091 24),(R Z4865 u72 72),(R (R Z7679 u108 108) u116 116),(R u24 Z1091 24)⟩,⟨Z2038,(R (R Z5529 u26 26) u90 90),Z2038,Z2038⟩,⟨Z2755,(R Z6312 u34 34),Z2755,Z2755⟩⟩,⟨⟨Z459,Z3793,Z7187,Z459⟩,⟨Z1287,Z5156,(R (R (R Z7761 u34 34) u108 108) u118 118),Z1287⟩,⟨Z2168,(R Z5727 u96 96),Z2168,Z2168⟩,⟨Z2986,(R (R Z6559 u34 34) u116 116),Z2986,Z2986⟩⟩,⟨⟨Z711,(R (R (R Z4380 u26 26) u90 90) u96 96),(R Z7338 u108 108),Z711⟩,⟨Z1536,(R Z5264 u96 96),Z1536,Z1536⟩,⟨Z2347,Z5843,Z2347,Z2347⟩,⟨(R u127 Z3154 127),(R Z6674 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z917,(R Z4769 u72 72),(R Z7596 u34 34),Z917⟩,⟨(R u68 Z1848 68),Z5399,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2509 49),Z6112,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z6981,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3415,Z7016,(R u1 Z7 1)⟩,⟨Z972,(R Z4794 u72 72),(R Z7620 u116 116),Z972⟩,⟨(R u38 Z1926 38),(R (R Z5423 u26 26) u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u49 Z2543 49),(R Z6159 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z247,Z3675,(R Z7128 u34 34),Z247⟩,⟨Z1142,(R Z4893 u72 72),(R Z7709 u116 116),Z1142⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z5564 u26 26) u90 90),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u127 Z2852 127),Z6452,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3862,Z7231,(R u79 Z550 79)⟩,⟨Z1403,Z5188,(R (R Z7809 u108 108) u116 116),Z1403⟩,⟨Z2204,Z5763,Z2204,Z2204⟩,⟨(R u63 Z3024 63),(R Z6592 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4572,(R Z7392 u116 116),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5300,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2367,Z5865,Z2367,Z2367⟩,⟨Z3215,(R Z6706 u116 116),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,Z7037,(R u65 Z31 65)⟩,⟨Z1046,(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96),(R Z7644 u34 34),Z1046⟩,⟨Z1989,(R Z5460 u96 96),Z1989,Z1989⟩,⟨(R u113 Z2633 113),(R Z6215 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3721,(R Z7155 u116 116),(R (R Z299 u72 72) u102 102)⟩,⟨(R u24 Z1190 24),Z5071,(R Z7731 u116 116),(R u24 Z1190 24)⟩,⟨Z2112,(R (R Z5584 u26 26) u90 90),Z2112,Z2112⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6515 u108 108),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z634 15),(R Z3988 u72 72),(R (R Z7252 u34 34) u108 108),(R u15 Z634 15)⟩,⟨Z1479,(R Z5211 u96 96),(R Z7831 u116 116),Z1479⟩,⟨Z2250,Z5783,Z2250,Z2250⟩,⟨Z3083,(R Z6623 u118 118),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z766 15),Z4664,(R Z7445 u34 34),(R u15 Z766 15)⟩,⟨Z1774,(R (R (R Z5329 u26 26) u90 90) u96 96),Z1774,Z1774⟩,⟨(R Z2398 u102 102),Z6056,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3239 63),Z6901,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3575,Z7067,(R u65 Z71 65)⟩,⟨(R u24 Z1078 24),(R (R Z4851 u72 72) u96 96),(R Z7664 u116 116),(R u24 Z1078 24)⟩,⟨Z2025,(R (R (R Z5510 u26 26) u90 90) u96 96),Z2025,Z2025⟩,⟨Z2673,Z6268,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z415 1),Z3756,Z7175,(R u1 Z415 1)⟩,⟨Z1247,Z5125,(R (R Z7749 u34 34) u108 108),Z1247⟩,⟨Z2142,(R Z5658 u96 96),Z2142,Z2142⟩,⟨(R u113 Z2947 113),(R Z6543 u34 34),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z691,(R (R Z4198 u26 26) u90 90),(R Z7287 u116 116),Z691⟩,⟨Z1504,(R (R Z5232 u26 26) u90 90),(R (R Z7852 u116 116) u118 118),Z1504⟩,⟨Z2319,Z5829,Z2319,Z2319⟩,⟨(R (R Z3122 u108 108) u116 116),Z6652,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z886 u26 26),Z4716,(R Z7488 u118 118),(R Z886 u26 26)⟩,⟨Z1817,(R Z5369 u96 96),Z1817,Z1817⟩,⟨Z2475,Z6087,Z2475,Z2475⟩,⟨(R u127 Z3263 127),(R Z6943 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3618,Z7111,(R u76 (R u68 Z187 68) 76)⟩,⟨Z1095,(R Z4877 u72 72),(R Z7683 u118 118),Z1095⟩,⟨(R u38 Z2042 38),(R (R (R Z5534 u26 26) u90 90) u96 96),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u38 Z2769 38),Z6336,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z3800,Z7195,(R (R Z483 u12 12) u26 26)⟩,⟨Z1364,Z5168,(R Z7765 u34 34),Z1364⟩,⟨Z2172,(R Z5733 u96 96),Z2172,Z2172⟩,⟨(R Z2991 u26 26),(R (R Z6564 u34 34) u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z715,(R (R Z4400 u26 26) u90 90),(R Z7343 u34 34),Z715⟩,⟨(R (R Z1549 u90 90) u96 96),Z5270,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2351,Z5847,Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R (R Z6679 u108 108) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z939,(R Z4774 u72 72),Z7601,Z939⟩,⟨Z1871,Z5403,Z1871,Z1871⟩,⟨(R u49 Z2518 49),(R Z6131 u34 34),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3296 127),Z6988,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3452,(R Z7020 u118 118),(R u1 Z15 1)⟩,⟨Z979,(R Z4798 u72 72),(R Z7627 u116 116),Z979⟩,⟨(R u38 Z1933 38),(R (R Z5427 u26 26) u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2550 49),Z6167,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z261,Z3684,(R (R Z7132 u34 34) u108 108),Z261⟩,⟨(R Z1176 u88 88),(R Z4898 u72 72),Z7714,(R Z1176 u88 88)⟩,⟨Z2083,(R (R Z5569 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u24 Z2863 24),(R Z6474 u108 108),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u79 Z557 79),Z3868,(R Z7235 u116 116),(R u79 Z557 79)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5193,(R Z7817 u118 118),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2231,Z5770,Z2231,Z2231⟩,⟨(R u127 Z3045 127),Z6600,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4588,(R Z7413 u34 34),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5310,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2377,Z5870,Z2377,Z2377⟩,⟨(R Z3224 u118 118),Z6885,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R Z7043 u34 34),(R u1 Z40 1)⟩,⟨Z1053,(R (R (R Z4820 u26 26) u72 72) u90 90),(R Z7648 u34 34),Z1053⟩,⟨Z2002,Z5468,Z2002,Z2002⟩,⟨(R Z2645 u116 116),(R Z6223 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u15 Z315 15),Z3729,(R Z7160 u116 116),(R u15 Z315 15)⟩,⟨(R u24 Z1194 24),Z5098,(R (R Z7736 u34 34) u108 108),(R u24 Z1194 24)⟩,⟨Z2119,(R Z5604 u96 96),Z2119,Z2119⟩,⟨(R u49 Z2917 49),(R Z6526 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4018 u72 72),(R Z7256 u34 34),(R u79 Z648 79)⟩,⟨Z1490,Z5218,(R Z7836 u108 108),Z1490⟩,⟨Z2259,Z5788,Z2259,Z2259⟩,⟨Z3091,Z6631,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z788 79),Z4680,(R (R Z7451 u34 34) u118 118),(R u79 Z788 79)⟩,⟨Z1788,(R (R Z5337 u26 26) u90 90),Z1788,Z1788⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6064 u34 34),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6907 u34 34),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3589,(R Z7097 u34 34),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,(R (R Z4856 u72 72) u96 96),(R Z7670 u116 116),Z1082⟩,⟨Z2030,(R (R Z5516 u26 26) u90 90),Z2030,Z2030⟩,⟨(R u49 Z2707 49),(R Z6282 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3761,Z7179,(R u65 Z440 65)⟩,⟨Z1273,(R Z5145 u96 96),(R Z7753 u34 34),Z1273⟩,⟨Z2149,(R Z5710 u96 96),Z2149,Z2149⟩,⟨(R u113 Z2956 113),(R Z6548 u34 34),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z702,Z4242,(R Z7292 u118 118),Z702⟩,⟨Z1514,Z5243,Z1514,Z1514⟩,⟨Z2329,Z5835,Z2329,Z2329⟩,⟨(R u63 Z3126 63),Z6660,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z902,(R (R Z4757 u72 72) u96 96),(R Z7588 u34 34),Z902⟩,⟨Z1826,Z5375,Z1826,Z1826⟩,⟨Z2479,(R Z6094 u118 118),Z2479,Z2479⟩,⟨(R u63 Z3267 63),(R Z6969 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3644,(R Z7115 u116 116),(R u1 Z211 1)⟩,⟨Z1110,(R Z4881 u72 72),(R Z7687 u118 118),Z1110⟩,⟨(R u38 Z2046 38),(R (R (R Z5538 u26 26) u90 90) u96 96),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2806,Z6347,Z2806,Z2806⟩⟩,⟨⟨(R u76 Z489 76),Z3823,(R Z7217 u34 34),(R u76 Z489 76)⟩,⟨Z1371,Z5172,Z7769,Z1371⟩,⟨Z2182,(R Z5738 u96 96),Z2182,Z2182⟩,⟨Z3002,Z6571,Z3002,Z3002⟩⟩,⟨⟨Z719,(R (R Z4415 u26 26) u90 90),(R Z7356 u34 34),Z719⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5275,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2355,Z5852,Z2355,Z2355⟩,⟨Z3194,(R (R Z6684 u108 108) u118 118),Z3194,Z3194⟩⟩,⟨⟨Z949,(R Z4780 u72 72),Z7606,Z949⟩,⟨(R u38 Z1880 38),Z5408,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2527 113),Z6139,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R Z6992 u34 34),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R (R Z7028 u108 108) u116 116),(R u65 Z21 65)⟩,⟨(R u24 Z988 24),(R Z4806 u72 72),Z7635,(R u24 Z988 24)⟩,⟨(R u38 Z1940 38),Z5440,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z6195 u34 34),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩⟩,⟨⟨Z268,Z3699,(R Z7136 u34 34),Z268⟩,⟨Z1181,(R Z4902 u72 72),(R Z7718 u108 108),Z1181⟩,⟨Z2095,(R (R Z5576 u26 26) u90 90),Z2095,Z2095⟩,⟨(R u24 Z2872 24),(R Z6486 u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z3878,(R Z7243 u108 108),(R u76 (R u68 Z602 68) 76)⟩,⟨(R u76 Z1440 76),(R Z5197 u96 96),(R Z7823 u108 108),(R u76 Z1440 76)⟩,⟨(R Z2238 u108 108),Z5774,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3056 127),Z6608,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4638,(R Z7424 u34 34),(R u79 Z752 79)⟩,⟨(R Z1759 u102 102),Z5319,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2384,(R Z5914 u34 34),Z2384,Z2384⟩,⟨(R Z3228 u118 118),(R Z6891 u34 34),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3547,Z7047,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1064,(R (R (R Z4824 u26 26) u72 72) u90 90),Z7652,Z1064⟩,⟨Z2009,Z5496,Z2009,Z2009⟩,⟨Z2665,Z6236,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z343 79),Z3735,(R (R Z7165 u108 108) u118 118),(R u79 Z343 79)⟩,⟨(R u24 Z1198 24),(R (R Z5108 u26 26) u90 90),(R Z7741 u34 34),(R u24 Z1198 24)⟩,⟨Z2131,Z5638,Z2131,Z2131⟩,⟨(R u49 Z2927 49),Z6532,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4036 u72 72),Z7274,(R u79 Z659 79)⟩,⟨Z1494,(R (R Z5223 u26 26) u90 90),(R (R Z7844 u108 108) u118 118),Z1494⟩,⟨(R Z2266 u12 12),Z5820,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3096,(R Z6636 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4692,(R Z7465 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1797,Z5342,Z1797,Z1797⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6072,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z6911,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3598,Z7101,(R u65 Z127 65)⟩,⟨(R u24 Z1087 24),(R Z4861 u72 72),(R Z7675 u116 116),(R u24 Z1087 24)⟩,⟨(R u38 Z2034 38),(R (R (R Z5521 u26 26) u90 90) u96 96),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2743 113),Z6292,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3765,(R Z7183 u108 108),(R u65 Z449 65)⟩,⟨(R Z1282 u90 90),Z5151,(R (R Z7757 u34 34) u118 118),(R Z1282 u90 90)⟩,⟨(R Z2158 u34 34),(R Z5714 u96 96),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2966,(R Z6554 u34 34),Z2966,Z2966⟩⟩,⟨⟨Z706,Z4303,Z7331,Z706⟩,⟨(R Z1522 u26 26),Z5252,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨Z2342,Z5839,Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R Z6667 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z912 u90 90),(R Z4764 u72 72),(R (R Z7592 u34 34) u108 108),(R Z912 u90 90)⟩,⟨(R (R Z1842 u4 4) u34 34),Z5380,(R (R Z1842 u4 4) u34 34),(R (R Z1842 u4 4) u34 34)⟩,⟨(R Z2502 u108 108),Z6099,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u63 Z3271 63),Z6976,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3651,Z7119,(R u65 Z226 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R Z4885 u72 72),(R Z7691 u34 34),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2050,(R (R Z5544 u26 26) u90 90),Z2050,Z2050⟩,⟨(R u127 Z2834 127),(R Z6412 u34 34),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u76 Z500 76),Z3842,Z7221,(R u76 Z500 76)⟩,⟨Z1388,Z5178,(R Z7777 u108 108),Z1388⟩,⟨(R Z2186 u108 108),(R Z5746 u96 96),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3012,Z6579,Z3012,Z3012⟩⟩,⟨⟨Z723,Z4458,(R Z7361 u34 34),Z723⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5289,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u38 Z2359 38),Z5856,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3198,(R Z6691 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z960,(R Z4784 u72 72),Z7611,Z960⟩,⟨Z1912,Z5413,Z1912,Z1912⟩,⟨(R u113 Z2531 113),Z6147,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3327,(R (R Z6996 u34 34) u108 108),Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3397,(R Z7004 u108 108),(R u1 Z4 1)⟩,⟨Z969,(R Z4791 u72 72),Z7617,Z969⟩,⟨(R Z1920 u102 102),(R (R Z5419 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2540 113),Z6155,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3665,Z7124,(R u65 Z238 65)⟩,⟨(R u24 Z1130 24),(R Z4890 u72 72),Z7698,(R u24 Z1130 24)⟩,⟨Z2073,(R (R Z5561 u26 26) u90 90),Z2073,Z2073⟩,⟨(R u127 Z2847 127),Z6445,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3854,(R Z7228 u34 34),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1394,Z5184,(R Z7800 u116 116),Z1394⟩,⟨Z2197,(R Z5751 u96 96),Z2197,Z2197⟩,⟨(R Z3017 u90 90),Z6587,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z741 15),Z4560,(R Z7380 u116 116),(R u15 Z741 15)⟩,⟨Z1629,Z5297,Z1629,Z1629⟩,⟨Z2364,Z5861,Z2364,Z2364⟩,⟨Z3209,Z6700,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R (R Z7034 u116 116) u118 118),(R u65 Z28 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4812 u72 72),(R Z7641 u118 118),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 (R Z1950 u34 34) 38),(R Z5457 u96 96),(R u38 (R Z1950 u34 34) 38),(R u38 (R Z1950 u34 34) 38)⟩,⟨(R u49 Z2606 49),Z6207,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3710,Z7151,(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1187 24),Z5063,(R Z7727 u116 116),(R u24 Z1187 24)⟩,⟨Z2108,(R (R Z5581 u26 26) u90 90),Z2108,Z2108⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6500,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z618,Z3883,(R Z7249 u34 34),Z618⟩,⟨Z1470,Z5206,(R Z7828 u118 118),Z1470⟩,⟨Z2245,Z5779,Z2245,Z2245⟩,⟨Z3068,Z6616,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z760 15),Z4657,(R Z7441 u116 116),(R u15 Z760 15)⟩,⟨Z1765,Z5325,Z1765,Z1765⟩,⟨(R Z2395 u102 102),Z6040,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3235 63),(R Z6898 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3561,Z7057,(R u65 Z68 65)⟩,⟨Z1075,(R Z4835 u72 72),Z7660,Z1075⟩,⟨Z2019,Z5504,Z2019,Z2019⟩,⟨Z2670,(R Z6256 u34 34),Z2670,Z2670⟩⟩,⟨⟨(R Z375 u4 4),Z3745,(R (R Z7170 u116 116) u118 118),(R Z375 u4 4)⟩,⟨(R u24 Z1204 24),(R (R Z5114 u26 26) u90 90),(R (R Z7746 u34 34) u118 118),(R u24 Z1204 24)⟩,⟨Z2137,Z5650,Z2137,Z2137⟩,⟨(R u113 Z2940 113),(R Z6539 u34 34),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z688,Z4160,(R (R Z7284 u108 108) u116 116),Z688⟩,⟨Z1500,(R (R Z5229 u26 26) u90 90),(R (R Z7849 u116 116) u118 118),Z1500⟩,⟨Z2304,Z5826,Z2304,Z2304⟩,⟨(R Z3119 u116 116),(R Z6647 u118 118),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4704,(R (R Z7481 u108 108) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1813,(R Z5366 u96 96),Z1813,Z1813⟩,⟨Z2465,(R Z6082 u108 108),Z2465,Z2465⟩,⟨(R u127 Z3259 127),(R Z6929 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3615,(R Z7108 u34 34),(R u76 (R u68 Z176 68) 76)⟩,⟨(R u24 Z1092 24),(R Z4866 u72 72),(R (R Z7680 u108 108) u118 118),(R u24 Z1092 24)⟩,⟨Z2039,(R (R Z5530 u26 26) u90 90),Z2039,Z2039⟩,⟨(R u38 Z2761 38),Z6316,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z3794,Z7189,(R (R Z480 u12 12) u26 26)⟩,⟨Z1341,Z5165,(R (R Z7762 u34 34) u108 108),Z1341⟩,⟨Z2169,(R Z5728 u96 96),Z2169,Z2169⟩,⟨(R Z2988 u26 26),(R (R Z6560 u34 34) u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z712,(R (R Z4384 u26 26) u90 90),(R Z7340 u116 116),Z712⟩,⟨Z1546,(R Z5265 u96 96),Z1546,Z1546⟩,⟨Z2348,Z5844,Z2348,Z2348⟩,⟨(R u127 Z3162 127),(R Z6675 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z922,(R (R (R Z4770 u26 26) u72 72) u90 90),Z7598,Z922⟩,⟨(R u68 Z1851 68),Z5400,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u49 Z2511 49),Z6120,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3292 127),(R Z6982 u34 34),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3417,(R Z7017 u108 108),(R u1 Z8 1)⟩,⟨Z974,(R Z4795 u72 72),Z7622,Z974⟩,⟨(R u38 Z1927 38),(R (R Z5424 u26 26) u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2545 49),(R Z6163 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u38 Z251 38),Z3680,(R Z7129 u34 34),(R u38 Z251 38)⟩,⟨Z1167,(R Z4894 u72 72),Z7711,Z1167⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5566 u26 26) u90 90),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2855,(R Z6455 u34 34),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z551 79),Z3863,Z7232,(R u79 Z551 79)⟩,⟨Z1412,Z5189,(R Z7812 u116 116),Z1412⟩,⟨Z2212,Z5764,Z2212,Z2212⟩,⟨(R u63 Z3025 63),(R Z6595 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4574,(R (R Z7395 u116 116) u118 118),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5301,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u38 Z2368 38),Z5867,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3216,(R Z6707 u116 116),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,Z7040,(R u65 Z32 65)⟩,⟨Z1048,(R (R (R Z4816 u26 26) u72 72) u90 90),(R Z7645 u34 34),Z1048⟩,⟨Z1990,(R Z5461 u96 96),Z1990,Z1990⟩,⟨(R u113 Z2634 113),Z6219,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z300,Z3724,Z7157,Z300⟩,⟨(R u24 Z1191 24),Z5073,(R Z7732 u118 118),(R u24 Z1191 24)⟩,⟨Z2113,(R (R Z5585 u26 26) u90 90),Z2113,Z2113⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6516 u108 108),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z3994 u26 26) u72 72) u90 90),(R Z7253 u34 34),(R u79 Z645 79)⟩,⟨Z1480,Z5212,(R Z7832 u118 118),Z1480⟩,⟨Z2253,Z5784,Z2253,Z2253⟩,⟨Z3085,(R Z6624 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z767 15),Z4668,(R Z7446 u34 34),(R u15 Z767 15)⟩,⟨Z1783,(R (R Z5330 u26 26) u90 90),Z1783,Z1783⟩,⟨(R Z2399 u102 102),Z6060,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3247 63),Z6902,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z88,Z3582,Z7071,Z88⟩,⟨(R u24 Z1079 24),(R (R Z4852 u72 72) u96 96),(R Z7665 u118 118),(R u24 Z1079 24)⟩,⟨Z2027,(R (R Z5511 u26 26) u90 90),Z2027,Z2027⟩,⟨Z2700,Z6272,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z426 1),Z3758,Z7176,(R u1 Z426 1)⟩,⟨(R Z1256 u26 26),(R Z5138 u96 96),(R Z7750 u34 34),(R Z1256 u26 26)⟩,⟨Z2143,(R Z5661 u96 96),Z2143,Z2143⟩,⟨(R u113 Z2952 113),(R Z6544 u34 34),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z694,(R (R Z4199 u26 26) u90 90),Z7289,Z694⟩,⟨Z1508,(R (R Z5233 u26 26) u90 90),Z1508,Z1508⟩,⟨Z2326,Z5831,Z2326,Z2326⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6654 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z887,Z4720,(R Z7568 u34 34),Z887⟩,⟨Z1818,(R Z5370 u96 96),Z1818,Z1818⟩,⟨Z2476,Z6088,Z2476,Z2476⟩,⟨Z3264,(R Z6944 u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3619,Z7112,(R (R u68 Z190 68) u72 72)⟩,⟨Z1096,(R Z4878 u72 72),Z7684,Z1096⟩,⟨(R u38 Z2043 38),(R (R (R Z5535 u26 26) u90 90) u96 96),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u38 Z2770 38),(R Z6342 u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R Z484 u26 26),Z3810,(R Z7197 u108 108),(R Z484 u26 26)⟩,⟨Z1366,Z5169,(R (R (R Z7766 u34 34) u116 116) u118 118),Z1366⟩,⟨Z2179,(R Z5734 u96 96),Z2179,Z2179⟩,⟨Z2992,(R Z6566 u34 34),Z2992,Z2992⟩⟩,⟨⟨Z716,(R (R Z4404 u26 26) u90 90),(R Z7350 u116 116),Z716⟩,⟨(R Z1550 u96 96),Z5271,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2352,Z5848,Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R (R Z6680 u108 108) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z940,(R Z4776 u72 72),(R Z7602 u116 116),Z940⟩,⟨(R u38 Z1873 38),Z5404,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2524 49),(R Z6132 u34 34),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),(R Z6989 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3456,Z7021,(R u1 Z18 1)⟩,⟨(R u24 Z981 24),(R (R (R Z4799 u26 26) u72 72) u90 90),Z7629,(R u24 Z981 24)⟩,⟨(R u38 Z1934 38),(R (R Z5428 u26 26) u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2575 113),Z6168,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3686,(R Z7133 u34 34),(R u38 Z262 38)⟩,⟨(R Z1177 u88 88),(R Z4899 u72 72),(R Z7715 u116 116),(R Z1177 u88 88)⟩,⟨Z2084,(R (R Z5571 u26 26) u90 90),Z2084,Z2084⟩,⟨(R u24 Z2869 24),(R Z6476 u108 108),(R u24 Z2869 24),(R u24 Z2869 24)⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z3873,(R Z7236 u118 118),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u76 Z1428 76),(R (R Z5194 u26 26) u90 90),(R Z7818 u108 108),(R u76 Z1428 76)⟩,⟨Z2235,Z5771,Z2235,Z2235⟩,⟨(R u127 Z3049 127),Z6603,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4624,Z7416,(R u79 Z749 79)⟩,⟨Z1752,(R (R Z5313 u26 26) u90 90),Z1752,Z1752⟩,⟨Z2378,Z5871,Z2378,Z2378⟩,⟨(R Z3225 u118 118),Z6888,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,Z7044,(R u1 Z41 1)⟩,⟨Z1057,(R (R (R Z4821 u26 26) u72 72) u90 90),(R (R Z7649 u34 34) u116 116),Z1057⟩,⟨Z2004,Z5470,Z2004,Z2004⟩,⟨Z2655,(R Z6227 u118 118),Z2655,Z2655⟩⟩,⟨⟨(R u15 Z320 15),Z3730,Z7162,(R u15 Z320 15)⟩,⟨(R u24 Z1195 24),(R (R Z5103 u26 26) u90 90),(R Z7737 u34 34),(R u24 Z1195 24)⟩,⟨Z2121,(R Z5605 u96 96),Z2121,Z2121⟩,⟨(R u49 Z2920 49),(R Z6528 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4024 u72 72),(R Z7262 u116 116),(R u79 Z656 79)⟩,⟨Z1491,Z5219,Z7839,Z1491⟩,⟨Z2263,Z5817,Z2263,Z2263⟩,⟨Z3092,Z6632,Z3092,Z3092⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4682,(R Z7452 u34 34),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1789,(R (R Z5338 u26 26) u90 90),Z1789,Z1789⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6067,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),Z6908,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3591,Z7098,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1083,(R (R Z4857 u72 72) u96 96),(R Z7671 u118 118),Z1083⟩,⟨(R u38 Z2031 38),(R (R Z5517 u26 26) u90 90),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u49 Z2719 49),(R Z6283 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3762,Z7180,(R u65 Z441 65)⟩,⟨Z1274,(R Z5146 u96 96),(R (R Z7754 u34 34) u108 108),Z1274⟩,⟨Z2152,(R Z5711 u96 96),Z2152,Z2152⟩,⟨(R u113 Z2958 113),(R (R Z6550 u34 34) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z703,(R Z4270 u96 96),(R Z7297 u34 34),Z703⟩,⟨Z1515,Z5244,Z1515,Z1515⟩,⟨Z2330,Z5836,Z2330,Z2330⟩,⟨(R u63 Z3127 63),(R Z6662 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z903,(R Z4760 u72 72),(R Z7589 u34 34),Z903⟩,⟨Z1835,Z5376,Z1835,Z1835⟩,⟨Z2494,(R Z6095 u118 118),Z2494,Z2494⟩,⟨(R u63 Z3268 63),Z6970,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3645,(R Z7116 u118 118),(R u1 Z213 1)⟩,⟨Z1119,(R Z4882 u72 72),(R Z7688 u34 34),Z1119⟩,⟨Z2047,(R (R (R Z5539 u26 26) u90 90) u96 96),Z2047,Z2047⟩,⟨(R u63 Z2808 63),Z6408,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z492,Z3829,Z7218,Z492⟩,⟨Z1381,Z5173,(R Z7771 u108 108),Z1381⟩,⟨(R Z2183 u108 108),(R Z5739 u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3003,Z6572,Z3003,Z3003⟩⟩,⟨⟨Z720,(R (R Z4416 u26 26) u90 90),(R (R Z7357 u34 34) u108 108),Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5276,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u38 Z2356 38),Z5853,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3195,(R Z6686 u108 108),Z3195,Z3195⟩⟩,⟨⟨Z950,(R Z4781 u72 72),(R Z7607 u108 108),Z950⟩,⟨Z1885,Z5409,Z1885,Z1885⟩,⟨(R u113 Z2528 113),Z6140,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z6993 u34 34),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R (R Z7029 u108 108) u118 118),(R u65 Z22 65)⟩,⟨Z998,(R Z4807 u72 72),Z7636,Z998⟩,⟨(R u38 Z1944 38),Z5449,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2594,(R Z6196 u34 34),Z2594,Z2594⟩⟩,⟨⟨Z281,Z3701,(R Z7142 u116 116),Z281⟩,⟨(R u24 Z1183 24),Z5057,(R Z7720 u116 116),(R u24 Z1183 24)⟩,⟨Z2096,(R (R Z5577 u26 26) u90 90),Z2096,Z2096⟩,⟨(R u24 Z2875 24),(R Z6488 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u76 Z603 76),Z3879,Z7244,(R u76 Z603 76)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5198,(R (R Z7824 u108 108) u116 116),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2240 u108 108),Z5775,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3057 127),(R Z6610 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4640,Z7427,(R u79 Z753 79)⟩,⟨(R Z1760 u102 102),Z5320,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2386,(R Z5915 u34 34),Z2386,Z2386⟩,⟨(R Z3229 u118 118),Z6892,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3553,(R Z7048 u108 108),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1065,(R (R (R Z4825 u26 26) u72 72) u90 90),Z7653,Z1065⟩,⟨Z2010,Z5497,Z2010,Z2010⟩,⟨Z2666,Z6244,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z344 79),Z3738,(R Z7166 u108 108),(R u79 Z344 79)⟩,⟨(R u24 Z1199 24),(R (R Z5110 u26 26) u90 90),(R Z7742 u34 34),(R u24 Z1199 24)⟩,⟨Z2133,Z5640,Z2133,Z2133⟩,⟨(R u49 Z2929 49),(R Z6534 u34 34),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4038 u72 72),(R Z7275 u116 116),(R u79 Z660 79)⟩,⟨Z1495,(R (R (R Z5224 u26 26) u90 90) u96 96),(R Z7845 u108 108),Z1495⟩,⟨(R Z2267 u12 12),Z5821,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3097,Z6639,Z3097,Z3097⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4693,(R Z7469 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1798,(R Z5352 u96 96),Z1798,Z1798⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6075,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6912 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3601,(R Z7102 u108 108),(R u65 Z128 65)⟩,⟨(R u24 Z1088 24),(R Z4862 u72 72),(R Z7676 u118 118),(R u24 Z1088 24)⟩,⟨Z2035,(R (R Z5522 u26 26) u90 90),Z2035,Z2035⟩,⟨(R u113 Z2744 113),Z6308,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3767,Z7184,(R u65 Z450 65)⟩,⟨(R Z1283 u90 90),Z5152,(R Z7758 u34 34),(R Z1283 u90 90)⟩,⟨Z2159,(R Z5715 u96 96),Z2159,Z2159⟩,⟨Z2976,(R Z6555 u34 34),Z2976,Z2976⟩⟩,⟨⟨Z707,(R (R Z4314 u26 26) u90 90),(R Z7333 u34 34),Z707⟩,⟨(R Z1525 u26 26),(R Z5258 u96 96),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2343,Z5840,Z2343,Z2343⟩,⟨(R u127 Z3151 127),(R Z6668 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z913,(R Z4765 u72 72),(R Z7593 u34 34),Z913⟩,⟨(R Z1843 u4 4),Z5391,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R Z2503 u108 108),Z6100,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3272 63),(R Z6977 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3654,Z7120,(R u65 Z227 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z4886 u72 72),(R (R Z7692 u34 34) u108 108),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2055,(R (R Z5545 u26 26) u90 90),Z2055,Z2055⟩,⟨(R u127 Z2837 127),Z6416,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z503,Z3843,(R Z7222 u108 108),Z503⟩,⟨Z1389,Z5179,(R Z7779 u116 116),Z1389⟩,⟨Z2187,(R Z5747 u96 96),Z2187,Z2187⟩,⟨(R Z3013 u90 90),Z6580,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z728 15),Z4502,Z7363,(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5292,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2360,Z5857,Z2360,Z2360⟩,⟨Z3200,(R Z6692 u116 116),Z3200,Z3200⟩⟩,⟨⟨Z961,(R (R (R Z4785 u26 26) u72 72) u90 90),Z7612,Z961⟩,⟨Z1913,Z5414,Z1913,Z1913⟩,⟨(R u113 Z2532 113),Z6148,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,(R Z6997 u34 34),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R Z7006 u116 116),(R u1 Z5 1)⟩,⟨Z970,(R Z4792 u72 72),(R Z7618 u108 108),Z970⟩,⟨(R Z1922 u102 102),(R (R (R Z5420 u26 26) u90 90) u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2541,Z6156,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z239 65),Z3670,(R Z7125 u116 116),(R u65 Z239 65)⟩,⟨(R u24 Z1136 24),(R Z4891 u72 72),Z7701,(R u24 Z1136 24)⟩,⟨(R Z2077 u102 102),(R (R Z5562 u26 26) u90 90),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u127 Z2849 127),Z6446,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3860,Z7229,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1399,Z5186,(R Z7805 u116 116),Z1399⟩,⟨Z2198,(R Z5752 u96 96),Z2198,Z2198⟩,⟨Z3018,Z6588,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z742 79),Z4564,(R Z7385 u116 116),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5298,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2365 38),Z5863,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3210,(R (R Z6703 u116 116) u118 118),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R Z7035 u116 116),(R u65 Z29 65)⟩,⟨Z1023,(R (R (R Z4813 u26 26) u72 72) u90 90),Z7642,Z1023⟩,⟨Z1977,(R Z5458 u96 96),Z1977,Z1977⟩,⟨(R u49 Z2610 49),Z6211,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3716,(R Z7153 u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1188 24),Z5066,(R Z7728 u118 118),(R u24 Z1188 24)⟩,⟨Z2109,(R (R Z5582 u26 26) u90 90),Z2109,Z2109⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6507,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z3885,(R Z7250 u34 34),(R u15 Z621 15)⟩,⟨Z1471,Z5207,Z7829,Z1471⟩,⟨Z2247,Z5780,Z2247,Z2247⟩,⟨Z3071,(R Z6619 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z761 15),Z4658,(R Z7442 u118 118),(R u15 Z761 15)⟩,⟨Z1770,(R (R Z5327 u26 26) u90 90),Z1770,Z1770⟩,⟨(R Z2396 u102 102),Z6044,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3237 63),(R Z6899 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3572,(R Z7058 u34 34),(R u65 Z69 65)⟩,⟨Z1076,(R Z4836 u72 72),Z7661,Z1076⟩,⟨Z2022,Z5506,Z2022,Z2022⟩,⟨Z2671,Z6260,Z2671,Z2671⟩⟩,⟨⟨Z406,Z3747,(R Z7171 u116 116),Z406⟩,⟨(R u24 Z1205 24),(R Z5116 u96 96),(R Z7747 u34 34),(R u24 Z1205 24)⟩,⟨Z2139,(R Z5653 u96 96),Z2139,Z2139⟩,⟨(R u113 Z2943 113),(R Z6540 u34 34),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z689,Z4172,(R (R Z7285 u108 108) u118 118),Z689⟩,⟨Z1502,(R (R Z5230 u26 26) u90 90),(R Z7850 u116 116),Z1502⟩,⟨Z2315,Z5827,Z2315,Z2315⟩,⟨(R Z3120 u108 108),(R Z6648 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z864,Z4708,(R Z7483 u116 116),Z864⟩,⟨Z1814,(R Z5367 u96 96),Z1814,Z1814⟩,⟨Z2466,(R Z6083 u108 108),Z2466,Z2466⟩,⟨(R u127 Z3260 127),(R Z6936 u34 34),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3616,Z7109,(R u76 (R u68 Z181 68) 76)⟩,⟨Z1093,(R Z4867 u72 72),(R Z7681 u108 108),Z1093⟩,⟨Z2040,(R (R Z5531 u26 26) u90 90),Z2040,Z2040⟩,⟨(R u38 Z2767 38),Z6323,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R Z481 u12 12),Z3797,Z7191,(R Z481 u12 12)⟩,⟨Z1343,Z5166,(R (R Z7763 u34 34) u116 116),Z1343⟩,⟨Z2170,(R Z5729 u96 96),Z2170,Z2170⟩,⟨(R Z2989 u26 26),(R (R Z6562 u34 34) u118 118),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z713,(R (R Z4392 u26 26) u90 90),(R Z7341 u118 118),Z713⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5266 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2349,Z5845,Z2349,Z2349⟩,⟨(R u127 Z3163 127),(R Z6676 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z934,(R Z4771 u72 72),Z7599,Z934⟩,⟨(R u68 Z1857 68),Z5401,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u49 Z2514 49),Z6128,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3293 127),Z6985,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3418,Z7018,(R u1 Z9 1)⟩,⟨(R u24 Z975 24),(R Z4796 u72 72),(R Z7623 u108 108),(R u24 Z975 24)⟩,⟨(R u38 Z1928 38),(R (R Z5425 u26 26) u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2546 49),(R Z6164 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u38 Z256 38),Z3682,(R Z7130 u34 34),(R u38 Z256 38)⟩,⟨Z1168,(R Z4895 u72 72),Z7712,Z1168⟩,⟨(R Z2081 u72 72),(R (R Z5567 u26 26) u90 90),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z2859,(R Z6456 u34 34),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z555 79),Z3864,(R Z7233 u108 108),(R u79 Z555 79)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5190,(R (R Z7815 u116 116) u118 118),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2214,Z5766,Z2214,Z2214⟩,⟨(R u63 Z3035 63),(R Z6596 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4576,(R Z7396 u116 116),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5307,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2371,Z5868,Z2371,Z2371⟩,⟨Z3219,(R Z6711 u118 118),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,Z7041,(R u65 Z34 65)⟩,⟨Z1051,(R (R (R Z4818 u26 26) u72 72) u90 90),(R Z7646 u34 34),Z1051⟩,⟨Z1999,(R Z5462 u96 96),Z1999,Z1999⟩,⟨(R u113 Z2635 113),Z6220,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3725,(R Z7158 u108 108),(R u15 Z308 15)⟩,⟨(R u24 Z1192 24),(R (R Z5074 u26 26) u90 90),(R Z7733 u34 34),(R u24 Z1192 24)⟩,⟨Z2115,(R (R Z5586 u26 26) u90 90),Z2115,Z2115⟩,⟨Z2912,Z6520,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z3996 u26 26) u72 72) u90 90),(R (R Z7254 u34 34) u116 116),(R u79 Z646 79)⟩,⟨Z1481,Z5215,(R Z7833 u108 108),Z1481⟩,⟨Z2254,Z5785,Z2254,Z2254⟩,⟨Z3086,Z6627,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z768 15),Z4672,(R (R Z7448 u34 34) u108 108),(R u15 Z768 15)⟩,⟨Z1785,(R (R Z5333 u26 26) u90 90),Z1785,Z1785⟩,⟨(R Z2400 u102 102),(R Z6062 u34 34),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3248 127),Z6905,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3585,(R Z7072 u34 34),(R u1 Z104 1)⟩,⟨(R u24 Z1080 24),(R (R Z4853 u72 72) u96 96),Z7666,(R u24 Z1080 24)⟩,⟨Z2028,(R (R Z5514 u26 26) u90 90),Z2028,Z2028⟩,⟨(R u49 Z2701 49),(R Z6276 u108 108),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3759,Z7177,(R u65 Z434 65)⟩,⟨(R Z1259 u26 26),(R Z5142 u96 96),(R (R Z7751 u34 34) u116 116),(R Z1259 u26 26)⟩,⟨Z2146,(R Z5662 u96 96),Z2146,Z2146⟩,⟨(R u113 Z2953 113),(R Z6546 u34 34),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z695,Z4228,(R (R Z7290 u116 116) u118 118),Z695⟩,⟨Z1509,(R (R Z5234 u26 26) u90 90),Z1509,Z1509⟩,⟨Z2327,Z5832,Z2327,Z2327⟩,⟨Z3124,(R Z6655 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z888 u26 26),Z4732,(R Z7573 u108 108),(R Z888 u26 26)⟩,⟨Z1823,(R Z5371 u96 96),Z1823,Z1823⟩,⟨Z2477,(R Z6089 u116 116),Z2477,Z2477⟩,⟨(R u63 Z3265 63),Z6964,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z194,Z3620,(R Z7113 u108 108),Z194⟩,⟨Z1107,(R Z4879 u72 72),(R (R Z7685 u116 116) u118 118),Z1107⟩,⟨(R u38 Z2044 38),(R (R (R Z5536 u26 26) u90 90) u96 96),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u38 Z2773 38),(R Z6344 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z3813,(R Z7199 u116 116),(R (R Z485 u12 12) u26 26)⟩,⟨Z1369,Z5170,(R (R Z7767 u34 34) u116 116),Z1369⟩,⟨Z2180,(R Z5735 u96 96),Z2180,Z2180⟩,⟨Z2994,(R Z6567 u34 34),Z2994,Z2994⟩⟩,⟨⟨Z717,(R (R Z4408 u26 26) u90 90),(R Z7353 u34 34),Z717⟩,⟨(R (R Z1552 u90 90) u96 96),Z5273,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u38 Z2353 38),Z5849,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3175,(R (R Z6682 u108 108) u118 118),Z3175,Z3175⟩⟩,⟨⟨Z941,(R Z4777 u72 72),Z7604,Z941⟩,⟨(R u38 Z1874 38),Z5405,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2525 113),Z6135,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R Z3316 u96 96),(R Z6990 u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3458,(R Z7024 u116 116),(R u65 Z19 65)⟩,⟨(R u24 Z983 24),(R (R Z4802 u72 72) u96 96),(R Z7631 u116 116),(R u24 Z983 24)⟩,⟨(R u38 Z1938 38),(R (R Z5429 u26 26) u90 90),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u113 Z2576 113),Z6172,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3691,(R (R Z7134 u34 34) u116 116),(R u38 Z263 38)⟩,⟨(R Z1179 u88 88),(R Z4900 u72 72),(R Z7716 u118 118),(R Z1179 u88 88)⟩,⟨Z2086,(R (R Z5573 u26 26) u90 90),Z2086,Z2086⟩,⟨Z2870,Z6480,Z2870,Z2870⟩⟩,⟨⟨(R u76 Z594 76),Z3874,Z7237,(R u76 Z594 76)⟩,⟨Z1429,Z5195,Z7819,Z1429⟩,⟨(R Z2236 u108 108),Z5772,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3050 127),Z6604,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4634,Z7422,(R u79 Z750 79)⟩,⟨Z1753,(R Z5316 u96 96),Z1753,Z1753⟩,⟨Z2380,Z5872,Z2380,Z2380⟩,⟨Z3226,Z6889,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,Z7045,(R u1 Z43 1)⟩,⟨Z1058,(R (R (R Z4822 u26 26) u72 72) u90 90),(R (R Z7650 u34 34) u118 118),Z1058⟩,⟨Z2006,Z5491,Z2006,Z2006⟩,⟨Z2661,(R Z6228 u118 118),Z2661,Z2661⟩⟩,⟨⟨(R u79 Z340 79),Z3732,(R Z7163 u108 108),(R u79 Z340 79)⟩,⟨(R u24 Z1196 24),(R (R (R Z5104 u26 26) u90 90) u96 96),(R (R Z7738 u34 34) u116 116),(R u24 Z1196 24)⟩,⟨Z2122,Z5614,Z2122,Z2122⟩,⟨(R u49 Z2921 49),Z6530,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4030 u72 72),(R Z7269 u116 116),(R u79 Z657 79)⟩,⟨Z1492,Z5220,(R Z7841 u116 116),Z1492⟩,⟨(R Z2264 u12 12),Z5818,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3094,(R Z6634 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4684,Z7454,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1791,(R (R Z5339 u26 26) u90 90),Z1791,Z1791⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6068,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z6909,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3595,Z7099,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1085,(R (R Z4858 u72 72) u96 96),Z7672,Z1085⟩,⟨(R u38 Z2032 38),(R (R Z5518 u26 26) u90 90),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2738 113),(R Z6286 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3763,Z7181,(R u65 Z446 65)⟩,⟨Z1277,Z5149,(R Z7755 u34 34),Z1277⟩,⟨Z2155,(R Z5712 u96 96),Z2155,Z2155⟩,⟨Z2961,(R (R Z6551 u34 34) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z704,(R Z4272 u96 96),(R Z7322 u34 34),Z704⟩,⟨Z1516,(R Z5247 u96 96),Z1516,Z1516⟩,⟨Z2338,Z5837,Z2338,Z2338⟩,⟨(R u63 Z3128 63),(R Z6663 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z909,(R Z4761 u72 72),(R Z7590 u34 34),Z909⟩,⟨(R Z1839 u34 34),Z5378,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2495,(R Z6096 u118 118),Z2495,Z2495⟩,⟨(R u63 Z3269 63),Z6971,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3647,Z7117,(R u65 Z221 65)⟩,⟨(R Z1123 u88 88),(R Z4883 u72 72),(R Z7689 u34 34),(R Z1123 u88 88)⟩,⟨Z2048,(R (R (R Z5540 u26 26) u90 90) u96 96),Z2048,Z2048⟩,⟨(R u63 Z2814 63),(R Z6410 u34 34),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z496 76),Z3830,Z7219,(R u76 Z496 76)⟩,⟨Z1382,Z5174,(R Z7773 u116 116),Z1382⟩,⟨(R Z2184 u108 108),(R Z5740 u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3005,Z6575,Z3005,Z3005⟩⟩,⟨⟨Z721,(R (R Z4419 u26 26) u90 90),(R (R Z7359 u34 34) u116 116),Z721⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5286,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u38 Z2357 38),Z5854,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3196,(R Z6687 u108 108),Z3196,Z3196⟩⟩,⟨⟨Z951,(R Z4782 u72 72),Z7608,Z951⟩,⟨Z1897,Z5410,Z1897,Z1897⟩,⟨(R u113 Z2529 113),Z6143,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3322,(R Z6994 u34 34),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R Z7030 u108 108),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z4809 u72 72),(R Z7638 u108 108),(R u68 Z999 68)⟩,⟨(R u38 (R Z1945 u34 34) 38),Z5450,(R u38 (R Z1945 u34 34) 38),(R u38 (R Z1945 u34 34) 38)⟩,⟨(R u49 Z2595 49),Z6200,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z290,Z3703,Z7144,Z290⟩,⟨(R u24 Z1184 24),(R (R Z5059 u26 26) u90 90),(R Z7723 u108 108),(R u24 Z1184 24)⟩,⟨Z2104,(R (R Z5578 u26 26) u90 90),Z2104,Z2104⟩,⟨(R u24 Z2878 24),Z6490,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z3880,(R Z7245 u116 116),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1447,Z5200,(R (R Z7825 u108 108) u118 118),Z1447⟩,⟨Z2241,Z5776,Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R Z6611 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4648,(R Z7429 u108 108),(R u79 Z754 79)⟩,⟨(R Z1761 u102 102),Z5321,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2387,Z6031,Z2387,Z2387⟩,⟨(R u63 Z3232 63),Z6894,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3557,(R Z7050 u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1070,(R (R Z4827 u72 72) u96 96),Z7654,Z1070⟩,⟨Z2013,Z5500,Z2013,Z2013⟩,⟨Z2667,Z6248,Z2667,Z2667⟩⟩,⟨⟨(R u79 Z346 79),Z3739,(R Z7167 u116 116),(R u79 Z346 79)⟩,⟨(R u24 Z1200 24),(R (R Z5111 u26 26) u90 90),(R (R Z7743 u34 34) u108 108),(R u24 Z1200 24)⟩,⟨Z2134,Z5645,Z2134,Z2134⟩,⟨(R u49 Z2930 49),(R Z6535 u34 34),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z669,(R Z4048 u72 72),(R Z7276 u118 118),Z669⟩,⟨Z1496,(R (R Z5225 u26 26) u90 90),(R (R (R Z7846 u108 108) u116 116) u118 118),Z1496⟩,⟨Z2295,Z5823,Z2295,Z2295⟩,⟨Z3101,Z6640,Z3101,Z3101⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4694,(R Z7471 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1799,Z5362,Z1799,Z1799⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6076,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6914 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3602,Z7103,(R u65 Z129 65)⟩,⟨(R u24 Z1089 24),(R Z4863 u72 72),Z7677,(R u24 Z1089 24)⟩,⟨Z2036,(R (R Z5525 u26 26) u90 90),Z2036,Z2036⟩,⟨(R u113 Z2745 113),(R Z6310 u34 34),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3771,(R Z7185 u116 116),(R u65 Z452 65)⟩,⟨(R Z1285 u90 90),Z5153,(R (R Z7759 u34 34) u108 108),(R Z1285 u90 90)⟩,⟨(R Z2162 u34 34),(R Z5716 u96 96),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z2977,(R Z6556 u34 34),Z2977,Z2977⟩⟩,⟨⟨Z708,(R (R Z4316 u26 26) u90 90),Z7334,Z708⟩,⟨Z1534,(R Z5261 u96 96),Z1534,Z1534⟩,⟨Z2344,Z5841,Z2344,Z2344⟩,⟨(R u127 Z3152 127),Z6671,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4766 u72 72),(R (R Z7594 u34 34) u116 116),(R Z914 u90 90)⟩,⟨(R (R Z1844 u4 4) u34 34),Z5392,(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨Z2504,Z6104,Z2504,Z2504⟩,⟨(R u63 Z3273 63),(R Z6979 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3656,Z7121,(R u65 Z232 65)⟩,⟨(R Z1127 u118 118),(R Z4887 u72 72),(R (R Z7694 u34 34) u116 116),(R Z1127 u118 118)⟩,⟨Z2061,(R (R Z5547 u26 26) u90 90),Z2061,Z2061⟩,⟨(R u127 Z2840 127),(R Z6430 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z510 u90 90),Z3847,Z7223,(R Z510 u90 90)⟩,⟨Z1390,Z5180,(R (R Z7788 u108 108) u116 116),Z1390⟩,⟨(R Z2188 u108 108),(R Z5748 u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3014 u90 90),(R Z6582 u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z730 15),Z4511,(R Z7367 u116 116),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5294,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2361,Z5858,Z2361,Z2361⟩,⟨Z3201,(R Z6695 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z964,(R Z4786 u72 72),(R Z7613 u108 108),Z964⟩,⟨Z1917,Z5415,Z1917,Z1917⟩,⟨(R u113 Z2533 113),(R Z6150 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3378,(R (R Z6998 u34 34) u116 116),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3413,(R Z7013 u116 116),(R u1 Z6 1)⟩,⟨(R u24 Z971 24),(R Z4793 u72 72),Z7619,(R u24 Z971 24)⟩,⟨Z1923,(R (R Z5421 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u49 Z2542 49),(R Z6158 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z244,Z3672,(R Z7126 u118 118),Z244⟩,⟨Z1141,(R Z4892 u72 72),Z7704,Z1141⟩,⟨(R (R Z2078 u72 72) u102 102),(R (R Z5563 u26 26) u90 90),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z2850 127),Z6447,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3861,Z7230,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1401,Z5187,(R Z7806 u118 118),Z1401⟩,⟨Z2203,Z5762,Z2203,Z2203⟩,⟨(R u63 Z3019 63),(R Z6591 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4568,(R (R Z7389 u108 108) u116 116),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5299,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2366 38),Z5864,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3213,(R (R Z6704 u116 116) u118 118),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R Z7036 u118 118),(R u65 Z30 65)⟩,⟨Z1045,(R (R (R Z4814 u26 26) u72 72) u90 90),(R Z7643 u34 34),Z1045⟩,⟨Z1978,(R Z5459 u96 96),Z1978,Z1978⟩,⟨(R u113 Z2632 113),(R Z6214 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3719,Z7154,(R Z298 u102 102)⟩,⟨(R u24 Z1189 24),Z5069,(R (R Z7730 u116 116) u118 118),(R u24 Z1189 24)⟩,⟨Z2110,(R (R Z5583 u26 26) u90 90),Z2110,Z2110⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6514 u108 108),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u15 Z622 15),(R Z3986 u72 72),(R Z7251 u34 34),(R u15 Z622 15)⟩,⟨Z1478,(R (R Z5208 u26 26) u90 90),(R (R Z7830 u116 116) u118 118),Z1478⟩,⟨Z2248,Z5781,Z2248,Z2248⟩,⟨Z3079,(R Z6620 u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z762 15),Z4660,Z7443,(R u15 Z762 15)⟩,⟨Z1773,(R (R Z5328 u26 26) u90 90),Z1773,Z1773⟩,⟨Z2397,Z6052,Z2397,Z2397⟩,⟨(R u63 Z3238 63),Z6900,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3574,(R Z7065 u116 116),(R u65 Z70 65)⟩,⟨(R u24 Z1077 24),(R (R Z4849 u72 72) u96 96),(R Z7662 u108 108),(R u24 Z1077 24)⟩,⟨Z2024,Z5507,Z2024,Z2024⟩,⟨Z2672,Z6264,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z414 1),Z3749,(R Z7172 u118 118),(R u1 Z414 1)⟩,⟨Z1235,Z5117,(R Z7748 u34 34),Z1235⟩,⟨Z2140,(R Z5656 u96 96),Z2140,Z2140⟩,⟨(R u113 Z2946 113),(R Z6541 u34 34),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z690,(R (R Z4197 u26 26) u90 90),(R Z7286 u108 108),Z690⟩,⟨Z1503,(R (R Z5231 u26 26) u90 90),(R Z7851 u118 118),Z1503⟩,⟨Z2318,Z5828,Z2318,Z2318⟩,⟨(R (R Z3121 u108 108) u116 116),Z6651,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z885 u26 26),Z4710,(R (R Z7486 u116 116) u118 118),(R Z885 u26 26)⟩,⟨Z1815,(R Z5368 u96 96),Z1815,Z1815⟩,⟨Z2467,(R Z6084 u108 108),Z2467,Z2467⟩,⟨(R u127 Z3261 127),Z6939,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3617,Z7110,(R u76 (R u68 Z182 68) 76)⟩,⟨Z1094,(R Z4876 u72 72),(R Z7682 u116 116),Z1094⟩,⟨(R u38 Z2041 38),(R (R (R Z5532 u26 26) u90 90) u96 96),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2768,(R Z6330 u108 108),Z2768,Z2768⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),Z3799,(R Z7192 u34 34),(R (R Z482 u12 12) u26 26)⟩,⟨Z1355,Z5167,(R (R Z7764 u34 34) u118 118),Z1355⟩,⟨Z2171,(R Z5732 u96 96),Z2171,Z2171⟩,⟨(R Z2990 u26 26),(R (R Z6563 u34 34) u118 118),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z714,(R (R Z4396 u26 26) u90 90),Z7342,Z714⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5267 u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u38 Z2350 38),Z5846,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3164 127),(R (R Z6678 u108 108) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z935,(R (R Z4773 u72 72) u96 96),(R Z7600 u108 108),Z935⟩,⟨(R (R Z1865 u108 108) u116 116),Z5402,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u49 Z2515 49),(R Z6130 u34 34),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3295 127),(R Z6987 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3420,(R Z7019 u116 116),(R u1 Z12 1)⟩,⟨(R u24 Z977 24),(R Z4797 u72 72),(R Z7626 u108 108),(R u24 Z977 24)⟩,⟨(R u38 Z1932 38),(R (R Z5426 u26 26) u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u49 Z2548 49),Z6166,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u38 Z260 38),Z3683,(R Z7131 u34 34),(R u38 Z260 38)⟩,⟨Z1171,(R Z4897 u72 72),(R Z7713 u108 108),Z1171⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z5568 u26 26) u90 90),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2860,Z6460,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z556 79),Z3866,Z7234,(R u79 Z556 79)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5192,(R Z7816 u116 116),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2229,Z5768,Z2229,Z2229⟩,⟨(R u63 Z3037 63),Z6599,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4580,(R Z7397 u118 118),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5308,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2375,Z5869,Z2375,Z2375⟩,⟨Z3222,(R Z6712 u118 118),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z7042,Z35⟩,⟨Z1052,(R (R (R Z4819 u26 26) u72 72) u90 90),(R (R Z7647 u34 34) u108 108),Z1052⟩,⟨Z2001,(R Z5463 u96 96),Z2001,Z2001⟩,⟨(R u113 Z2636 113),(R Z6222 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3726,Z7159,(R u15 Z309 15)⟩,⟨(R u24 Z1193 24),Z5084,(R Z7734 u34 34),(R u24 Z1193 24)⟩,⟨Z2116,(R Z5598 u96 96),Z2116,Z2116⟩,⟨(R u49 Z2914 49),(R Z6523 u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4006 u72 72) u96 96),(R (R Z7255 u34 34) u118 118),(R u79 Z647 79)⟩,⟨Z1482,Z5216,(R (R Z7834 u108 108) u116 116),Z1482⟩,⟨Z2256,Z5786,Z2256,Z2256⟩,⟨Z3087,Z6628,Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4678,(R (R Z7450 u34 34) u116 116),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1786,(R (R Z5336 u26 26) u90 90),Z1786,Z1786⟩,⟨Z2401,(R Z6063 u34 34),Z2401,Z2401⟩,⟨(R u127 Z3249 127),Z6906,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3587,Z7081,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1081,(R (R Z4855 u72 72) u96 96),(R Z7668 u108 108),Z1081⟩,⟨Z2029,(R (R Z5515 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u49 Z2706 49),Z6280,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3760,(R Z7178 u34 34),(R u65 Z437 65)⟩,⟨(R Z1260 u26 26),(R Z5144 u96 96),(R (R Z7752 u34 34) u118 118),(R Z1260 u26 26)⟩,⟨Z2148,Z5693,Z2148,Z2148⟩,⟨(R u113 Z2955 113),(R Z6547 u34 34),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z697,Z4240,(R Z7291 u116 116),Z697⟩,⟨Z1510,Z5237,Z1510,Z1510⟩,⟨Z2328,Z5833,Z2328,Z2328⟩,⟨(R u63 Z3125 63),Z6659,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z889 u26 26),(R (R (R Z4754 u26 26) u72 72) u90 90),Z7577,(R Z889 u26 26)⟩,⟨Z1824,(R Z5372 u96 96),Z1824,Z1824⟩,⟨Z2478,(R Z6091 u116 116),Z2478,Z2478⟩,⟨(R u63 Z3266 63),(R Z6968 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3642,Z7114,(R u1 Z200 1)⟩,⟨Z1108,(R Z4880 u72 72),(R Z7686 u116 116),Z1108⟩,⟨(R u38 Z2045 38),(R (R (R Z5537 u26 26) u90 90) u96 96),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2775,Z6346,Z2775,Z2775⟩⟩,⟨⟨(R u76 Z486 76),Z3817,(R Z7200 u118 118),(R u76 Z486 76)⟩,⟨Z1370,Z5171,(R (R Z7768 u34 34) u118 118),Z1370⟩,⟨Z2181,(R Z5736 u96 96),Z2181,Z2181⟩,⟨Z2997,(R Z6568 u34 34),Z2997,Z2997⟩⟩,⟨⟨Z718,(R (R Z4414 u26 26) u90 90),(R Z7355 u34 34),Z718⟩,⟨Z1553,Z5274,Z1553,Z1553⟩,⟨Z2354,Z5850,Z2354,Z2354⟩,⟨Z3177,(R (R Z6683 u108 108) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z948,(R Z4778 u72 72),Z7605,Z948⟩,⟨(R u38 Z1879 38),Z5406,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2526 113),Z6136,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,Z6991,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R Z7027 u108 108),(R u65 Z20 65)⟩,⟨Z985,(R Z4803 u72 72),(R Z7632 u118 118),Z985⟩,⟨(R u38 Z1939 38),(R (R Z5430 u26 26) u90 90),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u113 Z2577 113),(R Z6194 u34 34),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3697,(R (R Z7135 u34 34) u118 118),(R u38 Z267 38)⟩,⟨(R Z1180 u88 88),(R Z4901 u72 72),Z7717,(R Z1180 u88 88)⟩,⟨Z2087,(R (R Z5574 u26 26) u90 90),Z2087,Z2087⟩,⟨Z2871,(R Z6483 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z3875,Z7241,(R u76 (R u68 Z599 68) 76)⟩,⟨(R u76 Z1430 76),Z5196,(R Z7820 u116 116),(R u76 Z1430 76)⟩,⟨(R Z2237 u108 108),Z5773,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3051 127),Z6607,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4636,Z7423,(R u79 Z751 79)⟩,⟨Z1758,Z5317,Z1758,Z1758⟩,⟨Z2381,Z5890,Z2381,Z2381⟩,⟨(R Z3227 u118 118),Z6890,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3546,Z7046,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1063,(R (R (R Z4823 u26 26) u72 72) u90 90),(R Z7651 u34 34),Z1063⟩,⟨Z2007,Z5495,Z2007,Z2007⟩,⟨Z2664,Z6231,Z2664,Z2664⟩⟩,⟨⟨(R u79 Z341 79),Z3733,(R (R Z7164 u108 108) u116 116),(R u79 Z341 79)⟩,⟨(R u24 Z1197 24),(R (R Z5105 u26 26) u90 90),(R (R Z7739 u34 34) u118 118),(R u24 Z1197 24)⟩,⟨Z2130,Z5615,Z2130,Z2130⟩,⟨(R u49 Z2926 49),Z6531,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4034 u72 72),(R Z7273 u108 108),(R u79 Z658 79)⟩,⟨Z1493,(R (R Z5222 u26 26) u90 90),(R (R Z7843 u108 108) u116 116),Z1493⟩,⟨(R Z2265 u12 12),Z5819,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3095,(R Z6635 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4688,Z7461,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1796,(R Z5341 u96 96),Z1796,Z1796⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6071,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z6910,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,Z7100,(R u65 Z126 65)⟩,⟨Z1086,(R Z4860 u72 72),(R Z7673 u108 108),Z1086⟩,⟨(R u38 Z2033 38),(R (R Z5520 u26 26) u90 90),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u113 Z2739 113),(R Z6288 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3764,Z7182,(R u65 Z447 65)⟩,⟨Z1280,Z5150,(R (R Z7756 u34 34) u116 116),Z1280⟩,⟨(R Z2157 u34 34),(R Z5713 u96 96),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2965,(R (R Z6552 u34 34) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z705,Z4302,(R Z7329 u116 116),Z705⟩,⟨Z1520,Z5248,Z1520,Z1520⟩,⟨Z2339,Z5838,Z2339,Z2339⟩,⟨(R u63 Z3138 63),(R Z6664 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z911 u90 90),(R Z4762 u72 72),(R Z7591 u34 34),(R Z911 u90 90)⟩,⟨(R (R Z1840 u4 4) u34 34),Z5379,(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,⟨(R Z2501 u108 108),Z6098,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u63 Z3270 63),(R Z6972 u34 34),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3649,(R Z7118 u34 34),(R u65 Z225 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z4884 u72 72),(R Z7690 u34 34),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2049,(R (R (R Z5541 u26 26) u90 90) u96 96),Z2049,Z2049⟩,⟨(R u63 Z2826 63),(R Z6411 u34 34),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u76 Z498 76),Z3837,Z7220,(R u76 Z498 76)⟩,⟨Z1383,Z5177,(R Z7774 u118 118),Z1383⟩,⟨(R Z2185 u108 108),(R Z5741 u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3008,Z6576,Z3008,Z3008⟩⟩,⟨⟨Z722,(R (R Z4420 u26 26) u90 90),(R (R Z7360 u34 34) u118 118),Z722⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5288,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2358,Z5855,Z2358,Z2358⟩,⟨Z3197,(R Z6690 u116 116),Z3197,Z3197⟩⟩,⟨⟨Z952,(R Z4783 u72 72),(R Z7609 u116 116),Z952⟩,⟨Z1911,Z5412,Z1911,Z1911⟩,⟨(R u113 Z2530 113),Z6144,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z6995 u34 34),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R Z7031 u116 116),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z4810 u72 72),Z7639,(R u68 Z1004 68)⟩,⟨(R u38 (R Z1946 u34 34) 38),Z5451,(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨(R u49 Z2597 49),Z6203,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3704,(R Z7147 u108 108),(R Z294 u72 72)⟩,⟨(R u24 Z1185 24),Z5060,(R (R Z7724 u108 108) u116 116),(R u24 Z1185 24)⟩,⟨Z2105,(R (R Z5579 u26 26) u90 90),Z2105,Z2105⟩,⟨Z2880,(R Z6494 u34 34),Z2880,Z2880⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z3881,(R Z7246 u118 118),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1452,Z5202,(R Z7826 u108 108),Z1452⟩,⟨Z2243,Z5777,Z2243,Z2243⟩,⟨(R u127 Z3062 127),(R Z6612 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4652,(R Z7432 u118 118),(R u79 Z755 79)⟩,⟨Z1762,Z5323,Z1762,Z1762⟩,⟨Z2390,Z6032,Z2390,Z2390⟩,⟨(R u63 Z3233 63),Z6895,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3559,(R Z7051 u118 118),(R u65 Z66 65)⟩,⟨Z1072,(R Z4828 u72 72),(R Z7655 u108 108),Z1072⟩,⟨Z2015,Z5502,Z2015,Z2015⟩,⟨Z2668,Z6252,Z2668,Z2668⟩⟩,⟨⟨(R Z349 u72 72),Z3741,(R Z7168 u118 118),(R Z349 u72 72)⟩,⟨(R u24 Z1201 24),(R (R Z5112 u26 26) u90 90),(R Z7744 u34 34),(R u24 Z1201 24)⟩,⟨Z2135,Z5647,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R Z6536 u34 34),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z671,(R (R Z4136 u26 26) u90 90),(R Z7278 u108 108),Z671⟩,⟨Z1497,(R (R Z5227 u26 26) u90 90),(R (R Z7847 u108 108) u116 116),Z1497⟩,⟨Z2300,Z5824,Z2300,Z2300⟩,⟨Z3110,(R Z6643 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4698,(R Z7472 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1808,(R Z5363 u96 96),Z1808,Z1808⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6079,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3257 127),(R Z6915 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3613,(R Z7104 u116 116),(R u65 Z130 65)⟩,⟨(R u24 Z1090 24),(R Z4864 u72 72),(R Z7678 u108 108),(R u24 Z1090 24)⟩,⟨Z2037,(R (R Z5528 u26 26) u90 90),Z2037,Z2037⟩,⟨(R Z2750 u118 118),(R Z6311 u34 34),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z455,Z3774,(R Z7186 u118 118),Z455⟩,⟨(R Z1286 u90 90),Z5155,(R (R (R Z7760 u34 34) u108 108) u116 116),(R Z1286 u90 90)⟩,⟨Z2167,(R Z5725 u96 96),Z2167,Z2167⟩,⟨Z2982,(R (R Z6558 u34 34) u116 116),Z2982,Z2982⟩⟩,⟨⟨Z710,(R (R (R Z4378 u26 26) u90 90) u96 96),Z7336,Z710⟩,⟨Z1535,(R Z5262 u96 96),Z1535,Z1535⟩,⟨Z2345,Z5842,Z2345,Z2345⟩,⟨(R u127 Z3153 127),Z6672,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4768 u72 72),(R (R Z7595 u34 34) u118 118),(R Z915 u90 90)⟩,⟨Z1845,Z5394,Z1845,Z1845⟩,⟨(R Z2505 u108 108),Z6108,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3274 63),(R Z6980 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3661,Z7122,(R u65 Z233 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z4888 u72 72),(R (R Z7695 u34 34) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2062,(R (R Z5548 u26 26) u90 90),Z2062,Z2062⟩,⟨(R u127 Z2841 127),Z6436,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z531 15),Z3848,(R Z7224 u116 116),(R u15 Z531 15)⟩,⟨Z1392,Z5182,(R Z7796 u118 118),Z1392⟩,⟨Z2189,(R Z5749 u96 96),Z2189,Z2189⟩,⟨(R Z3015 u90 90),(R Z6583 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4538 u96 96),Z7370,(R u15 Z731 15)⟩,⟨(R u24 Z1617 24),Z5295,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u38 Z2362 38),Z5859,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3202,(R Z6696 u118 118),Z3202,Z3202⟩⟩,⟨⟨Z966,(R (R Z4788 u72 72) u96 96),Z7614,Z966⟩,⟨(R Z1918 u102 102),Z5417,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2534 113),(R Z6151 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,(R (R Z6999 u34 34) u118 118),Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35672 ok35672)
