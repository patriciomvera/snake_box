import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s22797 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 837761899331797032) (lf 90117) (lf 90117)) (node (lf 1044936279962468488) (lf 1098983324385181746) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1794139) (lf 9003002007648207601732) (lf 1794139) (lf 1794139)) (lf 141304224719069)) (node (node (lf 13624254603) (lf 138546787123224) (lf 13624254603) (lf 13624254603)) (node (lf 134152768077972) (lf 9003074032256896827400) (lf 134152768077972) (lf 134152768077972)) (lf 7852630117) (lf 3162411)) (node (node (lf 10182981046450943836164) (lf 954876381975183400) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 96718788228421268288241696) (lf 7231925398996240449556) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 139104396091627) (lf 3178861)) (node (node (lf 516119) (lf 131955623100480) (lf 516119) (lf 516119)) (node (lf 131405532717255) (lf 129754720993336) (lf 131405532717255) (lf 131405532717255)) (lf 16712114405) (lf 878304193193394216))) (node (node (node (lf 873778601320824964) (lf 131953878761530) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 1053937981860438154) (lf 1098987173548294214) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 8389369947) (lf 2105535)) (node (node (lf 95118293082253) (lf 927836091707654172) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653868811560468630) (lf 127552744914956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6912794663) (lf 3326265)) (node (node (lf 14429642887) (lf 9150404810258172526636) (lf 14429642887) (lf 14429642887)) (node (lf 1026937276495052932) (lf 8560280123490093989908) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 16175194347) (lf 3539321)) (node (node (lf 270365) (lf 860285394489851912) (lf 270365) (lf 270365)) (node (lf 8929206034056162730178) (lf 115462009143366) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16577781975) (lf 113262785380406))) (node (node (node (lf 1613957) (lf 954848888546885656) (lf 1613957) (lf 1613957)) (node (lf 61026049777679) (lf 7748299118475156291592) (lf 61026049777679) (lf 61026049777679)) (lf 121510733455517) (lf 17249050873)) (node (node (lf 13892706443) (lf 131955221037084) (lf 13892706443) (lf 13892706443)) (node (lf 136351858475176) (lf 8117450174931155845132) (lf 136351858475176) (lf 136351858475176)) (lf 136905372803303) (lf 3195205)) (node (node (lf 14698127515) (lf 1117024660526923820) (lf 14698127515) (lf 14698127515)) (node (lf 1613961) (lf 11408998442) (lf 1613961) (lf 1613961)) (lf 140753663525096) (lf 107214598701110)) (node (node (lf 30239724216359) (lf 909832138022010900) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832804051) (lf 8707746006181656166450) (lf 14832804051) (lf 14832804051)) (lf 17249018089) (lf 116562058567764))) (node (node (node (lf 1188972292462395396) (lf 1135001672419213336) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 16308953267) (lf 7748434226463977652232) (lf 16308953267) (lf 16308953267)) (lf 106994141370981130044981282) (lf 3293461)) (node (node (lf 5570207763) (lf 6863008542915004121128) (lf 5570207763) (lf 5570207763)) (node (lf 33539064438813) (lf 91269397528596) (lf 33539064438813) (lf 33539064438813)) (lf 7315742795) (lf 3318163)) (node (node (lf 85837127663781805736280076) (lf 9150539923744552026166) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 6241738821) (lf 8707908131370195288106) (lf 6241738821) (lf 6241738821)) (lf 2007157) (lf 116561319460888)) (node (node (lf 1384489) (lf 1564732) (lf 1384489) (lf 1384489)) (node (lf 134704470204565) (lf 909834881834975292) (lf 134704470204565) (lf 134704470204565)) (lf 16846119099) (lf 1135026965952036954)))) (node (node (node (node (lf 155659) (lf 1116985076229275688) (lf 155659) (lf 155659)) (node (lf 58827026571307) (lf 909832140437930040) (lf 58827026571307) (lf 58827026571307)) (node (lf 121510733439179) (lf 8117513259410799607882) (lf 121510733439179) (lf 121510733439179)) (lf 1153060609606975724)) (node (node (lf 13624369291) (lf 1117009263874179096) (lf 13624369291) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 7231790286609372577804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16443580645) (lf 3326251)) (node (node (lf 10537312389) (lf 9150539916047970631720) (lf 10537312389) (lf 10537312389)) (node (lf 565315) (lf 7748461254658811691028) (lf 565315) (lf 565315)) (lf 132507057823917) (lf 3482023)) (node (node (lf 1319055) (lf 138554572243008) (lf 1319055) (lf 1319055)) (node (lf 1071978770998050958) (lf 13556596796) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16980549845) (lf 131954482937896))) (node (node (node (lf 1409392645) (lf 16107307072) (lf 1409392645) (lf 1409392645)) (node (lf 33538124898317) (lf 1062977068226936936) (lf 33538124898317) (lf 33538124898317)) (lf 8389369947) (lf 2023663)) (node (node (lf 774698310208405636) (lf 6863008536317934354460) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 66524816023607) (lf 828739301277106188) (lf 66524816023607) (lf 66524816023607)) (lf 15638257831) (lf 3506491)) (node (node (lf 10330320810210796666888) (lf 9150422824656682041388) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 14430101703) (lf 97867675353126) (lf 14430101703) (lf 14430101703)) (lf 16040943823) (lf 3416479)) (node (node (lf 10805813393) (lf 1098953083654234120) (lf 10805813393) (lf 10805813393)) (node (lf 8929206034056095482002) (lf 134153975529546) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2039929) (lf 131954483052598))) (node (node (node (lf 4764803079) (lf 92363272028184) (lf 4764803079) (lf 4764803079)) (node (lf 131403384971407) (lf 93467615510536) (lf 131403384971407) (lf 131403384971407)) (lf 121510666338460) (lf 3187075)) (node (node (lf 7600842263877932630150) (lf 9298113862040845713436) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 94905178124558541550600218) (lf 7453376395475658784780) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15638257833) (lf 3162439)) (node (node (lf 14698111115) (lf 1117005968963469358) (lf 14698111115) (lf 14698111115)) (node (lf 129207314800843) (lf 120957688315946) (lf 129207314800843) (lf 129207314800843)) (lf 7986896979) (lf 117660831580246)) (node (node (lf 96218610196615) (lf 1098983322371915796) (lf 96218610196615) (lf 96218610196615)) (node (lf 121510330785989) (lf 882806686598266936) (lf 121510330785989) (lf 121510330785989)) (lf 2056315) (lf 136353267867768))) (node (node (node (lf 92918464454789) (lf 100059853537304) (lf 92918464454789) (lf 92918464454789)) (node (lf 133602945163411) (lf 1062924286098374664) (lf 133602945163411) (lf 133602945163411)) (lf 1876163) (lf 3490073)) (node (node (lf 12013707411) (lf 9150404808059149271080) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311917) (lf 8117333085738890510356) (lf 68723839311917) (lf 68723839311917)) (lf 16846266603) (lf 3490145)) (node (node (lf 88521223348365) (lf 113262180433978) (lf 88521223348365) (lf 88521223348365)) (node (lf 6241738765) (lf 115460666966066) (lf 6241738765) (lf 6241738765)) (lf 112434676557187077582389332) (lf 136352529055768)) (node (node (lf 57728185999369) (lf 13557555274) (lf 57728185999369) (lf 57728185999369)) (node (lf 1540295949585793046) (lf 1098989367538040892) (lf 1540295949585793046) (lf 1540295949585793046)) (lf 70926889558077) (lf 94567664025624)))) (node (node (node (node (lf 1204357) (lf 954857688666898476) (lf 1204357) (lf 1204357)) (node (lf 96218878664843) (lf 1098983324787834936) (lf 96218878664843) (lf 96218878664843)) (node (lf 9224371956933029675210) (lf 9003002015344788996178) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1153060609204256988)) (node (node (lf 1946263557) (lf 6346436651858344083484) (lf 1946263557) (lf 1946263557)) (node (lf 135802102669479) (lf 7231889365801174908940) (lf 135802102669479) (lf 135802102669479)) (lf 1941733) (lf 3162419)) (node (node (lf 1237015) (lf 9298140890235679752232) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 8117450179329202356244) (lf 1614019) (lf 1614019)) (lf 9298240007368016167084) (lf 3277173)) (node (node (lf 1564827) (lf 136355549659256) (lf 1564827) (lf 1564827)) (node (lf 63228026216531) (lf 15838576700) (lf 63228026216531) (lf 63228026216531)) (lf 8121147447) (lf 954870334929666092))) (node (node (node (lf 10000343173) (lf 16107815056) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059404) (lf 7231754255613330292744) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 6241820701) (lf 9445859000902036996286)) (node (node (lf 1171471) (lf 1080966175619760156) (lf 1171471) (lf 1171471)) (node (lf 35737953443865) (lf 8117396131735627300876) (lf 35737953443865) (lf 35737953443865)) (lf 16577781927) (lf 3350935)) (node (node (lf 1269787) (lf 131952938582060) (lf 1269787) (lf 1269787)) (node (lf 14430036103) (lf 108862791794726) (lf 14430036103) (lf 14430036103)) (lf 16040714415) (lf 3408255)) (node (node (lf 417827) (lf 1062972117002059788) (lf 417827) (lf 417827)) (node (lf 51132995624981) (lf 134154512400466) (lf 51132995624981) (lf 51132995624981)) (lf 13872528070710259417144) (lf 954870335869190202))) (node (node (node (lf 11208302727) (lf 1116985074618007576) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 9002776794681489833992) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1827031) (lf 3293443)) (node (node (lf 720655664502898824) (lf 6862963506918730334248) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 855786745484361882) (lf 8707773006888699510796) (lf 855786745484361882) (lf 855786745484361882)) (lf 15638241449) (lf 3342663)) (node (node (lf 33537051025429) (lf 9297996782744185028662) (lf 33537051025429) (lf 33537051025429)) (node (lf 981897982089117834) (lf 7305793452179133595690) (lf 981897982089117834) (lf 981897982089117834)) (lf 16443662547) (lf 138551552508028)) (node (node (lf 100617059360903) (lf 105014769451050) (lf 100617059360903) (lf 100617059360903)) (node (lf 14832804037) (lf 8117450199120411656248) (lf 14832804037) (lf 14832804037)) (lf 16980599027) (lf 131955624009812))) (node (node (node (lf 1138699) (lf 1116992771199516696) (lf 1138699) (lf 1138699)) (node (lf 12416606357) (lf 8707745983091911983112) (lf 12416606357) (lf 12416606357)) (lf 1990891) (lf 3359007)) (node (node (lf 12013756563) (lf 7822257249148155150376) (lf 12013756563) (lf 12013756563)) (node (lf 532543) (lf 107762072190996) (lf 532543) (lf 532543)) (lf 16040943787) (lf 3195235)) (node (node (lf 720662262378037388) (lf 1117005969768775738) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 565261) (lf 134152364916786) (lf 565261) (lf 565261)) (lf 139104933028083) (lf 113262785167388)) (node (node (lf 11342766217) (lf 14967079004) (lf 11342766217) (lf 11342766217)) (node (lf 16577650887) (lf 8560199085085080240196) (lf 16577650887) (lf 16577650887)) (lf 68726792364093) (lf 136349106503704)))) (node (node (node (node (lf 1597575) (lf 100065222328374) (lf 1597575) (lf 1597575)) (node (lf 102816082649227) (lf 891820491177246788) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956382669815962) (lf 9003074085033454960744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14093889000144529899582)) (node (node (lf 95117487743115) (lf 7822176177757792567324) (lf 95117487743115) (lf 95117487743115)) (node (lf 7010591510958326464662) (lf 107761535320076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1892455) (lf 3309875)) (node (node (lf 5838921751) (lf 6863008545114027376684) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 8117477200926966628372) (lf 1613893) (lf 1613893)) (lf 1135039063399366828) (lf 3375481)) (node (node (lf 8191210140627507527822) (lf 1135039061720793172) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605361361107) (lf 120959433146436) (lf 133605361361107) (lf 133605361361107)) (lf 16712130775) (lf 981891932828155950))) (node (node (node (lf 1155205) (lf 136355549151352) (lf 1155205) (lf 1155205)) (node (lf 130303739125901) (lf 8707493781512778776584) (lf 130303739125901) (lf 130303739125901)) (lf 8389369941) (lf 8658067521)) (node (node (lf 9731956871) (lf 954848888547180572) (lf 9731956871) (lf 9731956871)) (node (lf 11511308765289750265880) (lf 1062926485121630220) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1621353597059760168) (lf 3506497)) (node (node (lf 6107389979) (lf 1117005968829251628) (lf 6107389979) (lf 6107389979)) (node (lf 1908935) (lf 134151559610406) (lf 1908935) (lf 1908935)) (lf 1153054011731837160) (lf 138551552344099)) (node (node (lf 1417349) (lf 860285395295158292) (lf 1417349) (lf 1417349)) (node (lf 64327672045637) (lf 129757942218856) (lf 64327672045637) (lf 64327672045637)) (lf 16712130745) (lf 1135014320964337722))) (node (node (node (lf 11208417415) (lf 94562295316504) (lf 11208417415) (lf 11208417415)) (node (lf 11289920813158002606098) (lf 107761266884616) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 876645) (lf 3326217)) (node (node (lf 87970662154376) (lf 1080958479843557416) (lf 87970662154376) (lf 87970662154376)) (node (lf 9224227823600260169882) (lf 8707854071681992327180) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16712016041) (lf 3408215)) (node (node (lf 51131384569877) (lf 1116992771199598646) (lf 51131384569877) (lf 51131384569877)) (node (lf 614469) (lf 8560172049193664806954) (lf 614469) (lf 614469)) (lf 16846315731) (lf 107214061027352)) (node (node (lf 1035927981531660455) (lf 1044940128319766570) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 14295802005) (lf 8707773031077955321912) (lf 14295802005) (lf 14295802005)) (lf 16846315739) (lf 131955758227542))) (node (node (node (lf 5033517067) (lf 13824950296) (lf 5033517067) (lf 5033517067)) (node (lf 16443138197) (lf 9002956938666584981512) (lf 16443138197) (lf 16443138197)) (lf 1876069) (lf 3162407)) (node (node (lf 1220629) (lf 954855485616947240) (lf 1220629) (lf 1220629)) (node (lf 1564859) (lf 120956211920916) (lf 1564859) (lf 1564859)) (lf 9224444023324234301610) (lf 3178857)) (node (node (lf 990878240020267148) (lf 116562057658432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 7315628101) (lf 111063023042616) (lf 7315628101) (lf 7315628101)) (lf 16443662549) (lf 131954482839580)) (node (node (lf 128104447402121) (lf 860288695843356722) (lf 128104447402121) (lf 128104447402121)) (node (lf 1761493) (lf 8707809066472044118084) (lf 1761493) (lf 1761493)) (lf 139105067245805) (lf 85771571167260))))) (node (node (node (node (node (lf 155653) (lf 92368640933928) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 105015708975160) (lf 1400875) (lf 1400875)) (node (lf 51133398278219) (lf 8707908145663846449220) (lf 51133398278219) (lf 51133398278219)) (lf 141304224653533)) (node (node (lf 11476787339) (lf 16107814936) (lf 11476787339) (lf 11476787339)) (node (lf 1499191) (lf 6272559594774731063308) (lf 1499191) (lf 1499191)) (lf 7315693637) (lf 3244331)) (node (node (lf 10537312403) (lf 131955221135400) (lf 10537312403) (lf 10537312403)) (node (lf 11806492703664705601568) (lf 7453286327881157722132) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 132507057873069) (lf 3244397)) (node (node (lf 10551816850932691550222) (lf 1117009263874179136) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 113813078204559) (lf 134152767569976) (lf 113813078204559) (lf 113813078204559)) (lf 16712114389) (lf 107213658521640))) (node (node (node (lf 872488965) (lf 1135009370343440442) (lf 872488965) (lf 872488965)) (node (lf 1053944578930204810) (lf 1098989372571549770) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 6241869853) (lf 2056439)) (node (node (lf 95118293049477) (lf 7822194192156302082076) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515577) (lf 129751768203276) (lf 1515577) (lf 1515577)) (lf 16040927463) (lf 3359035)) (node (node (lf 14429905047) (lf 837764092986343468) (lf 14429905047) (lf 14429905047)) (node (lf 1630279) (lf 9003001981259928535060) (lf 1630279) (lf 1630279)) (lf 16175194343) (lf 3187075)) (node (node (lf 4362346521) (lf 860288693024784392) (lf 4362346521) (lf 4362346521)) (node (lf 8043744303020015894674) (lf 129755660517446) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577781943) (lf 954870335600754742))) (node (node (node (lf 1105927) (lf 774711497837576216) (lf 1105927) (lf 1105927)) (node (lf 11142328850567594852366) (lf 8707529810309797806088) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 139103053766813) (lf 17249050865)) (node (node (lf 11745222791) (lf 1135020366265024540) (lf 11745222791) (lf 11745222791)) (node (lf 1531963) (lf 8560172032700990390284) (lf 1531963) (lf 1531963)) (lf 16175145191) (lf 3260741)) (node (node (lf 12550627475) (lf 1135039059036438572) (lf 12550627475) (lf 12550627475)) (node (lf 1908873) (lf 107763548586026) (lf 1908873) (lf 1908873)) (lf 1990771) (lf 13087408192)) (node (node (lf 88859811084653856798556166) (lf 945860935041040404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295916741) (lf 8707809056576439468082) (lf 14295916741) (lf 14295916741)) (lf 17249018041) (lf 117661570195542))) (node (node (node (lf 9740061028098481635332) (lf 819750793317302296) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550824083) (lf 8707664918298619166728) (lf 12550824083) (lf 12550824083)) (lf 1892581) (lf 3326229)) (node (node (lf 5570453523) (lf 819747495453573160) (lf 5570453523) (lf 5570453523)) (node (lf 68723570860077) (lf 93468420816916) (lf 68723570860077) (lf 68723570860077)) (lf 7315742763) (lf 3375457)) (node (node (lf 86322065875085) (lf 9298113876334496874550) (lf 86322065875085) (lf 86322065875085)) (node (lf 7315480645) (lf 101167015591986) (lf 7315480645) (lf 7315480645)) (lf 68727597867123) (lf 117660831105048)) (node (node (lf 31338833174537) (lf 13154902084) (lf 31338833174537) (lf 31338833174537)) (node (lf 9003002017000365523092) (lf 990899676335603772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2072701) (lf 138554572824700)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134999474738790440) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747488267) (lf 945860937456959544) (lf 32438747488267) (lf 32438747488267)) (node (lf 138003542139091) (lf 8707854105766852788298) (lf 138003542139091) (lf 138003542139091)) (lf 1153060609606975708)) (node (node (lf 13624500363) (lf 1135023662652096536) (lf 13624500363) (lf 13624500363)) (node (lf 101717107957927) (lf 7748299120674179547148) (lf 101717107957927) (lf 101717107957927)) (lf 1908965) (lf 3375405)) (node (node (lf 117108525670533) (lf 9298113868637915480104) (lf 117108525670533) (lf 117108525670533)) (node (lf 581699) (lf 9002839851673342902292) (lf 581699) (lf 581699)) (lf 139104396091565) (lf 3178869)) (node (node (lf 1564833) (lf 1135043453861691456) (lf 1564833) (lf 1564833)) (node (lf 1071978770998018190) (lf 14093533244) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 9298276040563618513108) (lf 1116999921246863400))) (node (node (node (lf 4630618117) (lf 136349106503744) (lf 4630618117) (lf 4630618117)) (node (lf 59927477723179) (lf 1099005865245966440) (lf 59927477723179) (lf 59927477723179)) (lf 6241869853) (lf 2023615)) (node (node (lf 774704907479523466) (lf 7822239228152575868956) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 31339772715033) (lf 7231952416195958210572) (lf 31339772715033) (lf 31339772715033)) (lf 16040911047) (lf 3178813)) (node (node (lf 10330428900450345598996) (lf 9297996777246626889772) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 15503843527) (lf 101166210285606) (lf 15503843527) (lf 15503843527)) (lf 16040943791) (lf 3539325)) (node (node (lf 10805805200) (lf 1098983321566609416) (lf 10805805200) (lf 10805805200)) (node (lf 1744981) (lf 120960372670546) (lf 1744981) (lf 1744981)) (lf 66528306077753) (lf 1116999922186387510))) (node (node (node (lf 4765048839) (lf 113260972277784) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 7231889363602151653384) (lf 855780147877691534) (lf 855780147877691534)) (lf 138553297944732) (lf 3195139)) (node (node (lf 79724190736521) (lf 9298140883638609985564) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816351084699) (lf 9002902897670079692812) (lf 102816351084699) (lf 102816351084699)) (lf 16175145189) (lf 3211591)) (node (node (lf 14698373275) (lf 1080980470479093806) (lf 14698373275) (lf 14698373275)) (node (lf 120410416439435) (lf 127554758180906) (lf 120410416439435) (lf 120410416439435)) (lf 7718199347) (lf 119859854835802)) (node (node (lf 127005338443943) (lf 12819152934) (lf 127005338443943) (lf 127005338443943)) (node (lf 134705007206611) (lf 909828284765143096) (lf 134705007206611) (lf 134705007206611)) (lf 8389615707) (lf 138552291123324))) (node (node (node (lf 9731907717) (lf 113261911916568) (lf 9731907717) (lf 9731907717)) (node (lf 133603213598867) (lf 7453367386077380771848) (lf 133603213598867) (lf 133603213598867)) (lf 1925351) (lf 3391773)) (node (node (lf 14161191059) (lf 9297978760649094119464) (lf 14161191059) (lf 14161191059)) (node (lf 68723839311901) (lf 97866467393556) (lf 68723839311901) (lf 68723839311901)) (lf 15906726091) (lf 3514795)) (node (node (lf 121506840682645) (lf 131953878106170) (lf 121506840682645) (lf 121506840682645)) (node (lf 7315480589) (lf 120958225186866) (lf 7315480589) (lf 7315480589)) (lf 13724918087124272316500) (lf 138551552344088)) (node (node (lf 1333096278779019272) (lf 14966931530) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 14430134471) (lf 1062970465587003452) (lf 14430134471) (lf 14430134471)) (lf 68727329366109) (lf 100065222246424)))) (node (node (node (node (lf 1597573) (lf 131952939237420) (lf 1597573) (lf 1597573)) (node (lf 129204361732267) (lf 107764957872188) (lf 129204361732267) (lf 129204361732267)) (node (lf 8191345281055680184474) (lf 8707908153360427843666) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 1056887)) (node (node (lf 3020136461) (lf 6862945485923151052828) (lf 3020136461) (lf 3020136461)) (node (lf 135802102669463) (lf 97865930522636) (lf 135802102669463) (lf 135802102669463)) (lf 16443547845) (lf 3195187)) (node (node (lf 1677910035) (lf 1117024660258488360) (lf 1677910035) (lf 1677910035)) (node (lf 1630403) (lf 8560172037099036901396) (lf 1630403) (lf 1630403)) (lf 1080994218402152620) (lf 3309941)) (node (node (lf 1826971) (lf 1080981572540874836) (lf 1826971) (lf 1826971)) (node (lf 50033618214931) (lf 16375513148) (lf 50033618214931) (lf 50033618214931)) (lf 7986667575) (lf 981891932693938220))) (node (node (node (lf 1122437) (lf 136353267449976) (lf 1122437) (lf 1122437)) (node (lf 1351139265865949196) (lf 7453115184498247565320) (lf 1351139265865949196) (lf 1351139265865949196)) (lf 1024093) (lf 2105473)) (node (node (lf 3154239499) (lf 9150422815860589019164) (lf 3154239499) (lf 3154239499)) (node (lf 66524816023593) (lf 8560117989505461846028) (lf 66524816023593) (lf 66524816023593)) (lf 15503777959) (lf 3408193)) (node (node (lf 3959660571) (lf 1116987273641459756) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 115459861659686) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8855513644349823500462) (lf 3506559)) (node (node (lf 1417385) (lf 1098983321835044876) (lf 1417385) (lf 1417385)) (node (lf 64327135158341) (lf 127558113624156) (lf 64327135158341) (lf 64327135158341)) (lf 13872528070710125199416) (lf 963877535123947578))) (node (node (node (lf 13355786375) (lf 1134999473395925016) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 97865662087176) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1827023) (lf 3350935)) (node (node (lf 79724123619464) (lf 774711499179786280) (lf 79724123619464) (lf 79724123619464)) (node (lf 1126004372998078634) (lf 8560235083095773691916) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 16712081641) (lf 3162451)) (node (node (lf 33537319477269) (lf 113261911998518) (lf 33537319477269) (lf 33537319477269)) (node (lf 1053955576127045770) (lf 7453367404769078444074) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16443662515) (lf 107212852920344)) (node (node (lf 127005875364007) (lf 882810541734133802) (lf 127005875364007) (lf 127005875364007)) (node (lf 16443482325) (lf 8707746009480191049784) (lf 16443482325) (lf 16443482325)) (lf 16980599019) (lf 1117009268907638868))) (node (node (node (lf 2885787659) (lf 1135007169977434136) (lf 2885787659) (lf 2885787659)) (node (lf 16443187379) (lf 9002893888271801679880) (lf 16443187379) (lf 16443187379)) (lf 1925315) (lf 3440927)) (node (node (lf 14161240211) (lf 1080966176425066536) (lf 14161240211) (lf 14161240211)) (node (lf 516155) (lf 108861583835156) (lf 516155) (lf 516155)) (lf 16846250187) (lf 3260771)) (node (node (lf 8117288054694580748428) (lf 8043735281518988918842) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 893021) (lf 12348522552) (lf 893021) (lf 893021)) (lf 16712114419) (lf 954870333855924252)) (node (node (lf 15637749927) (lf 15570821224) (lf 15637749927) (lf 15637749927)) (node (lf 14430036119) (lf 8707773037675025088580) (lf 14430036119) (lf 14430036119)) (lf 114852675792889672658419804) (lf 756690508969213980)))) (node (node (node (node (lf 1204363) (lf 131953610326070) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 1044942878508122180) (lf 129205167055019) (lf 129205167055019)) (lf 1810525) (lf 2105595)) (node (node (lf 95118293049483) (lf 1080956280014962716) (lf 95118293049483) (lf 95118293049483)) (node (lf 9076653869361651925158) (lf 111060070252556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7449944167) (lf 3326259)) (node (node (lf 12282159251) (lf 819749694476828716) (lf 12282159251) (lf 12282159251)) (node (lf 11953940565910645915652) (lf 8117513229723985657876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1957999) (lf 3424633)) (node (node (lf 1318945) (lf 860268901815189512) (lf 1318945) (lf 1318945)) (node (lf 120410819158163) (lf 127556503011396) (lf 120410819158163) (lf 120410819158163)) (lf 16712130743) (lf 131954482987054))) (node (node (node (lf 13221601413) (lf 138554572406908) (lf 13221601413) (lf 13221601413)) (node (lf 15906218125) (lf 9002641686692668473352) (lf 15906218125) (lf 15906218125)) (lf 6241820701) (lf 1056889)) (node (node (lf 11745239183) (lf 131951864840220) (lf 11745239183) (lf 11745239183)) (node (lf 12416639145) (lf 7305793435686459179020) (lf 12416639145) (lf 12416639145)) (lf 13282196222757368004648) (lf 3522881)) (node (node (lf 10537361555) (lf 1135020367338766380) (lf 10537361555) (lf 10537361555)) (node (lf 1630345) (lf 7748515307749944885286) (lf 1630345) (lf 1630345)) (lf 132507124990184) (lf 13087408152)) (node (node (lf 1876141) (lf 860288693830090772) (lf 1876141) (lf 1876141)) (node (lf 51132995510293) (lf 134155988795496) (lf 51132995510293) (lf 51132995510293)) (lf 17249018101) (lf 13826023488))) (node (node (node (lf 13356032135) (lf 954857684640038936) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357025861650) (lf 127552476479496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 942181) (lf 3293453)) (node (node (lf 1204243) (lf 9150359772062875484200) (lf 1204243) (lf 1204243)) (node (lf 35738222026797) (lf 8707908114877520871436) (lf 35738222026797) (lf 35738222026797)) (lf 9150666052579048063144) (lf 3424599)) (node (node (lf 51131384569869) (lf 1135007169977516086) (lf 51131384569869) (lf 51131384569869)) (node (lf 761931) (lf 8707746001783609655338) (lf 761931) (lf 761931)) (lf 16846315699) (lf 107214597963800)) (node (node (lf 1035923583082487942) (lf 1098983323848310826) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16443416725) (lf 9002956965054864048184) (lf 16443416725) (lf 16443416725)) (lf 16846315707) (lf 1135024766928781398))) (node (node (node (lf 9597722763) (lf 116553870213144) (lf 9597722763) (lf 9597722763)) (node (lf 1515669) (lf 8707854069482969071624) (lf 1515669) (lf 1515669)) (lf 7315726437) (lf 3309863)) (node (node (lf 46731190542357) (lf 131952670146600) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564855) (lf 127553281785876) (lf 1564855) (lf 1564855)) (lf 1941613) (lf 3211625)) (node (node (lf 990879889489035404) (lf 16107814976) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6241689613) (lf 115461069619256) (lf 6241689613) (lf 6241689613)) (lf 139104933028069) (lf 1116999920441557020)) (node (node (lf 12416524425) (lf 882810542271004722) (lf 12416524425) (lf 12416524425)) (node (lf 2040023) (lf 9002956971651933814852) (lf 2040023) (lf 2040023)) (lf 139105067245789) (lf 954848892573876252))))) (node (node (node (node (node (lf 286725) (lf 113260973129768) (lf 286725) (lf 286725)) (node (lf 32438747504683) (lf 882810542673657912) (lf 32438747504683) (lf 32438747504683)) (node (lf 12765696388745191374874) (lf 9003056050843736145988) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 139104664527069)) (node (node (lf 13624270987) (lf 136353267253272) (lf 13624270987) (lf 13624270987)) (node (lf 31339772796967) (lf 81373255860236) (lf 31339772796967) (lf 31339772796967)) (lf 7852564549) (lf 3260715)) (node (node (lf 117108525670547) (lf 1117005968560816168) (lf 117108525670547) (lf 117108525670547)) (node (lf 11806492703664705568800) (lf 8117369114535909539860) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 139104127639725) (lf 3211631)) (node (node (lf 1319067) (lf 1135023662652096576) (lf 1319067) (lf 1319067)) (node (lf 1071978770998051014) (lf 13153894460) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 139104664461525) (lf 113262785265704))) (node (node (node (lf 1409359877) (lf 13825605696) (lf 1409359877) (lf 1409359877)) (node (lf 1053944579064422538) (lf 1098993770618060882) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 6241869909) (lf 2056431)) (node (node (lf 6346382602072256233604) (lf 1080958479038251036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737953558569) (lf 134149814779916) (lf 35737953558569) (lf 35737953558569)) (lf 16577798375) (lf 3391803)) (node (node (lf 963870385950048390) (lf 7822257251347178405932) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1468229558381068294) (lf 9003056024455457079316) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 16175194319) (lf 3219847)) (node (node (lf 270361) (lf 882810539452432392) (lf 270361) (lf 270361)) (node (lf 8929188018558074372242) (lf 120959835799626) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577650871) (lf 963877534855512118))) (node (node (node (lf 1006706695) (lf 819747494782369816) (lf 1006706695) (lf 1006706695)) (node (lf 96218744414351) (lf 9002677715489687502856) (lf 96218744414351) (lf 96218744414351)) (lf 139103053717661) (lf 17249018097)) (node (node (lf 13892706439) (lf 8043735265026314502172) (lf 13892706439) (lf 13892706439)) (node (lf 33539064487979) (lf 8707745985290935238668) (lf 33539064487979) (lf 33539064487979)) (lf 16712016103) (lf 3293509)) (node (node (lf 14698111123) (lf 9298276000423524368428) (lf 14698111123) (lf 14698111123)) (node (lf 127556637982856) (lf 111062083518506) (lf 127556637982856) (lf 127556637982856)) (lf 7852679251) (lf 13826023568)) (node (node (lf 88859811120682653817520134) (lf 990896931314827284) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16443416787) (lf 8707854092572713254962) (lf 16443416787) (lf 16443416787)) (lf 16712016057) (lf 119860593451098))) (node (node (node (lf 92918464454791) (lf 95661806960664) (lf 92918464454791) (lf 92918464454791)) (node (lf 16308986035) (lf 9002812823478508863496) (lf 16308986035) (lf 16308986035)) (lf 1925349) (lf 3375385)) (node (node (lf 10134659219) (lf 7822239234749645635624) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860061) (lf 7231889370199221420052) (lf 68723570860061) (lf 68723570860061)) (lf 7181262891) (lf 3408225)) (node (node (lf 121506572230805) (lf 1117024661198012470) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033730061) (lf 11945869362) (lf 5033730061) (lf 5033730061)) (lf 68727597867109) (lf 119859854393368)) (node (node (lf 57728185999399) (lf 14966882372) (lf 57728185999399) (lf 57728185999399)) (node (lf 1761367) (lf 1098986069003108412) (lf 1761367) (lf 1761367)) (lf 68727732084845) (lf 1135043458626453624)))) (node (node (node (node (lf 1106053) (lf 94567664189484) (lf 1106053) (lf 1106053)) (node (lf 90068884532266470469812234) (lf 990896933730746424) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 138003542139083) (lf 9003002010946742485066) (lf 138003542139083) (lf 138003542139083)) (lf 1153060609606910172)) (node (node (lf 7453250302387237781643) (lf 136355548954648) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101717107957911) (lf 9002677717688710758412) (lf 101717107957911) (lf 101717107957911)) (lf 16443613413) (lf 3457325)) (node (node (lf 14295474325) (lf 1080981569588084776) (lf 14295474325) (lf 14295474325)) (node (lf 614467) (lf 990873288056471572) (lf 614467) (lf 614467)) (lf 139104127590573) (lf 3195253)) (node (node (lf 1269911) (lf 131955624099924) (lf 1269911) (lf 1269911)) (node (lf 8781650092016033906830) (lf 14764703804) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 2023543) (lf 1135014319756378152))) (node (node (node (lf 4630683653) (lf 138548129792064) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964941) (lf 6272523563778688778248) (lf 59926403964941) (lf 59926403964941)) (lf 761941) (lf 1958111)) (node (node (lf 774704907278172292) (lf 837755296893321244) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 66524279136297) (lf 7453313345080875483148) (lf 66524279136297) (lf 66524279136297)) (lf 16040911015) (lf 3277117)) (node (node (lf 10330428900450345598984) (lf 113261240909868) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 13893165191) (lf 11140562982) (lf 13893165191) (lf 13893165191)) (lf 16040911055) (lf 3359103)) (node (node (lf 319523) (lf 12818939916) (lf 319523) (lf 319523)) (node (lf 51132995625029) (lf 127557442535506) (lf 51132995625029) (lf 51132995625029)) (lf 13872528070710259515448) (lf 1135014320695902262))) (node (node (node (lf 9597689991) (lf 954855485616750616) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260774) (lf 8117333079141820743688) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 138553297895580) (lf 3219847)) (node (node (lf 88520417976457) (lf 1135039057962696732) (lf 88520417976457) (lf 88520417976457)) (node (lf 138001260109995) (lf 8117477196528920117260) (lf 138001260109995) (lf 138001260109995)) (lf 16712016101) (lf 3260743)) (node (node (lf 8043618171440365453450) (lf 837769590544482358) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129206509461643) (lf 129753781469226) (lf 129206509461643) (lf 129206509461643)) (lf 16577896691) (lf 16107724944)) (node (node (lf 100616656707719) (lf 12819185706) (lf 100616656707719) (lf 100616656707719)) (node (lf 121510330785941) (lf 7453367412465659838520) (lf 121510330785941) (lf 121510330785941)) (lf 8389615675) (lf 963886881576763476))) (node (node (node (lf 11342585993) (lf 954863182198259736) (lf 11342585993) (lf 11342585993)) (node (lf 1089973376620322962) (lf 7748515291257270468616) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1990887) (lf 3490077)) (node (node (lf 12013723795) (lf 837761893963087912) (lf 12013723795) (lf 12013723795)) (node (lf 68723570745373) (lf 101165002326036) (lf 68723570745373) (lf 68723570745373)) (lf 15906726059) (lf 3539297)) (node (node (lf 121506840682637) (lf 1116994970222854202) (lf 121506840682637) (lf 121506840682637)) (node (lf 761925) (lf 127555295051826) (lf 761925) (lf 761925)) (lf 13724936101522781798484) (lf 878301993364799516)) (node (node (lf 1333122668064743462) (lf 14094426194) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 16577650899) (lf 8707755023276515573828) (lf 16577650899) (lf 16577650899)) (lf 68727329366077) (lf 9664200728)))) (node (node (node (node (lf 1138823) (lf 1116987275252531244) (lf 1138823) (lf 1138823)) (node (lf 102815948431499) (lf 127556167467068) (lf 102815948431499) (lf 102815948431499)) (node (lf 9224371956933029675162) (lf 9003056058540317540434) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1056879)) (node (node (lf 9887652997285959254020) (lf 756690503600504860) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 135801968418983) (lf 101164465455116) (lf 135801968418983) (lf 135801968418983)) (lf 2007269) (lf 3227955)) (node (node (lf 3691192343) (lf 1135039058768003112) (lf 3691192343) (lf 3691192343)) (node (lf 1663171) (lf 8707745989688981749780) (lf 1663171) (lf 1663171)) (lf 1135039063399415980) (lf 3342709)) (node (node (lf 1237135) (lf 9298140914424935563348) (lf 1237135) (lf 1237135)) (node (lf 102158438002440724053245970) (lf 111063828348996) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16712130803) (lf 131954482970668))) (node (node (node (lf 13221568645) (lf 131955623592020) (lf 13221568645) (lf 13221568645)) (node (lf 11611234445) (lf 7748263089678137262088) (lf 11611234445) (lf 11611234445)) (lf 761885) (lf 8658067577)) (node (node (lf 3154239495) (lf 9297996768450533867548) (lf 3154239495) (lf 3154239495)) (node (lf 66524816023577) (lf 8707691942095406694412) (lf 66524816023577) (lf 66524816023577)) (lf 9076870068535266164902) (lf 3440961)) (node (node (lf 6107144219) (lf 1135001672419377196) (lf 6107144219) (lf 6107144219)) (node (lf 1630405) (lf 127554489745446) (lf 1630405) (lf 1630405)) (lf 132507192107241) (lf 107212852977692)) (node (node (lf 1384581) (lf 860280997248581652) (lf 1384581) (lf 1384581)) (node (lf 46734814781461) (lf 129757136912476) (lf 46734814781461) (lf 46734814781461)) (lf 16712130805) (lf 981891933633462330))) (node (node (node (lf 11208351879) (lf 819749693805658136) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 101164197019656) (lf 1466419) (lf 1466419)) (lf 193522637176864) (lf 3211529)) (node (node (lf 87970662170764) (lf 927836092512960552) (lf 87970662170764) (lf 87970662170764)) (node (lf 1126004372998078618) (lf 9002956940865608237068) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 136905372803241) (lf 3277139)) (node (node (lf 33537050976269) (lf 954863182198341686) (lf 33537050976269) (lf 33537050976269)) (node (lf 1053962173196812426) (lf 7748515309948968140842) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577880275) (lf 107213658325016)) (node (node (lf 127005875298439) (lf 909832139498405930) (lf 127005875298439) (lf 127005875298439)) (node (lf 14832803989) (lf 9002893914660080746552) (lf 14832803989) (lf 14832803989)) (lf 16980599003) (lf 1135023667417153620))) (node (node (node (lf 5033271307) (lf 102258876825624) (lf 5033271307) (lf 5033271307)) (node (lf 1466517) (lf 8707773004689676255240) (lf 1466517) (lf 1466517)) (lf 1990851) (lf 3490079)) (node (node (lf 14161436819) (lf 9297996775047603634216) (lf 14161436819) (lf 14161436819)) (node (lf 516151) (lf 111060607123476) (lf 516151) (lf 516151)) (lf 16846250155) (lf 3309923)) (node (node (lf 990879889489084564) (lf 1135039059975962682) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 761869) (lf 107764488110136) (lf 761869) (lf 761869)) (lf 139104664576213) (lf 963877533110681628)) (node (node (lf 101716168335497) (lf 15839256684) (lf 101716168335497) (lf 101716168335497)) (node (lf 135804116066455) (lf 8117513256112264724548) (lf 135804116066455) (lf 135804116066455)) (lf 114852675792889672658288700) (lf 774704907478728732)))) (node (node (node (node (lf 1597579) (lf 1116992772810670134) (lf 1597579) (lf 1597579)) (node (lf 837765199746654346) (lf 1098986074036666436) (lf 837765199746654346) (lf 837765199746654346)) (lf 6241869909) (lf 2105591)) (node (node (lf 86321394720901) (lf 9297915703657241051164) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653869361651925142) (lf 115458116829196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7047274567) (lf 3359031)) (node (node (lf 14429642899) (lf 7822239236948668891180) (lf 14429642899) (lf 14429642899)) (node (lf 15369674949) (lf 8560235087493820203028) (lf 15369674949) (lf 15369674949)) (lf 7449960495) (lf 3449251)) (node (node (lf 2214830105) (lf 860280996443275272) (lf 2214830105) (lf 2214830105)) (node (lf 133605361377491) (lf 129755526299716) (lf 133605361377491) (lf 133605361377491)) (lf 16577880279) (lf 1135014320159031342))) (node (node (node (lf 1220741) (lf 774704900767711256) (lf 1220741) (lf 1220741)) (node (lf 129753983303820) (lf 81372987424776) (lf 129753983303820) (lf 129753983303820)) (lf 8389369885) (lf 8658034753)) (node (node (lf 13892722831) (lf 1116978477548437532) (lf 13892722831) (lf 13892722831)) (node (lf 16711622839) (lf 7453367388276404027404) (lf 16711622839) (lf 16711622839)) (lf 1621361843598311464) (lf 3547567)) (node (node (lf 10537361547) (lf 1080980470344876076) (lf 10537361547) (lf 10537361547)) (node (lf 15637995657) (lf 8707745999584586399782) (lf 15637995657) (lf 15637995657)) (lf 140753663541484) (lf 107212853870620)) (node (node (lf 125355869667460) (lf 105013293056020) (lf 125355869667460) (lf 125355869667460)) (node (lf 64327672045589) (lf 134156257230956) (lf 64327672045589) (lf 64327672045589)) (lf 16712114409) (lf 116561319460928))) (node (node (node (lf 7305658333200028598407) (lf 131952938418200) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12550856883) (lf 129751499767816) (lf 12550856883) (lf 12550856883)) (lf 942187) (lf 3178773)) (node (node (lf 1812111379) (lf 9297933724652820332584) (lf 1812111379) (lf 1812111379)) (node (lf 35738222026781) (lf 9003056020057410568204) (lf 35738222026781) (lf 35738222026781)) (lf 1925227) (lf 3359067)) (node (node (lf 85837127537679366701088780) (lf 1117005969500340278) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 893003) (lf 8707809052178392956970) (lf 893003) (lf 893003)) (lf 16309182643) (lf 13086752792)) (node (node (lf 1035927981128999046) (lf 12819251250) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 134705007206597) (lf 8707854095871248138296) (lf 134705007206597) (lf 134705007206597)) (lf 16846250203) (lf 131956026663002))) (node (node (node (lf 10403029131) (lf 16106651672) (lf 10403029131) (lf 10403029131)) (node (lf 2007225) (lf 9003001974662858768392) (lf 2007225) (lf 2007225)) (lf 7852597349) (lf 3424553)) (node (node (lf 10182728842672787832836) (lf 1116985074618204200) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564847) (lf 129752305074196) (lf 1564847) (lf 1564847)) (lf 8389500973) (lf 3309929)) (node (node (lf 270359) (lf 136353267253312) (lf 270359) (lf 270359)) (node (lf 7315431437) (lf 120958627840056) (lf 7315431437) (lf 7315431437)) (lf 139104933028053) (lf 1135014318951071772)) (node (node (lf 15637881001) (lf 891817741525762098) (lf 15637881001) (lf 15637881001)) (node (lf 2040021) (lf 8560280149878373056580) (lf 2040021) (lf 2040021)) (lf 139105067180253) (lf 131951865495580))))) (node (node (node (node (node (lf 155655) (lf 131952670801960) (lf 155655) (lf 155655)) (node (lf 25841543503883) (lf 891817741928415288) (lf 25841543503883) (lf 25841543503883)) (node (lf 12765696388745191309338) (lf 9003074065242245660740) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 9445872513900345131228)) (node (node (lf 11476885643) (lf 131955623100440) (lf 11476885643) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 6567707499954620760076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906709733) (lf 3309867)) (node (node (lf 14295408787) (lf 1080980470076440616) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 7231952420594004721684) (lf 1597507) (lf 1597507)) (lf 139104396091621) (lf 3285391)) (node (node (lf 1319063) (lf 136355548954688) (lf 1319063) (lf 1319063)) (node (lf 999912930287337614) (lf 13288128572) (lf 999912930287337614) (lf 999912930287337614)) (lf 16980549861) (lf 954870334661230632))) (node (node (node (lf 4630585349) (lf 116557896908864) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 1098999268176199772) (lf 1417261) (lf 1417261)) (lf 51133398294557) (lf 2056383)) (node (node (lf 702640716170477700) (lf 9150359765465805717532) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 35737953558553) (lf 6789203536828359393292) (lf 35737953558553) (lf 35737953558553)) (lf 15638257863) (lf 3440955)) (node (node (lf 31337759285257) (lf 1080966176693501996) (lf 31337759285257) (lf 31337759285257)) (node (lf 12027736550504384708614) (lf 93469628776486) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16175194287) (lf 3391869)) (node (node (lf 532513) (lf 1044940126038065160) (lf 532513) (lf 532513)) (node (lf 8929206032956583854226) (lf 129755928952906) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 9150697582724241866934) (lf 981891933365026870))) (node (node (node (lf 2617319431) (lf 837761893560287256) (lf 2617319431) (lf 2617319431)) (node (lf 131403384971431) (lf 91268592222216) (lf 131403384971431) (lf 131403384971431)) (lf 138553297944788) (lf 3162371)) (node (node (lf 13892968591) (lf 1080980469271134236) (lf 13892968591) (lf 13892968591)) (node (lf 94905178124558541550665754) (lf 9002893890470824935436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 136904835915945) (lf 3342661)) (node (node (lf 12550627467) (lf 9150422825756193669166) (lf 12550627467) (lf 12550627467)) (node (lf 7181393995) (lf 115460130095146) (lf 7181393995) (lf 7181393995)) (lf 7852679219) (lf 116561319952468)) (node (node (lf 100617059377319) (lf 1044940126843371540) (lf 100617059377319) (lf 100617059377319)) (node (lf 14295916693) (lf 8707908135768241799218) (lf 14295916693) (lf 14295916693)) (lf 9445854497302812360888) (lf 16107815107))) (node (node (node (lf 9731907719) (lf 837769590141796376) (lf 9731907719) (lf 9731907719)) (node (lf 16308920467) (lf 882780298319200264) (lf 16308920467) (lf 16308920467)) (lf 1990885) (lf 3424537)) (node (node (lf 10403094675) (lf 1080963977401778216) (lf 10403094675) (lf 10403094675)) (node (lf 35738221912093) (lf 7748398204264028389396) (lf 35738221912093) (lf 35738221912093)) (lf 16040960235) (lf 3440993)) (node (node (lf 121506572230797) (lf 1135039059707527222) (lf 121506572230797) (lf 121506572230797)) (node (lf 7315628107) (lf 107764085456946) (lf 7315628107) (lf 7315628107)) (lf 68727597867093) (lf 16107724824)) (node (node (lf 57727112241161) (lf 13289119814) (lf 57727112241161) (lf 57727112241161)) (node (lf 1540295949585891350) (lf 990902974870536252) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 70926889558125) (lf 92368640737304)))) (node (node (node (node (lf 1138821) (lf 113261241565228) (lf 1138821) (lf 1138821)) (node (lf 102816082665643) (lf 1044940129259290680) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510733373595) (lf 8560280157574954451026) (lf 121510733373595) (lf 121510733373595)) (lf 1139548161054703836)) (node (node (lf 1155085) (lf 138554572242968) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 93467883945996) (lf 101717107859607) (lf 101717107859607)) (lf 15906676933) (lf 3359023)) (node (node (lf 954848892909928580) (lf 1080983768611373096) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 680003) (lf 7748515297854340235284) (lf 680003) (lf 680003)) (lf 1135039063399416036) (lf 3228021)) (node (node (lf 1269903) (lf 1135023668155351124) (lf 1269903) (lf 1269903)) (node (lf 50033618231379) (lf 15570108476) (lf 50033618231379) (lf 50033618231379)) (lf 8121147479) (lf 113262785298476))) (node (node (node (lf 9463472261) (lf 116562058149972) (lf 9463472261) (lf 9463472261)) (node (lf 59927477723149) (lf 6789032397843495747592) (lf 59927477723149) (lf 59927477723149)) (lf 8389369941) (lf 1958079)) (node (node (lf 774704907479523460) (lf 7822257242551085383708) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 66524279136281) (lf 7748461250260765179916) (lf 66524279136281) (lf 66524279136281)) (lf 16577781959) (lf 3326269)) (node (node (lf 10330428900450345582600) (lf 954857684640202796) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 15503909063) (lf 107763280150566) (lf 15503909063) (lf 15503909063)) (lf 16040911023) (lf 3383707)) (node (node (lf 352291) (lf 860288693293219852) (lf 352291) (lf 352291)) (node (lf 64327672045651) (lf 129756465823826) (lf 64327672045651) (lf 64327672045651)) (lf 13872496543863466164280) (lf 113262785413178))) (node (node (node (lf 10134560903) (lf 131952669949976) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 8707628889501600137224) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1827035) (lf 3285391)) (node (node (lf 720655664502898824) (lf 6715389554328785485864) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001260044443) (lf 8560199054298754662412) (lf 138001260044443) (lf 138001260044443)) (lf 136904835899561) (lf 3293511)) (node (node (lf 1286173) (lf 9150422830154240180278) (lf 1286173) (lf 1286173)) (node (lf 1053962173398212802) (lf 134151828045866) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16846332147) (lf 136352529252472)) (node (node (lf 127005875314855) (lf 860288695306485802) (lf 127005875314855) (lf 127005875314855)) (node (lf 117112149942421) (lf 7748515317645549535288) (lf 117112149942421) (lf 117112149942421)) (lf 8255135803) (lf 981901280086278228))) (node (node (node (lf 756683911430455428) (lf 131953609588760) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1515699) (lf 8117450172732132589576) (lf 1515699) (lf 1515699)) (lf 1892547) (lf 3522845)) (node (node (lf 14161207443) (lf 927843789094469672) (lf 14161207443) (lf 14161207443)) (node (lf 11658900734477227884572) (lf 9932603412) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 16040943819) (lf 3162467)) (node (node (lf 121506572181645) (lf 1135009369000771642) (lf 121506572181645) (lf 121506572181645)) (node (lf 892997) (lf 129754318340146) (lf 892997) (lf 892997)) (lf 13724936103172250566740) (lf 878304192388087836)) (node (node (lf 12416524455) (lf 14765514844) (lf 12416524455) (lf 12416524455)) (node (lf 14430134423) (lf 8117477227315245695044) (lf 14430134423) (lf 14430134423)) (lf 68727329235005) (lf 16107307032)))) (node (node (node (node (lf 1204359) (lf 1135001673762045996) (lf 1204359) (lf 1204359)) (node (lf 129204227498123) (lf 134153237332028) (lf 129204227498123) (lf 129204227498123)) (node (lf 9224371956933029609626) (lf 9003056064037875679324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1007735)) (node (node (lf 86321394720907) (lf 927833892684365852) (lf 86321394720907) (lf 86321394720907)) (node (lf 135801968418967) (lf 9395732492) (lf 135801968418967) (lf 135801968418967)) (lf 1876165) (lf 3277107)) (node (node (lf 5838675991) (lf 9298275998224501112872) (lf 5838675991) (lf 5838675991)) (node (lf 1728707) (lf 9002893894868871446548) (lf 1728707) (lf 1728707)) (lf 1135037413930598572) (lf 3252619)) (node (node (lf 1564815) (lf 1117024663211278420) (lf 1564815) (lf 1564815)) (node (lf 102158438020455122562727954) (lf 115461874925636) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712130791) (lf 954870335063883822))) (node (node (node (lf 10000375941) (lf 1135026962529484890) (lf 10000375941) (lf 10000375941)) (node (lf 15906218155) (lf 8117197971152999383048) (lf 15906218155) (lf 15906218155)) (lf 8389369885) (lf 1056893)) (node (node (lf 9731956875) (lf 113260167168028) (lf 9731956875) (lf 9731956875)) (node (lf 66524279021593) (lf 9002839847275296391180) (lf 66524279021593) (lf 66524279021593)) (lf 1908841) (lf 3473729)) (node (node (lf 3959644171) (lf 131955221168172) (lf 3959644171) (lf 3959644171)) (node (lf 15637995717) (lf 129753513033766) (lf 15637995717) (lf 15637995717)) (lf 141303419347177) (lf 107214597963811)) (node (node (lf 1876137) (lf 12819005460) (lf 1876137) (lf 1876137)) (node (lf 64327135158293) (lf 134155183489116) (lf 64327135158293) (lf 64327135158293)) (lf 16712130793) (lf 1116999922454822970))) (node (node (node (lf 13355835527) (lf 837764092583575576) (lf 13355835527) (lf 13355835527)) (node (lf 32439284424723) (lf 9127297032) (lf 32439284424723) (lf 32439284424723)) (lf 843877) (lf 3293449)) (node (node (lf 87970662170760) (lf 7895981175048344272936) (lf 87970662170760) (lf 87970662170760)) (node (lf 1126004372998013082) (lf 8560280119092047478796) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16175145129) (lf 3342675)) (node (node (lf 51129237020685) (lf 131953609670710) (lf 51129237020685) (lf 51129237020685)) (node (lf 8634058124478159274122) (lf 8117450191423830261802) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577880243) (lf 107213926793240)) (node (node (lf 819750800968704134) (lf 945860936517435434) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16443416773) (lf 8117477220718175928376) (lf 16443416773) (lf 16443416773)) (lf 16980598971) (lf 981902379597906006))) (node (node (node (lf 2885804043) (lf 1135009369000722456) (lf 2885804043) (lf 2885804043)) (node (lf 2007219) (lf 9002920909869565952008) (lf 2007219) (lf 2007219)) (lf 1089999768121016514) (lf 3522847)) (node (node (lf 7748434236364146507923) (lf 113260972474408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516143) (lf 115458653700116) (lf 516143) (lf 516143)) (lf 15772246187) (lf 3342691)) (node (node (lf 990879889489084556) (lf 9298276008120105762874) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 892941) (lf 108863999754296) (lf 892941) (lf 892941)) (lf 16980549875) (lf 981891931620196380)) (node (node (lf 128105521160359) (lf 16376127604) (lf 128105521160359) (lf 128105521160359)) (node (lf 9076798001593970114710) (lf 8560235113882099269700) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 114852675792889672121417788) (lf 837755302262030364)))) (node (node (node (node (lf 1597587) (lf 102264245583930) (lf 1597587) (lf 1597587)) (node (lf 1053944579064430763) (lf 1044943978019749958) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 761947) (lf 2105583)) (node (node (lf 95117487743109) (lf 774704902110019612) (lf 95117487743109) (lf 95117487743109)) (node (lf 9076653869361651826838) (lf 120955675049996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7047274535) (lf 3424567)) (node (node (lf 12282159239) (lf 1080963977670213676) (lf 12282159239) (lf 12282159239)) (node (lf 14295801989) (lf 9002956945263654748180) (lf 14295801989) (lf 14295801989)) (lf 1648378493627318318) (lf 3506553)) (node (node (lf 4362346525) (lf 12818907144) (lf 4362346525) (lf 4362346525)) (node (lf 133605092909203) (lf 134153572876356) (lf 133605092909203) (lf 133605092909203)) (lf 16577880247) (lf 107214598045750))) (node (node (node (lf 13221666949) (lf 85766202163224) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 7231790284410349322248) (lf 1433647) (lf 1433647)) (lf 139103053766869) (lf 1056833)) (node (node (lf 11745222795) (lf 1134992876326354972) (lf 11745222795) (lf 11745222795)) (node (lf 16711622825) (lf 7748515293456293724172) (lf 16711622825) (lf 16711622825)) (lf 1621361843598295080) (lf 3178821)) (node (node (lf 12550643867) (lf 9298113870836938735660) (lf 12550643867) (lf 12550643867)) (node (lf 1908933) (lf 101166478721066) (lf 1908933) (lf 1908933)) (lf 140753663541480) (lf 107213659177000)) (node (node (lf 1368103) (lf 882810540257738772) (lf 1368103) (lf 1368103)) (node (lf 64327135043605) (lf 1062947375842558002) (lf 64327135043605) (lf 64327135043605)) (lf 16712114361) (lf 136352529055808))) (node (node (node (lf 1122313) (lf 1116987273641295896) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 134149546344456) (lf 12282388627) (lf 12282388627)) (lf 876611) (lf 3195157)) (node (node (lf 3422724115) (lf 783718698434543656) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311931) (lf 9003074034455920082956) (lf 68723839311931) (lf 68723839311931)) (lf 7449976939) (lf 3391835)) (node (node (lf 85837127663781805736280084) (lf 1080980471015964726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 614413) (lf 8707854088174666743850) (lf 614413) (lf 614413)) (lf 9224480056519836713138) (lf 13826023448)) (node (node (lf 1035927981531652230) (lf 12819300408) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510330671253) (lf 8707908139066776682552) (lf 121510330671253) (lf 121510330671253)) (lf 16846250171) (lf 1117012567442522202))) (node (node (node (lf 11476770955) (lf 136347495432216) (lf 11476770955) (lf 11476770955)) (node (lf 2007189) (lf 8707908112678497615880) (lf 2007189) (lf 2007189)) (lf 7047258181) (lf 3457321)) (node (node (lf 10182981044251920580612) (lf 1134999473396121640) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11806492703664705601592) (lf 134150351650836) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 13429788191944845590572) (lf 3342697)) (node (node (lf 221207) (lf 138552290541632) (lf 221207) (lf 221207)) (node (lf 7315628045) (lf 127555697705016) (lf 7315628045) (lf 7315628045)) (lf 16980582645) (lf 878301994170105896)) (node (node (lf 15637749897) (lf 1044940128856637490) (lf 15637749897) (lf 15637749897)) (node (lf 16644751572) (lf 8707854102468317904964) (lf 16644751572) (lf 16644751572)) (lf 141304224719085) (lf 1134992877669023772))))))
set_option maxRecDepth 524288 in
private def p22797 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb1a164c2f305910e5e187839699c30c446704cdd889e3372669c1a719a5331e0f88cc697ef07cc5fb4cc185f2330261fc44f187d23a60f888e8983b0c4460e4871862221c2655c2f9195532e618b8cb898b318fc62c4c8989ca3222637c31518dd31c618a8c7098cf0c546334c6b862a31aa632c44f18c9310617e8c4098770be461d4c2d888630b2126c2fd0499094e17e8252871b114c1c64d01862a3072208c44f08210c86188832086af0c541ab4351862a0d421a7c315069d0e1e2298386870b114c1c2438b88a60e2a14dc2fb05350a7e17d829e85430bec15043a1862e0e8216cc2f905b10b4e17c82d285a30be416843a9862e0ea21d1c31707450fde22883f685330bec14c429d85f60a72199c31306650d4e18a835286ab0c541aa43a7862e0e9a20cc44f0831105622784148827113c2094417889e105a614c3151851336e1898cda91fb124447e4c4b85f6312a1f0c03f07c133fe293853e98ff037c12c8c7f020133f606b805503b533ee0958cf98dce199e38e8666849f075c0ee84ad049d33de12580c3017601ba67ac42f195d33ce016831a99e30404643831a8cfb1c7433e469f8e3a1a7a677cb810bda2e0a107c20f05a133b609f817099d715ac674c31b19cf1b143894ce581be21fa671c6610e253386247832099bf1404283847699bb052461f4cdb80b612cc1994cd9818602fc010431b86120c6a66bc01308d206f266ac46f0032076a669c63f08a9334657c8b8d199f055454f4ccd8c7e10c407d878318da2fd2665c5d50886182a1d2c3170749332617e80bb1881331e0198cb1198b118c0de4bf7895231ec00681dc97eb067c16e813302bd1b7e1db8bf48db30efc1db8bf682fb18ec662838f0dba1b7c39787290dc61b6422a817d07cd19be35e866e995f069c6574cc58272173c661c38f080933062eb82d290d3148c290847690931b9c38dc71d0e351e0e0d0843108a90ab6156878310920aa44224783856a0abc47142ad856e0ab415988688eab33043aa82b50f05330615b82b30eb932160508178982312a426d48bd892e3212459cb2318020ed4608487f861200b407f8c8706350e962ae83a490a321fc42848a7925222f445982db114d32fe09e809b02e132f6321850b0c1132ee5cf8aff076a2ec21d2c0f507491e2e3c587bf05621da2657c63f08aa31740344959862a13dc23b4929995e24cc16e892891fb00e411d81bc85ab0be416a48e98066014403746898d621a2243fc87f05620a9c474487f91fa0aac4ac487180820c82428c87110a20a9443f4cb981d60e9a65bc013003201ba65ac4b1196132ce00b806e996301440ee44b1896212b4318425983620962657c2e105ce25b2656c31701d60e92655c5d705a9314e3218c5299530c5c1d24ca7892206f42828476994b127402484bb00c6328e37e86578dc2195a650c4a903b10b5e17c82d6993f0be42eb82d6993b13dc0458222993706a405080d484a30bf41284a8f951e2a5c1158aa2993311fc25d4c97849a3256297852b08ed323e0d7807304192b365668c8f15820d8c56c4c8f959a323c1b08ac4992711fc18d4c9183de0a740ef4c8f86ce2b365688acd06f22af2646c37506e20d7c5f74c8b86d20d945ff4c89835e01e410646c58dc21b12330c6e10cc1321e36386638d62198a642c04103790c0e25983029907121c25480ae990318e418046118142026c3088055004131fe06c865c8d2302bc320863081b31c8c34840d381b20624069428785ea0a1a63ec6550d8131ee24581bc98b30bc462c4c798626015c063833298ef122c63ac23518e700e40de4c7181020d42637c141027a0d42347c72f0d1d31b6372866b8e5219aa057c5d30ba211da055c0ab001e02ba635c08106a531a6279834f0bb211da1c4c453018e0e22633c08106a931962ec83990829318e221860e98c3121c275851298bf02ec0694c5d8d721ba637586e898b70bd41528c59834e0c1262bc03701ca008262ac2f90bbe314e290863082f715f4305417982f206140bd4c51877e037c08046558e4a1952627c5270a791c5e32186068e071c5c3814c4d8bda15b2327c64f0e2215b2625c5a502460a72624c3b701c20402623c1a103061154338872f0dc53116292853c988706240c382510c520a7a620c52704a130fe2ea8414814b01fc05245c18b6e17043184c3d862a30f22a0c28f00b2077229dc53b0c3e150261ec4f701160d4a61acc35153130ee2ef82d281cb039c07281988d431a44391870a8cf31a8433c4c3584762e721c4c5310711307e17e824e8c23058c0b4809b0332039460f460f8c1e186c3084c1f814e00840b18169183d1b3e22983888d931b8436746498c921b22002c005000630d2350c7230df10f8618883e08d031c8c34046538ca61a8261cc4e309c22d4a36ac64f0da930de24e83248df712ec326c64d0df530d6162854704b51a5e32786968d97193436543e189260f84190424b85fa092a619c7230cf130c634a86838e2e1a0a28cc49f0975048608e81210041145628c84650a2930be08f811b004130b62ea8141082930ae29e84870a7d0c0e02d81dc80d30bc4181406580ca01a40104c29827a05041aa4c27984e2f641be8bcc984f0dac1b28bd2984b06240c781769847188430d813f05a9308602a8c1f80b2066260ec03b0641306e117822b151d) (q (ReplayFast.packedGroup 6 0x37ae20483a099cb0efc6724de98092018a6f3c6c90649379617c82fb05fa37560eb81d9002e37526f1c049024e018a6f0c64d0971377e223840907ed377627b808b044927a624b89e89bb719840804dd588da09b24f4c9e913953746365864a8fd71fac15487ec93d321c46e889e91baa189c0c883c307a210524f4c3d113de0d6c4f44dd985f60bf46ebc4b300b6077a6eac2fb05fa0d3c1a88dd388d600540ef4dd18c5e065c17d82fd07160cac19681de9b9f13ac6334dcd802a029a6e5c40918cd0f7624983dc9b930f446704dc78aa2162a1eec3dd1839371617c82fb1b8703d42ae826c9b8313ac28740018002000c1068c3104b521964c382af12ad081617c82fd10ea219410288589b7f0be417e8daa9b7b049c6524dbb85f6248649982a7124136e617c82fd1a8936de2a380df1b6a096434c80d90cc21c2c07f82b50ad536d615482a71b6703fc671856a9b630b144a888f5054a25ba6d7c2c509c6323a6d6c2c504b500d624780349b5701fc10e4da9893a01241934da78a96038c1ca4da589260f5c01ac0350641368e17d82fd1b4301440eb4d9f85e61734379439f873e0fda6cec64509aa14e22abc55b0aad17de2e685f69adb008466c8d6c8dab1b542304d9b8c3a18a429c43e98b1e045c1f44d998296178420a4d7d8c6e35f26cbc0b701720082163c1330b9a0b1a6cac5a30541364e2c981190511364621b81609b1f045c2c783e68cdf0b943374d8d985e008412f829c9b17098c16a4c5780fe315a6c4c07f0159343e68784549b0f0abc08a85910511357e09183f69abb06940964d438b1e16b2605c13b02e103ce566872717de0df460540ef81e603bc0cc48cb886610d420f88ca9a7b10cc21a842d119134460068015015930ae17c813f033125c606285251ab9252609f82d68c2b186c2ed85df185611da034c61500d22642359c531018e0e2a347cce70ad11a3610282db0b9e04e468882c90d4a1aca345c07f048518560348839035234ca121c4ed044101a63218d291abe06a43218d3d1a86349427d8501048633e44b8894912fa24e40d3806d01a6035c04780b100d1090e110808300fe0352118c1a71a2101a610282db04621a2c346868f0d6e090c30a80689abf190c69488329a87357c6a188389b0b04fc6554d83818607441284d758a6235d26c0c195054135fe2e585f6820b04ec08281729afb115464b85f49af70ea41f14d7999b209426bbc317062a104a6bac0c704a135ce09f81749ae30e2464e8d028ce319c40964d6f828a0662337c1330b9a19bc0b046718cce19c26b6c211183d35ae0c784168d0f19843434d03818e340a068c179184a05dc068803100ce354a6b4c03b19c1359e62d806e9acb325c22a4d63831e035a6b0c50b0a7904be0d080fb025e1e0a6afc50b1a493576196838a9ab701a40b0866d0d71356603f8d57807202a2627c6430a16313a032c13b027a01926aac05f0259354e09d813d0041354608a812c99f304fc64f412f99f204ba6a7c61d0c4618326a6ca9f15320d8454d4d4b8b3a18c22abc5570c61352627684910a25351e31282d69a8b13b410f4d3d8a4e02ec29f8d3d01ad350e0508d269a8318e40348d3f8bee1c143594d3d83f2310269dc24b04a214ac1114d39985e0a7a69bc5e1083134d626b853e9a6701b46914d318a1211da697c09f01320082696c59302320fa2695c037014d0b662ed82d88e5702e406b42d9828609ac16c466f8bee19bc3954d2989ae2142693c06d01a5349626b853a9a4702f406b4d2180a2076a68fc0bd071614fc19ec33d01ad347625481da9a37045c0964d198282105a68bc18f01a1101e2e584069a2b0cec06b4d138176307a119c06904661a3435b4d118c7e01a2687cc6d02c1343605d8d049a172e641b88a9e9a1302040564d0786de2a62334c6690d7134162938c1e9a0714c460f44058b96101264bc7050dc9324e35c8c918dd2334a645c6890ced32065c08b7506fa2a52634c6f30dc5316e026804f0331314e24384da8deb060c37a4c518a4a0e2a621c01500dd30de2428cea90a3149429f478b87662bc23aac6a90c6e10dc37484548e67149c12647318bea12042fb4611806e1842397cc9103b505f62c7817c8e5b0bf464b47298c761152107c2f9041d1c9e1b58c8a8e4b009c64947238ba6314a38ec7550f151c4615688508e130bc464047078316310a375c30b186d1b8631f8c5a8d7b0c5463446bb805a31420bdc64102f50c16178830484870bdc121420d835e0832193c30b064d0a2617a8288838b06b40e241c3835a070a12dc1b104b50c06178830085ff0bc417f4395861e0e52192c30b064919ce35e86728d631af435d41838dd6060a336c6eb0cd919a637586688d5f1ac435746598d62196234dc6b10d35002e370800a8cb71b8432d468d8e121a3233fc7090cfd1b6e38e86da8e0b1ca439346a58e521a92379c72f0de5194639786508dbb1cbc36e46a38e5e1a8a34ec72f0d391bde38387108d5b1c1c356451f8e4a147a377c7230ddd191e39186468da71c8c36946198e62186237ac7330c311bce39686188a3f1c1428f44618de61182378c6f108c11bbe37784608cef1bdc23046758dea11820c1c675030519ce33b81828ce319cc0c146518ce2060a005c6510015192e325800a8c8f191c00543df807e0f7c19042c785e6) (ReplayFast.packedGroup 6 0xde41b18be697c72f8c1b38be0991713dc045844306a931f62948476989b154c2c54a2b8112103c1aa4a2980fe088a513c44f1add28960d0815e944718ec6a14a218a8e096250fc239015128760128de29433151423f802d076a33aa50bc1590bde27f243fc02d06361afc06c80df04b2361c43f4a1588e2119c28b4a1380fe0882508c3d50891283e66d820092e7100c4b94a0d983e1cba438c49710e1282e071825a9413127c02381e70385281e2768222940b069c31f8c930609280e01f8ce0940313b428849ff889e114c63849fd8a8a27646244849834a18ec22a88490b6127ee08b81a50c6e33ec22a49f9808e191a327c64f0d8527a62318a0e93cf123c1ef49db8e3616c24eccce30ad9275e14e829f04c227560e7847693a703ac1d1492b8a8e037c18d86bf0d8e1b0c06c8663125527462278453139f13ac1a749cb8bc2052c16b49c9991a35324e2ca8515ea0d9457849c3909216b24e0c1851a2d26fe2ea8410937b13b428949bb89d60d4a4dcc221136b11ac0ed49b389ee0d524d7c447028211324d5c447089a269e0a08418864b1274024832488bb11740aa87130cc231224d2c5d70c11268e24e84ba9343161c304499d8b4a357a10ac215028e0b424cdc01b0159251e2048cb892571bdc12d86bb05ca15b2494c01b0151067e0cf8d5a91c7038c2a583968013002412d48df89d6145a431c6b10e4119de12d869b0ced1aae06c86aa908b0bac49546d188ca11c42c54675824e2112103c6470cb906b60d6836f13c506b613b89f713c606b44fa4205846a36fa0d6c675135a269c2b08dc505f2188431588fd047609d413781ad136a275c4e789d1005a0efc0708205189203fc093899d03fe171c4ec85ab125108160708545077e197436983970802373c1ac89d4835b277c4f0823b11fa0c242b082f90c4218ac4db89ed005a0efc2a280e1035a07fc2e389f30b5624a42b58ce3020106b64db81d7035a0bec17e899f008e049c07f82050cba36d43238855040e218a344c12710fd19d633a848513c519d613b89f689cb005405444998b8a0b0222ec3b70a8a313222dc3d5021d0c9e2d5856a855b018465184b880030b14000420b8aa232a20ebc9cb05f60bf410581d684af0bec17e820b83e63282104c027063631f403041d793d2272c10581d703de277a0ebc20b041227cc22d8df71bb20bec17e81d703b237940218015002e11ac236849904ae26944d189a104f609f44cd89ab005a251a12bc2f905fa0bec0ec846b03ae00541128499008637941058dd904ae286450289fb13a609ec13e89bf143a284c06f8547058a096c6f3869884af0be417e82fb03b211ac0eb8015044a12642368017008637941058209044e27cc22d8dd9004e095c4718947055a11742a58327140e273c4dd8a0b14060b1419286d10c921a2435f8c8f19120c6c4d78a090776237c633432785f20bf417d81d908d6075c00a82250932010c6ec827d139228844ed8a17144a0b1419286d10c921a2435f8c8f19120c6c4d98a230776319c2048a26855b0be417e82fb03b211ac0eb8015044a12640218dd9055a0c6c35f864901b20c9c13e89c913b6285c06f8dac864f0c9450342ad83620c2417c82fd05f6076423581d7002a089424c846d002e010c6ec83ab055a281c4e789bb07760ed45068a0b19520e9c20483e514120c9c27286c90ce90ab61d581b106120be417e82fb03b211ac0eb8015044a1264236801704fa27244ed8a1707760ed41628a27144a0ab41d384091445251e11388e303620c2417c82fd044a0bec2a38947058216a467583ab077e0ee41d989bd138a270c1d38409138226d416282ac928f158414048e383620c2417c82fd044a09ec13f8a07139e28445018547058a0ab450483550dd61b44324869b0d7e096c18d80e30772282c46fc40914191b3632786cc855b13946458c8884af009c6ec82fd05f607640eb849900863794105845b13fa27e413d827d137228041df831b0d7e1924192420b93e6116c6fb8dd90c420bec31582fd0546278c4f381d703b23794021801508d6126410589fd1342009c0f48257194a049c38889471371095e17d82ac84170be417e822505f6267c01381e911c627fc0f4802703620c2415182f90c420bec31582fd024e0abc15387111932237c47685c70df2095c13f8647041626d2471c2a305f2188417d862b11c2238c38888450b8e15fc093827f11d60b7c4de49ff80c6196437f82ad1931279e0d98208928f09fc2e3420993e6116c4f18a1503de277c6ec89ff142a07bc50f81e1138e082248dc2af056a246a104c02706120be4310862b05fa279c4e6849d1bd206bc09389b704fe171c4fb85ab04ea32646dd89dd13c219342a382c50de208244a34a1585f60bf40eb800d1429287e6fb899e942b0bec17e8cc503b127fe6ec8a1513fe078432c86ff13ce286e24e84b8942b0bec17e8463036e0762507c46b0a2d27fe17d82fd03ae00340de49c785f20bec17e821f1ba6087222dcdf9143612142418a2b145209f422d89d9134f08dc6dc445b9bf2286c2428a2b1bb2287c6fb89a7004e116c50789a705f20bec13b827f13fe28544e382c5024e037c43a886704b60a9434c86571bd137e623f89e29bef07c46d14df588d6143a6f9c48d0b1611c42874df186da27ba6f7c4eb18d537b624686050b15))) (q (ReplayFast.packedGroup 6 0x3a5404e8d69068a39f41994e2f8c4a187c7174e899db2141c28585350a4a148c27386250c3e18a40368e6701a606d472680ad10d2275c00a85771d220804137860b19d63a2419084491d9a0d123c5c78b15ed3b5e26c8ed69dbf06dc0d985129dbb03a40874edb9b960fda76cc1b309ce06dc2894ed78c3e18a415f8ed29dab187c3148ed38afe171a734c2e705ba249a4ebc2bb13ad275615d81231c4633ec4ea47ab998239a465547698f561da2566c3d110e11c9e3fc882c844b18bc31684f1044a3adc041819881e72b34079872706fe0dec5f948638832111a2d7c8630b5d3b3e08681788ff33b3c3fc82e5103d3b4619483f69d9f0b7c17587f69d9b0e741994ecb89ce143a764cd6906893b1e312861f04761822762c50d08ed3a3e3128e9d0a162684434481d81ea0e9a40cc25d1d1e0b523f5c81d0fd60ad41578818903b20ac3f882a710393b0e1758e649d8309842af4dcd801a3732505c54714153afe0bb83d502e13af608181708f7f1d74154875a8f571efc15387aa9acb10dc6b24ebb84ba085275cc48d0a1d3ade0438ea29d6b18f41804ea986263aa2075c0eb021d3ace24783449d17189430f843f1d153ac61a28eaf89560cca756c3870832105c19483c107fd3aae312861f04fa1822754c3151cc63a9e05e83869d4b02e402e496590de0aa443e486592ca21924edc63d13b520fe0d381a1034a20fa2cec59d1b193a8e27882249d4306a405080ce98bb061c62e453388c614ca4c4c98911760b944b5472f8e5e080274fc6250c3e15d43044e9d8aee32f274dc47704d234ba733c1871ccd3a6611d80d28a6711942994e6388de398a748c62f0c4a18b430f8e909d2f13bc1a94e958c5e18b403ec07d00f60662720c07d1c813a4e27882209d2312c40ef4e7b9cf6325273ec31309ae148c317862907d60cc41f988690042099c3978e7d19d5358e0c28d629d1f063414e4e8d89de31aa745c5890c153a262c485230a4a189430f83f906660d141e8860a9d0f00dc0568e858036043a741c3d3078233aa740c63508661152732c2b5086a0bfa07dc63d056a03ea6c8c1871cc931a66348be6988f108c09a8c4687cf0c5c6cc87e082bf10dc1f38d9081f70b9c07d843b02bd34ee00a80c31a7539fe2938e529cfb09f410040a58072029273dc5770c11392e1328e0c8f3f1104725475d8eba0abc3cf4e798b12182273bc3ff1cee26741898c949cef0c5c64a4d938382364a73ac6050a2d39ce4e584488cdb0d0c069415f833a0c0435a86b90cce19b40af4e2f8b1238ba355c6ab05dd39c6312861f0c1539be63981bd0066034a736c29d0536047c0ed4de385a6378c16a4e6b98960ffa734c1470441399e0ca80d69ccb065406a4e6388e614ca730c4e70a21397e09f8e5d84ba0b5272dc06d040139662788a129cab189430f8e5482bf057c09544a38946136a72bc62f0c5a05940848d97033139563048e5389ce144a63ec52d18f9394613282d49c9f229417589429c9b004c00e80ac9c970e6468b4e478576071c7234e498c4a187c3044e4784c20a6a490c61f0c520afc2b985c69237246c4904e45862e157423b4e43838e1c1a3abc75708ed39060b380ac99f7098414e4613834a03ec67d87828b670e7422445af8b66184c2d74e3f8b1e16c271ec0c9033138ee04182209c73003400a81a9015938de1fc8cda8e130ba415a87089acb35942fb4e35899614ea67ecd2119f9385615f8e149a33110c68c4e3384ba312a636c123054119e633c8d3a87cf31b422a438f871e0f9a4b2c2b5054e2592649c1a9192538c621b82eb05fd38be222860a9c1f0aa47074e2d84ba32aa715c115050d38a603086550c9538460248e111435389e2c882af0b61309e0788198956b309c55a8aab06c62ab2712c14b02860e9a711c123053d3886312861f0c19387e17587089343189430f89a082bf05fc0af4e1d99b631e41254e1b856e21f2473c84f11f60a9c4734e13810202a2504c05b03b519e605f8e128973127c50486790971276e0d189da9c332c4c5908b248deb164408a86f49c2f014402782a090ab0aa442a4e158c3e18a42c084cf0b8d276e18089db0d69384e03f824a98bb065406742ff99a6317417f4e1199460182634c5cf18d1383e2c885b09c1b04fc16a4e0b848e14ca704c0bb1c0f06a406b4e0580fe02a238cc5910d3a1c62103c2070201380e16b8949028e02b2700c02f015137fe0d481709bfb236427e89149bf700b41df8df98a8e30da49ec3fd127937de2a380df04b5379e13782d49bcb06a40674a2181be288238cc7190b59378e043822093fb0edc4fe46158c4a1852193c47d064d285e1d88a1688bb120422e4d918342364265acda31969338e2518ce297cf06845f34dd988fe33ca6d7c47b143533161158dae8b3b047c662439f8b3a0e7a163c2e5058d1c96184872485ff18fc17f4d4d80663532345c2390d15374e05e8c50985b113c6164dcf830a063c06a4dbb802621a26dcc03b1a1136d620483549b5b34ec10e40d1835203426b7c4a3094a18c2143c591050d357e24582009ab701fc03d8c1e9a9b07fc63d4d1782821052675c6290c4a157c4344ce389ce121c23b4cc5839a0a7a652c1a901720662590c3b9077e2c8264cc49f0385324e22980bd0331323e18984b3015d2f9e21184548ec71d8c23b4be397c6) (q (ReplayFast.packedGroup 6 0xfac1e084091b6a11c41d04f27807602040534f2589d611da791c3ab10e13c8627585130a2e00e4684808118d6347c0544f1f88d6144a78ec017021d32e61e68cb8928f0f344a34f1b8102008278cc07b01021b3a78bc3d914053c5611b82429e27008c0304f118bda120427f4f0f9bba1b3a786c2fb0b3618c2698c5031a6126ce04589b29e1716642e34929802224a2610cc2103bd3c262938c410a9f153c12640c3818607722aac5590aaa18c2783c0bf183d153e05f82228a9b153c2a686309e0b040c0848cd89e070b5407b85e10bb60e82512c2eb14493c06285853a9dff165c2ca84769d8b14147624efd8c8a337c2ca85710b8d19a63348c589df7131426680ae9df30ca43594ef7856a316268fc5250c8606a468f4ef5817a0cf46e94ef3890a1aec2a389d8895f12bc3184ef196fa2e042f58b82938b27146024ee79dce2e645db83bf15f13bbe1dd8b96975b2eb45cd83b515f53bb65cc8bab076a2be275ec189031e02846ff8ebd0212365a775c4f3069d3b6e222860e9dab189430d85389d57130c26580ae9d532dd45be837917013a7620d8a049d27189430d853c9cef106c3944e5789aa191429f4e4b85be224a723c15702b62bba6c5c08b1bba362c0104e2f916e25a4172897e9c57225447f82e511d9233616f88cc88bb00a422e468d834e1a320bec41d02f9382e2788e0a9c4705bc7174e078ba23a7267dc59f19f534662cf8e4699ef0abc715479f8bb21e7a653c5db1c952b462ea8d1894131694711439f8966282208ec11d073d19de0d8867693430ac415988888c5b2b441b7837706ba2af2034c9a1194e18b467b80690c52381c72b87111d260a6a72bc9a1194e0d043168e7a9c0f2684653862d19ee019c03484ad14c214ac72b85870aee11dc18a871d1c0d395e312861f194e1822703cb8106ba2de2653c06911fa26843168cf700d60d046c88ca71bf32dd41b88a9499ef0d0c76a4ce980663ba2316c62d19d2142c7554ce99dda18b44d08cbb868614ea61bc36d06b62e5260dc4ef069d2b46568835f06e22fca568cac506b22b42316c62d0c4a187c60d857f0c11306e60d806913422c9431686250c3e18a476d86089837189430f862d00d20b0473b8608982b121c2894b2580a2298250cc3b7157d271660a83b5164918b603486290c5a27142bf8eda938b09bc7038eed1342373c6c88cf71d52395c77583fd0b520d0c1a086250c3e182c22484fb0546178c13d841b186e28642048c1b197627142b7c485005a0efc674856e99770dc45524c1b986a0d7c5ca4a198f16306c50c8a8515fe2bc4575802b1bf128660aa8a191549306e50288b894332a645508a1915391e2e60d878b197530de5b28a9717262bbc5c28547077e00a461b4eed934201ac0348ee899ef18b44d0806b00d233dc11b8ee89dd718b47038d9100d218a41608ecd84de0a82316c9a100ce0a8c03486250c5a187c65a8a61057a14c473b860b08363b32774c49103793b9e7738aff07722bc2773c3bd07762e7a73bc5870aee162473b4ee58176033a4abc4ad03b121f64ab82ab10f9395e0d48e5702ed3b6e2c482731db5329e31487110e3a33ec14f84ad194d3b8e1e488709dc309746604edb858231b41ff4ed7940a23ea766ca0512f53b1e1e1832096832d0447d4e0b895a382a758ca5516fe079c5954ead91a6210c15a88da9d2b122c2514e938c4a187c13b860899bb0fac07b45338a66394a5edce691261249649788a305ba24925e7c4911ca52c2e66e89ba934326840694b09891e394a583cb7517020d8c5bc4a6d960e2c2c1d98b08934329b4703806913422f3c2bf809f0b120c84314827d04ee3a4a5eac3d11ad12f3e7638a6d934201a46394a61895a076a1e3c3c701d5291652283bf076a2f6a522cbd5076e2f3a520c5450a8e298251fca6d147e29041d98a4494db29b41df83b514f129b653983b714d93a4e733829d0e2239ee5c08e6386de2dd272cc3f707fd268670389a09c5f00dc1e680ea9c0f01a447e4c1b99760edc1df8b96933700444cd4b4d8a8a15b25a0c8f305ba226a598c5870aee21a2435c52918ce3a9a40ec2a910d5091e1238e928ed300b41df8c368abb01240238b30873b157440e406980d238bc6924069836601b476b80690176381c30f80690a6214ac717862501a6358c7268d1118d60e742688e7a873b14c4710839d07f20f44758439d8c4a0ffc2248419073a268464a406980da01a2303c35d06de2e52034ced700d108b65a0822d172116be1148c1b169901a630381a91c5e34cc7318e490ac218bc316862901a6358c733809d012e32944bd80691d5616747488201096e1da403481a70b5d246e48d88588c0f06cc0698ea90c3e38bc31286070c1a106c72c8ecd1d2a25ea73ccb8906b22e12303ce671ac6034c71786250c3e02f473c8ee10c0d39e6312861f1cf214a4312862907fe11241948edb1d593b862c3857718f93b660da80209d9b189430f89cb0c1218342c484489caf05c40818e5692a70abc4a948559236215442f45af8c7a16bc1824e95995e39a673488a505b622c23b4c2a9056a21ba3aec75d0ed13a2658d83b31621289609a8423144938be2738e2f0a4e3b7a73ec435153d1efe55085ab15491d763df82b50eb938be76c85070a6a1494291862f0c5a3a240d48e2f00da358c73380d3194a) (ReplayFast.packedGroup 6 0x163c2c88fc48be718941898315031e0e342f984370ee117ce1898623062e06341fb85c90ac235f43a18cd305d61b9c3a9877b0eea1c6c15a8a22884310842b083d308661d242f985f519a61d0a2fac7970c6e1b9437687050d6217d40d2874305d21c247f687de8beb1e5c3b285cb1fee17d23a4c0f9190a1cec07c8c850c6e0c4c18a81a508aa1b9c376871b0d621d240c7813f070e20cc1fc8743056a3ad46a187b28e933214189831502ea06243a1838707f220cc15a8d430e9117ce07c801d00260c4c0bc80a90f2a374c3c7442187a63d2c086842108662c32210cff704ee1e5c2b0842102f20c5418b843316362c6458282350a963fa457444218c6e11d42348473062211bc18a87570f2606942e5842108aa2c4458c86e50e0a0d8c2f94ff785d21d0a7a5c3db1fed35f67a58d7d034a1d4a7fbc313062a0c5c7fb8b0d086e3f0c6bb8411031e18941c687709fef3fdc2118af89fef0c5418b8d371fde1dbc7fac2eb0e851ece16f87b29fe7152c7f44ff1817a0e327f7c2df0e853fb62e586390be9064e0c986308e3b0a8c38e8feb8b360a6a7f4c0e318630b1412d8c3119113f9e09f82d09fcb18dc0af4fe380d2344a7b9c25d05360a643118f729fc309fc0bc4fdf8c4618227eec4b70a713f6e3d6899d0fb53f2e20d843708423f2a79ac313062a3a9a3ddc315062e3cd23a1c313062a1d0c75387ba9fb30c4c1c24fd786260c543de44239f86108c3be4fd580da0d127e9cf490f753f46314824c9f9f053c2254fcd886210747e5c73d0f2e1d2a7e3c0a918493f163b6899d0ee9108e21187e0880728dc51a8403146526fe18a8317137d3f0e21b84210eed3d4e08683e29e9314c41898315018e0e325f1c18d030e05d23e9c4d306891ef629283848f2f05046bb4425887210943f0468d86220c543b9868d13911d86188831501e51a3627e81410f9e04fc3d8818f08d200742398311062a1ef43a380a10f22088c20f82db0d1a2f8c5f587971a0a144a38cccab0bae09e430544fd8ec23f0c27e8fc50f6238b465587a30f7a3f1c3e9863f0e311f4e67c85d708d211cc7a9860e8e3315842bf87d30e323d227e2c7bd1aee1f3c20f863f1aee1f3c09c82f30ec213f40d28fcb08aa1b8c3288fc500d21d1a7e5c313062e045408b87cc9f8b0c4c18a80b11f893f2616f8cae89fb13f43de4f4984aa097467b87a289fb35dc3e787d508421d1c3ea846908e63d243c8851705d213f45f54fc786260c5415182b5054e1f4c3d18e5f04ba18947ad81951f8b0e343e04fc382ee06a43a34fc184ba3d6a3e6c7a3133a1f327a9c60b0472190c28944c188c611b42608f529f7f04ec08181749f7b180c2fe86309f7715541d345f785be17da462c41f086a10b44624fb9886610b44854fb789ce13a43184fb5822a0abc6ae4fb39c621fca71ec07d1c7937d62318df49f43149c7d04fb1992a11dc2768c1e9f5f354c0d4819901aa025c617498989ce13b468948cd91a6224471888dc9163262446688b105d625d2466c2dd11993eb66ba8e97187a09322bdc551074d0d36060834c8ae315c42bd84769f57088410e84f505a93ea63228d0e810713b40414f8788e23e1a7d3c033036601ba7d2c0bd016e0d4a7d1c54704b53e86321853e9f3f026c7424f9d846a284a0a8c15101ba04027cdc61d0c5214fa004c2c500120832041ca07043e020c128434d869a1b3a7ccc6051d713e5e2928eae9f2b02ec1284f93817a3cc27c8c4ed047228a27c7c64509a633fa7c6c54704b116be2d78a8e98db16946364f8b88120e727c4c3291e5d3e1e109872c9f0b09f413b8c4a9f0712540de49b586aa3e044da440d89e610341aa4f819366340c1a84eeb881a3baa72ec1dd1942015460f43978da60e5a2f0c5e11cb9058609982e502c1352e0ba83dd02e111462288d4a9eff155c1364f7d88ce143a7bdc093033d36ce2a280e11b653de624983209eef2cfc5b182c516e53dd60d48174911b2194446467385ea04543394f73831a0b527b8c59f04c20a827b7c8bd068939462ed8e509ed7011c23f820892af255c650853e94db102c1d04a45948a29b256fcf6b15be0dbc5634f6d873a26725cacf6d06be0dc45ca4f6d95320d6454d4f6b86e20ddc6034b258c522c9414f4f6989d60d527b3c4d50a753d9626384cf08ed3d8e5c28371152d2ab648d8aab06b22ab248dc37106be2f3242ac85512353066241847f090a30627b0c4871eba143a70dc2b31c35261e44682b1130d3d7e27e89989ebb11ac23284da984f0bec08d8c271eb7166c14e4f5984be0a627abc62505a93d566a981709ea721a429c4e47854e217237ccec50c1112ee7238a8502b22a5a12cc49f050a079425d86f9186603640e2800704b13d4607083b71e9f15141cb4f4d891e37027a5c437034235f27a4c1a9014205da687c8690a7d326e0d08d0e82933af464d41458292051278dc02f1e353d1e13b82d49e8b3ccc79284169e871914321858a9e6f0e1479b86ce9e830ca41c543499e6611dc1a484169e7f052c2f082d49e7b061c0b84f3b8912162a792c315091a3c9279cc4d30a7d00fe01f8320828b05140104f37831e0e0c20c4d3f9a7e0c0279ac5d5083135ae1c283870c4a35aa69bc14b1a6d3cce2ec85dd08ed3cc629286ce9e5f02f41c54f2d81120d52795c23b0a2d3a160078e849e53)))) (q (q (ReplayFast.packedGroup 6 0x1ec40898a05055238b43d140f3826a10ac1738f7a8163024407c87b1022618d42f180f3062e0c5469b87cf0852111c09880b10dca1c147fa8d7e8263024434640f3862e0c5469b87cf0852178c18884fb088e03cc346808f026a3fd464d40f9822603e431a843302620dbc0af41318262024423a84690b1603e40898635027210cc188831502be17b41ae8be082bf1d0c0aec5f7192e334a09cc13906223fbc5f24139862a0d647f78be8826f106c3cb842481f304c407c877d0272044c09b80910faa0bcc18983150c76057c3f0841d02ba1b8c379851b070a1f2a0afc1310f9604c407c877d062a0c5c4d386251fb1057639481a50ed504e618a83170b92173c4d387e081f303e417281130c6a04cc0d08d6502be13ec047813881f304c40ae82f3022604dc3f0863b18d2146c3e580f902f9070e21e843b0fa905760a78131012211340ae8d770c460c4c0c6831707ee02441ff417d85ee0074009814f014e04e427d8131022618ec0d08d650ea104e60488131029e11343b04131860e04e44df841b0f7604c4089817d038604e46e787ba860f04e43dd8317185a063c1898315070e1dc20e1c1390f76063c189831503850c0665e8ede85ef0b743a142f186220c5418b8bef18120ed458c419f82260244189831705e105f63a1808f0c7a0b740cf4139830204e43a583131ba61f1209cc1810e86107c7eb85cf0c860bcc08980910f8205f409c859105ee0aa428582ff05b61e3a17bc63b19a61b9c371871b0de6383c28d8fdc85e3163c2c887cc850f0c441898fd483031d3479a87c682ff0d0c06b415d862a0c5c20c89af08210246048815d0e9d05860348f9482bb024418983151d4e1f22048c3f901221f640488fd70f8504a622283e281f30c4c18a8ff08123024409440b18c762f9a048c15d012205841888317022e16240bf8777033a02c433286e31cee0f8c07c82f0816302440b0815d02fe1ddc0ce81170d3a02c43e28f490f320bdc328813102661ed47168cab0f4e09541578286816302440b0817f01620c4c18a83870f8905fe0488589022e05742c785e307560c4418b863b034a060479a83010e1204b409580f907c6106c39486e70db61c6c6c783e90b5a16c41c8804902fd0c0631d86670dce2f9c3b8418182ba0602178c7090255060631d81170e7a060418983150162070e1c387448303311c178874282ff11f436686ea82c310fc4df415d8122111418883170b123d4a09bc313062e163c1f340dd834a3a02059c437195d02461888315062e0c0405980dd029e04a40488d3708960f8c07c81370fbe3b0c3a14091825202cc06e84370c6e068422a86e50e0a19ac37186a3029e0eac3a182eb1c6239943db85cd02c20b1c5fa8d7d0e6202446db413986260c5c3d0899d0f8504de21b863703421154372866b144a1d0a06ec0dd02531d7c79a873a81bb0374089c7c91e6a1d3a06ec1a5016618dc180831106260c5418b80dd0cce1b9c22a841b07c604347e18d6b0ee10376059830106220c4c18b80dd133a1c24089810d07c6106c0d286370251044e0d2863706220c4c18b85f50eea045c6ae812b00be03e41f1841b08aa1b9c38d85b1096e0d1206ec75d034a18dc1d5830706220c4c18b813707c6106c22a86e70dc61c6c06e86dd1f6a04b43b68737022205fc0c08117022611043d287a707ee172c20384050b1a1bcc1a381390b5a16c424d83950aca1b5209bc0f9021a04ac08a876c81bb069431b830706220c5c34f80dd027204dc08a859119ee389c6c3812b0b5a06c406f847d03ce127c02380f9004a31241f1865d083630cc06c86ef08aa32641c986e30a3a367a09bc63701ba04e436d83ab06220c5c3b6810d07c6106c09b80e1004a040432e86490da60e541f483251c7d04e62a485630b5904de4fd874881bb1a7c36d81a51b1e037409581150e9103760d2863707560c4418b80f9004a0f8c20d84550dc61bb40e180dd0202197406c813702ba04e43a483938b2233dc7d185ac826f0c1c18a83171a6e11043b787350eda04dc4fc8d8683871b7420d802507560c5418b840502ba34dc220876f0bea1db46cf85b119ee19cc6c382410936037c02281e703860404330867a82bb0fe43eb40b38ed61f940d2863b0166106c094c4550dda1ac477b8742816b11f44fe40b38ed61c7c3f2863b034a1ce4180830706220c4c18b83e301f204343be85f30dce1b9433386db0cd6108c210815d0dd204ac09482b5056e0abc0118fd30f5a1e744ce82f70fb6311c6c780b3016a0e4c714471f86260c5c08b81151fb51ba61898315062e1f846bb8411031e18941c687ca884704c409a8d770fc1108621a877c86031584210876b0fca069431d830107a61e5c3f08423083e1152211c6e70e361c24211430188421f943b585610efa0f4c18087428be718ec0d2843508a9108e31d8313062e108a180c63b034a0c4c18b82b50602108e2d68a2307cf16447ed43018e3e1c8437486b117ce0c041f382dd0f71108621083d30c6e158418a83170be610442118743107e334c37386e50dda1c6c38286b10ea61dec3ef82eb1fd91d4e3ab87530bea0ad42d6475785d6387c7f682b50ec91d261fc87a48be715842e485f31aee108c6be87491fea1d4a3a4c5610b9235f431b81a508aa1b9c38d8ff50ef617d42d68709856a1d0a2fac313062e) (q (ReplayFast.packedGroup 6 0xf64438444f889e0d644f5844f06e20dbc4e889ff136107e602881f91a391d4e1a7862c8ea316f41ff474f8a96096a3a6c46709b51d2e3f882b30fd91c360708689890a1a2237dc6fb0e190c9e2a3828514421a84193444f889e27923a4ce5107291d1e0208dc88e8b1214672444f889e2b344f8474387a6111a3a0c3fd05811cfe23884670a25113e227835b13d5113e4e8844e8e7b123c2894453801a1392227c44f08a631c41b9837513610cf605e833d07151cee3218d608e73071c68c81b5036e0c5c21d86708e6f0b7c17f4735801e310a398c02f1acd1cb667e8e3903b51ca62c0857307291476321851c8e3f395c26a892108451476285851d0a791c762a384810bda138c2b6870b0d020364004471983fa22f2384c1271b651c161bf8b9c8df3191479c45e1899a13141ca414b8296178237ac08b09ee0882379c0c500411ba604e8dfe8243028c04d81208dcb01fc50f43cf98d611946808c710bba020401d8db9015231bc2208f75079e345a370c081007602a46dc848f09d6145c68f85128dab12a4253805d00411b362ea8608897f31ac69b44bd8c52187c2e344af879a32b222bc4bf08ae12f2255c4ab095d004e0098fa88d47004c6c5469d80263ec2348c0131f5d15c600985708d1b004c76244c180261302338c0131af119ae0098f868cd3004c7b2466580263d12328c0131e3518d600986f88693004c1a4461580263cca0a2c013028918460098f548c1b004c68745f78026354a2fac0131d7917ce0098efa8b9f004c77e45cb80263bfa2d8c0131e0916b60098d388b3b004c7554593802634c22b3c0131661158e00989d68ac3004c4ea454980263b6228ec0131d1d019600980648a37004c2ce44fd80263a6a25dc01318f911de0098e8288eb004c67540d180260342239c01319c511be0098d6c88d3004c6cb443f8026363221ec01318ad10ee0098c948857004c30a4429802634ba212c01319bd108e00988688843004c396441d80261842203c013190510160098690815f004c05743e7802630ba090c013024100860098020872b004c23b4393987a3e0460d8f06860f189429f41938322064a0d0c1a1060d0e460d08fe4869b0af47e043478ab229b218bc11b1eb10c56294834c8627004c66c431185ea1bd2183c6371ac90bde4358f2e85e70ad44ed42f19a063872163c0bd0d9d0a2608b8670850f0eac1d3420f833a1d5416341c38026270404e8d528293004c0a441c1895207e4658419f85aa0b4427a8a12830316d42dd863082fb05bc0408d2a826f165c25a41198312063c0ba40f9986e2e941ac8b9881632904532854b14f1007e25d8cd0803b106420985d508990066242831a8027004c00c83fd02fa007c09b801d062a1ea43ec87d10ece04643a1863f140a184c217841d0ef21f8c56887dc803f1d0c058801d140a106c7e68746803303e400f813703021d0c0be801908de07740e18cc9003a069c62c86b50cce1a7c0cf87a51a361d6a0cfc01d08ea11a4239846f033e1d8c6c98758833f00746a84181826e1ea407c801f003a05f43ec87670b2604646ae86650cce1a7435a828903821e6c3708fd281f31e240c08cb701f106061898dd30f09007e02f801d00260ff400f87d1085a28143a1413780260af40c08137033e070e65b801e833f004c09b8f8f09a6335429d809111fa364209bc743033e04dc058c0b1002504de009859b026e00740098a0508363f2c7e687510afa1d1a0cfc74306260c5c4ce801d0ece1f640d1811703860c44189819f0689070e02f86690259067e26c801282ff10cc0ae401d82fe007439d417f9e6a00743af41378c8a13542e3401d803a004c26c81370e85007600e831106260d1209bc2b1003a03e63c4801f80260c4418987d2803b007c00e82a300261d0c158806d026e1e042cd834300260ff40af80f882fb0fec009415f8c823b4a09bc2a705621dfa089c4d9040103e63c381130f19007e3a1801f05460a9c07c411385be33d207cc01311d20ff43a0801306220c4c18a831701223fac0ca827704ea0e1c3c587c0803f004c1888313003e13641a2401f8e7e0ac43a1401d8e860a9c00e87410e860a9c00e87a1062a3e4c3d4401d85461d0c158801f002609747f581c70039007e00982a304ba3f040c682c3003e083c66b401d9f82063400e847305a206cc11040b189aa0a1a048c59b053d007e66a878104ba1c72009c0910162004c09b847508d2162c0c08fd701f2044c1888315062e1ebc69b84470f96057c2b383591801004e0c08fd701f2024400e8473062a0c5c32180130f5e34dc2248cf90e8a06a400f80a1044233fc05d817e803f190c00e847306220c54316850b044219b467f401386220c54646817d0302190c7eb80f90f5e1d14009835906ba2b045ff850b1c9a04fc38c8f74802706047eb80f90f5e05f40588091003e004c178815f04f23614087417d885a02c20afc311062a0c5c5f78c090766303209cc591055216b209bc1c3087204dc3be40f38c46182a058c0910fa2024407c87b101621f542eb8317062a34dc321874301e6142c65e860d0ac2112420d81130c7a024407c87b10bae067c72f87a319a60aa44e1413180d214f2079c1130e8618f40488317062a03e43d88d370f9e1e4409880f30ee504c6048874301621f5407c87b1027e13f420d809101f2) (ReplayFast.packedGroup 6 0x235264ac44901f132360448350990f132c1ca411b87820f5408d4861812e027401048578a7620f647e80d28723218442b83911079320e0f08c83190b132c7374c8383c2315c29d4c7d85ca248a422c2dd108931e62cb87d698df218416f885698d3040c0848020928b18f431c894492672184175883c90bf16941ff45cf8b9e24cc158885e8b9f0acc15b885882ff234c468863702fd165e2e7859702bd316e29085230e5212f2456c1d709611d8e1138763115a315e2488e6e98ab11f41564c47831a02341f341c3838605d22c5c48d0b15256e0a28f2c91ff23fc155895a98870cac6e94c378c8a3e6c009848d0b8d239647c82a711c9226621a842d113130ce00a8332985f105c20c83c1195130b61b68371156130ae1ac8b7898532de41ac8b74915b22b429d4c27804a0ab2600cecd053d2ffe235833292df0f9c16042ad83ce0ab245fc46308da162a1abc089028a0d5a384c0250e1122b61138763166219b23bbc96f0eee22b417188be951f08ac54848b585f60e544ed85571cd914e632284c11b3614e42e385210e51229e2d28123053e09bc63642cb85f6048c1658c4a90c72cfc5c0822b16e516be54a8b81045e2dca116c5af045a2a3a3b1cc010ec51dde16d82e911691d8e6938d25092201b44b28d631cce00e45ff82270f12135c60483071f362c146f7851713d2262427687a510c60c843bb809703520434010851b1eea1d8c1e4820104de03da3bbc96f044e229c61382a3078610643bb88b6984f1cbc13b83c307a210644658bb397662df42d58bb690c70d1407c833307d60fe4431496f85ce0bb4170896e9843273411589f498372a841148b4a981b2a841178bb898033d9c248871e97ff089c26b806d1a4a034c01c8c0118120cd45ff4c099a663e4c0d48d089803034c6e983451bde1d1c5c4835b17192ffe5c28def06b22e225fac5010a0e02bc54541318c8604c25f7c6430a0e18325f4c47f08f62e725f3c0df01c22da25f2c9db05392f862438516974336046204a138a9a284a395c0670e552cc62458c72871b02041c64b238ede144a58fc5a50a351bee2ed85df0cd1168617c86310df6168258dc62309f2276a58ccdc307c52c5e3218538961f01f405649bf802a26fa586c555195129961fe8d6914c9033e0c58197019d2c1632180690a7d0c1e30d830695ab1d8c1004a8d878621c24e3c9c7031238ec23587629517276c3184a6d857a1ca42e34a6594ca0d1206ac1a901a929961fd8eae9483166c15e815e944b19043b048eb854e23aa48bc89d11fe214c732891683bb12c40ee4a238c6212c44ed81dc943f0eec3bc4a1d8ef20efc45947ed81ee00822d0c5db0729114622885a1072906960d287ec942715541f149ff8266326a4fdc3b5077e2b524fcc0ef195127c65448a8d07662a2a4f5c3fd089927964c08887054e257a4edc5a30b3e0e524ecc615028a105a4ebc4f30c6127562328a2893a30efc1de8bfe849b020c12649c389da0e524dfc01b024926c60c781950626337463c497d8b72170c318496d9f3a1194639496b815e1f124b3c0691cc125960c5819701ad22ee45d82e112d52576310862f0a7122364ec810090d7009c23f8e1090d3145c2e8839490cb172c2e3481f903e0b8c416481b8b5611f47c647f187e60d123f2cd631ee91f8e4e08dfe8fc30d143efc3eb07fd0e4609983908fbb0b5c2ef87488fb730f431647d990360a9c41447d78f8a188c0af47d580fe067c10e47d3811226ea2cec6430b3a18223e8c4bd1b391f3e4b682e313151f361fe88708f5b1eb42884295837e075c2ab82950ede0e523e5c01d08911f260db851b072a188c31484f88f8f0a9c4b347c58afe1f0e32086088437086c3a4c1b70e911f060c481748f77188c30d85c68f7305b40b381988f6f0fe46bd47b58f6a0ba417388c88f6b261417688b88f670fac66d44bf80fe13dc64e84bf06ad1ec627a81808f5f123473a47ad8b9610123d4c03b015107d60fa8d208f4f0fec19942ad808e127c15647a588560b5a3d1c07d015103a607480208bd717ac2f88b928f2318543c847a1976a2e9c1b48aa28f3b051420a479b8b9601a420247998316065c06a47978c3a18a429e479590ca2594446479392fa0a9c4ae430f86160c3c5d046f189ba1bc23c8c4f306ad1e3e30a84168f1b050c01047898ebe34423c3c1b70366145a303c607174e0d645ce411b823603da3c2c9cb0739051e10c81471a8e307a02cc05900aa0662294c18f18de30a4294838a879b0f344e9478183d2287228cc47d0a310b2e16581988eff28241d2477d80663e0a3bdc48519e51aee1df86bb190e00623bcc7790ef62c7c1dc8b0e8ef70eb41d78b168ef33a245914777919628123bac0c718a1146e15d851a8ee70d4c1a884f30829113e2278d668e63113c39844ab889e12aa0c0c44f03011dc62278e3c8edf113c7db476d889e3eea3b5c44f1f791a4622786908b83113c2e04767889e3dfa3b2c44f184d01f6227807c8aab113c2aa454d889e15323b1c44f18411d862278f0c8ebf113c652475d889e35ba2abc44f0aad1d6e2278c2a887b113c21e40ef889e03ba3acc44f18b51c8e22787228963113c2584757889e32d220ec44f0839101622784048df7113c62a40e5889e0392318c44f0c61066622781988dc3020437089ba8ad711f437d856a8eab))) (q (ReplayFast.packedGroup 6 0xd4c55687110e4615cc0094213856e20aa0d0c0c90331057601784e500dd04762e78eac822313dc4ad86a280d70474088859b00d61b7c0ae82131f1e06840698e6705420ff41cf8ec8842714ec0aec4d302231b7c0ae88fd023a04440ae809f01320f9c0358797054214ec26186df0342358c749828b03b625c40fa851d05460b54050808f04aa084c5028e2e84ab3a4c16a8254851b0dcc5c6428b8222057411a8d0c84ab084c17f84d50c7618dc4c541f587ce0a720d0c15d0dbe23f465d415d81a619b4035811d05f6044429d8dcf1b223e6c7808307046e0a7415081491a1a07d462184b10c660a8c16a883f09f6084c22a815d0dda1ac40d04213886a10cc46141a198b238ba0aec2ff12d225fc0d088b680d701ac0ae88a084230ec450f8bfa841f083c6838aa2841f0ddc1b88b9c80d7044410786df1ba60474292815d0a761e5c1088255073e084c02d84a706a201aa12ac29f030e0cf2108c28b051a3002107c11100d604740ae826f0422097405082550dbe147410787a5067e39ea26ac2ff116e27fc4b4420f8ae2245c42588ef041e225a1a8c4cb09f908460ae853a83f30d3c1a8846b002a076a035c26f02ba04740888d9101a61e5c29d829f03f20144686821100d610fa1b2c90911f20ad4426415d86ca05743978dd282bb0444284811d0a06276c26a858f02ba1c8c2a980128b1f0444284850313b60bec29a85370aae36442c984a9053d0576088811d04c2097426a85090a1613ec12a86df02921834319815d0f4a2dcc088850b01a60d042c7415d8ae205723d2c7a512fe22dc4b4820f10f11e9615982b11109057648b843311ee057447744d5823a044417d87a50a6a14dc2ab84d48f4b0474145828d0222142428189db1ee2164c21184b50e5f0cec06946df9a4e0d946924565883212bc3c7412d985a1b7c1ba8aaa823b047469281110476349c08ec1110e5e159409687a50fa2328404f80990a16130c71a834306721cec73385211d4a0e54010811d1d3e0ffa3e8cc4f02211e9626985648e5f034c1a1856582223c04096c12d0e5e1c42098c36317ad04b60888565026208d4050812d067e130c1a183391ac62dcc6e987a50b1d1db663586068ec703c40cc45658aca034a109c1110426343239bc8e510991cbe26981308e5b27d41be89ac8beb0ac4152886c8acb0d0c098c53b026217d4396811104720c1c2b2472d822214ec11c830705a60b5c0788067085117d609885f50a751c8e32285c68beb044411b83071b9e0b5a098c53b022208ec09880d283ef17d47504131826207dc096871106820cec6e98b730b1f38bc5ba836d140915c62c785708dbf30b45e846cd95620d7c5eb466791fe220231cc8eb10a507de322812d03ed163e71582eb05ba23d22b8c89d1c9622522b2cd6305ad135626185928983098c168442b84ca0b4a1c8c6391a7d0b2e3668448825b04b41658d2486cb08ec08842cb822208ec069806d025b044428e812c838307045198363147107061be836514e904e64598a1d0dbe1de2096c12d058104be077876c825b134c42b864509a614fc02f812d05460ff4098852512fe25e443c88b70c6e04ba098c149022104b615184d30c8a14fc1fe8525140a10cc216898e8223044426b8c8502232c14088412b89aa165c321895d1b3613043e887230ae104460888cc919061d8c491812b10aa071c756412b9246044466480bb1a1a04c46418763025612dc09c81c711a6210c46e88db119a10cc0d48737109223442c7812c827304440958cc903820444641876309ae3824466412d8596235a095c1110a76262428b84910a75044608884b7124604c464187630986135c469884311ba236c21982b50e6e2124468858d0b2210ac40c88ce822304ac7cd8111037e075c49181310ec604b403681cf039a399c069872f011e00e412f825d1812218444f813912720ad4496413990b224cc1c8412d8a76044409680d313d21cb2096c53b022227a4690412b822214ec0df81d7025601b473380d31ac627a43c481de825727a40ec41118262396c4918c830ec6234c42188dd11b625143b181311906234c15a81a31f362cac1828b7f0d6a199c38d8111053e04ac467411182223554733412b856a068c08a8139025a04ac2b28c269247134c098853b11ab285461b48a189a614ea228c64503ef316c29f417f88a218c2098c17f114204c40fb8b04826322840988b04914305fc0f7817f114206fc0eb82a319061d8c16088cd03521cac46a80bb1c1201ac34848d582fe347467e89e90a75228632282bd057e3e3c4ab417f82fe228426b813189320bec034864309862fd409848a18ec6320c45082bb02fe0a8c46681a91dea2352450c17f09ae1262448cc6f10b105fe582889102fe0a8c6418763057623320bfc17f112206a40698e671f36035c04e82a104be11a2448cb0502fe332415180d31ac614ec183868b112206a416b80391a123e4c44fc53b09f61d8c4508935113e248c17281a0914324ec71888a0912305fc06989651cce358c69180d700fa02e4448826f0a9209ec07b853b01a6358c01c89e9015a3dd4771834507d60cca448c0d70172348c29d80d305821914532853e82ff2c1464b806d19061d8c46e853b09f60c1c15188d31c6205fc72f8890992f01b464b4c998812112264bc2c119061d8c322853f0a4a) (q (ReplayFast.packedGroup 6 0x19ac009810f04e605bc029cdf113c5004e0cd8043049e05741a088fd0376004c0cd802f00de0134029828b0ae620ac1ac44bf8bea39ea145c19b005e01bc0268053097a0e2c1ac424f808605741fe8341033600bc0378dcd0b7e004c0cd814f04de08e41458ee7106908e64f189b713ee15844ee41dd929209b2028c043033600bc028806f019603340ee842906820ff419d84bf0eca368412786b3047230f430344bf833600bc028806f019a032c6d184290132028425f8235049d12fe1478a27136a32520eec043033600bc028806f019603340358da306820ff41fd833b03ba36841278cb10d66118c23689f9097e26f430341dd9142066c017805100de032c066806b1b461a443b286510b36234432085c703ba181a468c44d01f1228615e8cc680870d0402147638c522c6a375cf6d07fd010e450804300ce1bac3b1871116ea066c06680cb13be03943288c2a91431bac0cd80430196033403382fb01ca10a40cd804301960bec033802f0d2223423b1c2c10dd6066c02180cb019a019c01782fb01ca10a4010865100fa0a4c30388a101f11c1e0168cf081db03b43b146eb8336010c033870711b61bac2148099005e10fc18b86290b46348411a8d1291b7010c0cd87070132032c0668067005e0b0417d896f0852289c46e88db0c0d237647e819a91b731c419d82f6917739a445d8bda8e5f1cbc28a47078086019c38388d091af0cec4ce48d18336266c32888fd0c0d228603581eb0a291c1e0cd80cb019a00bc04b87070ef200842fb819901da1cd63be82808e0f0b0417d86908087010c0cd802f00de1cd4383877985f61c444ef47358086066c017806f05820bec383cdcd04e700bc0b18169089d010e139819b00861bae38883a991fa39ea021c19b005e01bc029804304e605740268051009e1c1c592838b0026066c47e8359914239ea139c19b005e01bc029804f00a20b04026815d00263004314838b106108465778b85172615845b24043833600bc0378051008608441398711033600bc037804d009e014c39a89df16ea06641ac80a70a522de2139ca0907fd08460cd802f00de013402782c105f6066402183ff00a2014c636899d073a05046e6415d82ba066a021c3f904220eac0cd802f00de014c02182730e222bb45bf8b7716ea376435f86490dd509ce0cd802f00de0134028804f05f60a647b8819904ee3734335828b11a108460cd802f00de013c16080511ee20fe46e6819b005e01bc026804f05f60664029866b051605041d483e304e6385c314838b191a03e209cc1390ef20ef410848d38c5618842e348d1828235ea288c48d0ede17e428848cf83a604da1a7c8cf069d1c1657883ad15ed0dee1bd8a990e0a2e621bdc8d106f20dec55148d1976a0df454f41dd891a145472985f903b90b2e165844c8fb719042e347319c321f6c39848cf89de275a3e8c7d11dcd09a613482a0919b13bc279897c8fa310243c543a388120e8a015c7d1005a00ac54248c9835233b23b0c78b0be907763b081dc844b0e1c1c286b30312065411248c3937a108245ccf5d182921ce17d859b0edd21964398865154521ce1bb835d153521961af8ba683370d040cd484d8a1a21923edce1916420eec60b47a58c82182a0cdc19b041d0bfe17d8a8a833712440cd82ff172a37e42758dc10e72172c1a1815e8d7b0ac415288728d6f1acc3ed467f9f5a22722eacf3f1365066e0cd82ff0baa083c15e8ce9092208dc426824f0b8a0cec2dc85c3026e1e645ca8f2f0d7a18c22eac20f006601bc026805304fa1cd40cd82ff0922170c5ca84eb13763da46e0838b0baa332c305862f035628ac22742558a0a276c0f541f98fb608f20f5c0690ed5066e16082fb05460bfc02f827d117206ec19d820f172a08dc2758dc104aa276c0348dcf1b223e943d28c010ed63cbc0cc81bf03f2240c4bd819b03d6175433f860b0d6e18cc18248b999d2083a45bc44302f118e631c86669167166c21f48ad87fe312c7c5899c8e7322b4427873911f522b670d89869143220c4bd82b11205227e03484b512d51e464be81371e5e1e4244ec9b31e7e377244bc6290c4a157c25d489597262bbc420c3bf17091d36236874c8e6f10dc42045f58e6e17d44aa82ab10f5216647888f905be242a2a5c5b50b761dbc75c425988fe152c12c485795c22cbc1da8b3290a72dd457683b516f521360348eca90972e145c98aef1bf62d92424c8af11920b7c45c4827940a209a421c18b02e120ae25d838a903310ec12847d1953200a457847a59312344c034850e8e730ad4489446f9b0611ba398cc05077a2ff2397c48d0bfe2c8a384cc6d07fd1b7e2268ee68d77118c78f424f9b4601446d080bb049d1a8e1f382988cdb11c47be466b802232ca31bc39f09660bc22edc3b70e11173e15d87388b1f09144e3457180d6259a2b0c02d0d75154e232866a89fb0efc77944e58b4a1582215c5db0855029611a80a489ab08d46ac4147846a25b205fc0bf028d12e60df88ac8963050c781445583ce12e21a8c3c51b8d0cf61c4839e85ff32ec0098ce8851705b40b387308027004c11d8cba8027004c03583410c8a134c29f87350a4a3a5c5ca42558582276c12a401380d6004c1a18f9b04ab0b0439a803311d225bc6004013868232ec284850300d61cd41a18f9b006623a47d385ad12e2) (ReplayFast.packedGroup 6 0x65c31786ce811b04f4046428f929239ca0a6c14d0f9a1bca061c50f1bea19b42a980c30d3909a600d80f707360d520a6c6f3067e0532037c42b00de07541ca40c587120e7c06241d3818212ec367414d8de6123c0a6833512c105364b686f3091e09bc0a683d1066a0f0c25a414d92da259c37981b3058208ec49681ab046e3b8413781d3063e123c28289db05f60e7c147814d0d1a0f0c25681d510620e144ad835701ed053623685d10abe0e640a641d38de6123c28289db063e08dc137826903a60f0c499496d90e21bca3c7c9d302821e3a25ace71096925a65b88bb1169e3fcc5d449679e2e1bca25ac0f3096a24ca4b0c66d1b822576077883086af063c1c5835692b703041c54955828a1062379c6f3108707ec009406d80da004a2bac5ff0ae905360a681da85b3108416c895487970f2c6e342259bba089208ec237023a30023e0c38b0a521f020c9c48718a6128c252875d0326210a4abc76b12452556189824a928b2e5c5cf83af173124fe7cf8d2a87633bb41d88eee927707ac301862a9273059446848f18bf217fc2bb88f0883b06fc0eb841c925f24bc1cf46f38476034c379491787662e2a062c387070a0314530478f995a274c236878e8343016414781a08de70a8c48b86f292671a34057855e925f0aec6eb48dd842a2372496c44502f1248e685891786ea0db454c490b831e06240b842699fa209a2484c313183d09a6210824b032a09a4189485785a2063442b46f3940a20a2060c0c10de523fe1c580c11ed123e6076876681e7187407948f79b2a0b0247acb0b139d23c625c868c8d1f0064242868e82cb05ac0b2819884ab0bec286825491df37d46e08418865f0fc41f5832f0abe1a32475c75d18a523a628688e5815e182a46ec3e70541236e2aa8cac8ab3272c1ce82d305a2156471248d38282104a384c7090581094e21582d10876094a468c00d1e3915d62ba85f909561a32315c6230c5218ac0bf48cd89d63cb23c2c7851b8522d622489c8914706fc0eb816d02ce01643b844f389e631aa450c1690f451dc60b681670ee1227e4e286d9163a0ecc58944198c2a106244cce13026122064f889fb14322b1a43ac0af0c11215e10a82d1031e1b52401c5ab08fa176a400c011161914b61f8852c8d230c5461942af92c20a9c4c141f9855e0ad44aa40e583f21144072455b85d233d2155c55b05620aac4a6455b90ea0a9443343a99016200c16f880083f3134c072411d832a06e462340e580d60ea407282010425039608e83a909ae1c4407284c3099614d429b85030b2622d44ed82ff0ab62e82072c11d07521c4426184cb06723a4c3cb829f053606541308c5108460e540fc8711053e047c0728039087d0e3603d838c823b047410083a90b4301ac109c2130d21047626b811d0a6e121c29a83a90986215c38885a10e6622d443bc4eb1729168627685a10105215e47e811d8752135c265879718e604740de800f045a1c4414f829b032a09746d643a99bf2215c10083a890af37e426b83a88cff022c33f485390063ecc4054085810a0d5240ac29b0532276c0ca84eb188d20360ca8c468fd3203440a82b50fd1212e0428198905b09fc307481f87aa11321b3c81f05d20d9a3f8c3ff030e3afa3f3c28101da15222d3c7f107fd0d9e41682db104504c62d3836706f204c22d3cbd317ba0d845ec42e38b4e220417188748b0b15d42c2839486cf2f441b38bcc8e970de45be436586ca268443d82b713051af62a68f3a84271d2c1588212883b040c20e40e58102085c27c40c981920392333c03d1dd1053600b814c8c73199c35e86388f6b024c3fd479189aa218a3bec76f0b4a0cca3b2c38b018a347239ac75d072916864ed85a08d231f9c40482b5100519ae2548e5c8b4f0ba416d88768a5b18c425585a6829b00540a68058897f276c14d447f973a2e141178a9886b31254639433d88fe120c5ef4253831e094a145c0ed04d909ce19e8cda84b300f40de421989760b1a0cdc0591a39057605d8e3a81df12ec1c240cd87a6113204cc2d305aa08643c6406f9d761e341684067890e13143d640538f6a24fc49782eb114501460288ac102b22a22028c15b02aa2c42021c18d1e79004e1a18012805f051420c40138682066c00980cb019a010c2d4802f00de028402983fd04b2004c0cd806f013200bc033804300a622cc1fe80a10196033402888fd08521f5c22684bf02ba03bc4f189b7049f0eec4f7415d889a214c5d688571dda079444c40538026066c03780a10086032c066806700a200bc1fe833b0b7223f40dd889f089a03e40298429013203bc4668c6b12b60d543c8852d0c2a1052037c19b0026032c06680430b5200bc037824f07fa057412cc10f1dba03ac07289ed03ae278c4f989dd04b2277a0aec043049e0ff403780130336032c0668051005e0fec19d877d037a234c25e84671e5e27e43c581bd08ca05746358feb1482097473c87b51249093e037819b0086093c1fe8e86849f010c15e806f0026066c06685a9005e23f43be81bd04de119c42583fd07f602b44cd815d00fe32a417c8c210f1624920aec0ad137e2c3a037c0430026066c06580cd00ce01ac017809700de1df4430815d11a603b439a415d80de053c151826f07fa3efc11c841b01de1e2c502898080df040c010401380860ff41a0819b005e))))) (q (q (q (ReplayFast.packedGroup 6 0x12cc1a2412d84fa022609c80890a1602d2078c2d1042a1e32044c5630112140c3c380128113158c04484c30b2614d419f83390a6e06e4281878711fa08dc284813901e20bec4ed82ff04c215542ec899d07fe04b4736850f0eea0e4a096c2fb0ac6142428182ff0bb21e1c47e827b1426112c4858c51023b273c5ca40f1867e19ac16080e4811304e42b185030f0e022411b80f1139604b4223887111fa0472096c9cb025a0c1c4a4412d8e221d0422585e116f903c604485630a061e1c47e813901e204b43a0871105ba2dca096c871089a047638882c1025903c604485630a061e1c47e823701e20434767874112160a043a380e51a0a3752078c5630112140c3c3813910e20b040728303068902260dc82370ac6140c28489db0112097403788dc8113158c0dc85030f0e23f409c80f10b960474183834b0aca0f0c46584150f3a1044044897106a51596281878711fa0b747b1434b85ba2e3208ec1390ac614242818237037203c43c388fd0b960fe44ed841b0e8e112c1a28637023a3004072896f05460d2c2b245cb8b9611344388d3d003e2e3477388488b9709ec0eac2751cd503c62b185090a06276c3c388fd046e04e4078810d07f23b3c0218747180218dc1a240f18a12140c4ed81b90f0e23f411b887101e209bc13a826104be03942c981d5096600842e583fe81e321c428485030f0e23f411b80f10e1209ec4858d05073e0d122f0c433083e20da2e5c1790086377c0464563827202d2257c969172505365d583b3176d04e61fe84af0272142c0a644af90e2172c2f084af027223f413781791a7a007c2b18bb68b97172c32284d302720a8c20d853f0a4a15922f0c27b0271172e0a681388acb281441244af857e04e611d81390f1214142f084c50be614341fd833f095e0a0472282610cd912be32088e90a1a14142e5803d04ea157c1e38ccb079904e62b284af05020fec1d281b311fa1c8c43881388e4705e400f87fa8acb12bc0d988fd1406248a257c565095d19b626c87611bf11596284850309a6172c39144af888e26bc257866d090e23bc1fd85648cdb12bc3c7844d088e1eec1fd89a70acb0e9414044af889a26bc2238df50cda1e3c257848707f61592257c7bb07f612bc4d3478f892237023c4c7bb0e3a1e923a6c345073e0392046c90b0119032674280c9021d152e2a58df28e4f107c21989948bbb1f643f740cd8c0a12346e08f99019a111c6fa89af0cda17743b78c2f0aca062c605471d8a0a180c426469d85f61a7238ac78908a514b629687928187079406146cf8a5e233a357c2bd11651856115871c8b1f028446444f1831e163a124c4f104910c0628283008acb18542b2469d8c862fd20e1c1a903851a3661b853a8ccf166c536421b84361f72332c48d0cc918ae5f7853a8133099404c426781de0e1c13380c08ba31e3c2338cac8ac72e6457c856116d5154e48b8b848a5b0ad44a94519865a256a287c9db0a3112b616d88ae84a30944126818f195503c65f28c4b031a1fc205ac0f1016a199c07880b51dbe13ac0da8f17095a02ac28789c88a33203414e450f878e0f5450888d1028a0072256cedf09d612440da873f0206064a136c8f5139104f627687ab1a8903c605a80f1092222f447e88770a2504a649480ab19f209b2078c0f103f602d439f84911dbe13ac09480b501e2124476f84eb1ca606d40fe82bb068a04f40558b94827b13ac39f8515106204f436783151f8e180c2fe852d0ed503c605a84910a2613ac07888fd117a2e52078c0b50922144c275873f01e20ce44ae40f1816a124428984eb0e7e03c4094c33512b903c605a84910a2613ac39f80f106762572078c0b5050204a405581b50922144c27586bb0e7e06ac25680f1068a283c1fc833107d6255445a40f183a603c409e80ed018e2b52256c1b50922144c275873f04be064e0e98830825302d428a8491137a33e472982810e7e064c1368dc3027624a4094817102f20ffc0c5876b07e20d120c9c4910a2613ac28a8ad11ca61cfc17d825f03260ffc2d2876b01f10cbe19789bf1ed109261248e3a865f23344258f68832711143db40b5829a02d2061c5ab0a3102d60d98193095a030c05a8275021a280c19744b588da167c736432f8e9a174400983ff065e0d120c9c1b3016a09d411b823b018612b42f1810d1406053c1138e6b032639ac3888f77025a2dcc5c18b7505de251c24286af16f61c541d98b4c895b02d4061810d140606cc248823b04ea37041ff8c4b03271c4455640b58186053c0d98281047605e425685e3125a22dc30185fd10e20e740c9802b0f160d945768b8316fe02d45bd44ad818608ec0bc84911b821d1c5ca446f96f62dcc59f8b791fe62d8a1cdc33904010e6630e862a818712440d9814d03720e6c140846f1bea3d8406180130e722dcc458885304ba076475840c38cda030c12f839888df0e6c11d8491036605342f187790e722bb45b98b83152a00a40aa846f16fe11f44fe8b7b151a37e2237c4db0946129419f8956873708ec248839b1b823c5c40f89c8873709d40dc8237047612440d9814d0bc63c5c1e3815b0e722e0c5bf8b631eee2dd45bd847d0766282c3508b4c82b71de466084db1822128c252829b0ed61c445be8b73152a3ddc0ad87f6873310ec237435793b6158a16ec7270ff2208c16e87fe827b) (q (ReplayFast.packedGroup 6 0x12443be827704ca108450082cd0f4a02d23bec77d04ca230a3bec2530502181450046fb892209bc327825285b3124416c84ed0df6149c28946fb89220b642768ee90ce2050c1318cab0f0d058624888fd00721df437d8f9109da01fc2eb809902c202a204cc1c9039602641ca477d807212443be8d5b0a2a01ac054477d8a4e398237dc03909223f8c4948e7f121104be205812e8ccf1bec33347758a8e037c4464761914a01ac3fa475f9a4e1d3600980d28e83004c06b473380d6220c158897a8e4f17cc3e1472389c6083238ece47123d1c263e3888e8d7b03e46f789228d3b01b4691467d8efe1e12327c2370c9e19b633588bd00d60232335c2371a91193e11b8491137a07bc0fe84ed046e3104784818f060e379a2dcc50b0de50876110821d09ea38320bbc1a902ee040c08485b881ef09ec0fe80f68433144c27582188c8b0b9c4bd45e187a20d122b8c3c90641098e00d8263140d0c16727893081ef01ac0f780d301ee08ec248826f0ae23e546b1819f060a178431ec06b1eea111428a430581a603dc11d826f092215c415f8d631cce00e46b486451a1235a46b1806b0a2a03e400e83fe81ef034c0f781e1036609bc6b18e670c9e067c31e830501ee01ac2f0c8bb0bc103de7ba875f079203dc43043058756358c3ea83050bc118f6438863c8c9f06cc0f780bb1f2a19e43128de68c7b399c6b1826f03660afc06980390c7a191604b8579868a0ffc3f083310fd90ea639382c0860b0ea42bc83051ed6046a31ecd090c0d186e05c80bd17fe3e922f0cb8f15de2cb452b8b93004a31522ecc3ef13f1172e5da85ed176d170e63e89348047008c0148a3c8b77120423d8bba838b127c0e2401d8ed611241f6801c8b7311a40b243ad831e3adc78741c183820eb22dac3190c0d164e302871c8af32d2c5dd8b6d17362ee457d83bf0c290dfe6078ad306fe304a2b7caef17160ed45c2456780722c3a1b0cb8d170a0d845c4456580b6008221bc4371155158e4908e150975147605787a48a330e641fb411b82362972288cc190a2230142408c028a2311ec23e8c06834f30ec0d3450f807202b209ec13d1401142658c8280881f103c6464477890a193a215c6230c3614421f3c5150d7623920d3c42b072906960d381a487532e7c5a18b670c2a2e72182cb29166e2ce430a8b2685832e345db8bb516d618545a442a18102355a0d0c3e703420a82108c36d1739031e23b84d70422031c5984211811a083a0f6ca8f1589046e5248a5714be1854529411196b601cc56240c7836614740468e9307fa09ec13780c70582143c0a78e5f07520842063c26f037211dc13d808d1d260ce425b83fd058207b44b885250f7a3144063895b0222063c0c4811b1f7e14220f6c2c104de06e43cb82a30a1e2094419863d034e0c1435a867d03da06fc1508187197e25ba287c509046a083a284c1b9047a029c281c0810c0d11de046853a842f085c11e43ad94e229ac1b58a30849f181405a408d849e07ec046432d815605b43d1408d811a0cb21c8c4eb07090cb612782bf04fa02d218ac2e90721023612782bf062a093c04684d704fa09bc18383450c563e6c3ef855e862b093c04686430b12141c26b826f060e182c23b853e811b093c26b83ad0c3602341a2824f07fe0fac3c384eb135603e2046c27b049e135c1a2824f09221e1c0da826f09d603e4275808913d228544e183f9078202341998453172902361968315015202321d6c089142a093c26b84910c190a4605580371141093e12785c5049e16fc148434b87720eb45d84293860e182a148c089049e004c1fe8345052209ec47e8ee70e450a462e185b90b520a4c2f1827b05220d2c4f189f70ade26da1a5cbcf0ed50a4e2e1851505231244148853e849f09f405a8293049e0224273848d0ace145a127c293049e190c2bb853f09861092149c013049e0a4c26185350d3a0b02149c24f0a0e190c1a28fa10c5614fc49782c11ee2098408f834a85233ba4137800d0695093e009824f06720a44127850305820bec29a853701122f8427684eb0ede1ccc1c28293172a03e422987708a07093c0448be1015621da148c24f0a6e14d4148808917c10a460df81d709da1dbc148866a849f140c1a28089049e0b02281c503011202ac248851709d62722281c2c1068a0224281824f942a27a417d8ee9092223f4137827b001a36ec28b89c30086242c2758f31049e0ccc30e8a0d114d140e0448a1513d23ba4248800d1b76145c27584e9089a0d141fc83c106663cdc225434b88ea0fac7cb424f85f627a47748491001a1df428b4215811214520adc00d002e146209cc81d10f1033625c81de811306cc066808904fe181411d801f0a1609f40bc8013046e1414246857f11e209dc25f8cc102b61c447588f77112504b65c28aef07762e32066c139011221c413f8139025a022411d8df30a960fec2da85bb019a278c4db824f0e4502364aa844b0086023410a4139847602241e983d7025a12346e089c8825b022409681390696135c26985370a6a1af443882fd05f632841c9c34301c90d2e0d9834a86a721c4072434b827221c4044827f002604b409c8089069615cc346434b891a22fc626874d068a08dc0dc89b11a0904e604483d702710b465e48371155108562fb87ec827306cc04485790b26130c096801301ca) (ReplayFast.packedGroup 6 0x16469d8f570ce1026e0a683a8807f06cc01f406f971a2dac1628b48807f03c401b823504f606ec13a803f00de026c5b982dd047609fc13d8275007e00dc04d860f05b207d4160c3d51d0903c601b827b04ea00fc04d80f10b3607d41fe8e8481e30d4c39c406f987601bc7b9409b806e026c20e86a2807f06ec11d827f046a0d4c13d8275007e03c430783d5127d03c601b80f10c722dcc5c18b3f17022d8c30a83ab021e039c26082dc81e3004c01b82c101e2069c169801710ae1eec3888cef0b190b0611382c107be05f471184af075e11bc1ea85f4875f0ebc2f6855285830b041d5893e85830b042f582dd172100fe0dd827b04fe08ec0b7810d0c1e00fc3138ef10bea10e42e58b8c8c4f18e4754462196da2ee45a586151775178652481e916950ebe5d783b3075e2e741ef8bb48b1b295c5b98b8f172607a42d5891286a7163413d81b30026043420e83528b1b06cc009827b046a08ec6958dcd00f616346828d1d0a7516363aa80e488b709fc4fb845b0eaa278c1d9858d1c4627b222dc58d02de023c3aa81ad006e08142f089dd13c2273430a89f5047602b400d845a8bc309fc4fb458d93de023c3aa81ad04fe189c310827b0c16277c10281d705f20bec4fb89dd139a278414282c50bde25420bbc7e3138231740bb456781761d02124c38504920e1a241cbf9180e0edc58a4209890608221f3c06d01a60e6e1cd806d12ca03dc47e439b84760e6c0cb806d1ac605843458c9f092239bc10081b51cce2594079808f09f601ac35d873f0e2a0f9c10c81df0c6610fc04b883f126e25ec45d823287370e6c284c23b0ebd0e6e0cb85670c3a18840358c61090e26f41cd806d01ee0cfc6b18e67193e07cc14f8509021a22ec73c4567890e01ac0cb83e6873701ac3564255890a15b20ecc06b110625ec15a8990832f0764243819700d60ff40f98c1083b317f4301819709720e6c11b81b304aa3f8c0ec439b80da1784035873f032e0fe466d82f3892208660358218832f01ac1cd81970c06111403686850df6044c6af8201137a144c72984b718c23fc42b388bb13c21dbc2c6888312f60bcc4c8456785f2327c0c2818d0ace270237dc06d00d603dc36ac2f911762782342c06b07361a14356c3fd11711a1603681970bc10e6e0cb86030bfa01b40d983fd0bc201b403588eb11fa033a0cbc1970c6a01b41cd463580da20f20cbc06b032e0cd43798c56832f01b407b818b032e3452308c96501ed17ce275873c896b098425a45c58e66240a2dcc5ed05dd1656243808904b2135c26c80b48af302bc3eb44e78c0a0f4c3d78a1513d2139c6f68571891a12a40c044cf88a61dc405544cb91fe273a1e4c57107922002263c4a90c16145a25fc833104a0acc40244a989d221a2030c1e700c1129e1df877a878f00c41e344a38b361f6a249c64f1e29113e0358088884310244d9433d83f603da190c06b067e0232177ccc5058a1a1435682ee859b1d2c5ba426583e2004a12bcc8b0c59085e19d8200837302843b84121859a085c19082810bf618040d98445014609943eb825707fe312c38889df02420c0c3ab83448243028c13287d703660c84166844507fe312c3888257024208f433f8ab48243028c13287d703660c84166844507fe085c09081b904ae028404d816702da113c2bc4321859a110c222839d064209dc1668445042e028c13287d704ae392416c8b1707fe04847688c81014220c2090c12100850c861668443088a0e740d98217014609943eb82570e220d9412f81b904ee0b6444f83ff0dd6235c50481231da228fc2b281e901362b7c2d58904859b06cc10b8be304ca353c30780a30fae095c0a78277053a1c445b18b7515da2df406f833d07761c1a10bc265105a06cc084821702de110c05182650fae095c13f827505b207d4265421784ca05bc10b826502de028c12b87d7021a110c16681b300250b361ff834506521d4a132c08900da0c8212bc2570112028413289e701a1099612b80890142242c49680351d41095e12b82cd09260f5c13242cd859a24b443843e188763a8a166c3e104af3b6c43842539c922c5a057c641098e133c43a40a3836602bc0508089014609fc12b413b8f8231aa051c253067e02bc05182570842122404d85bd1eba128c26d82cd06860ce45f1813b02ea06241c5876c884309f42bf877885b318747ef4257815e094c3938c631eba319c19f8606815f122c05784451d9d02be1a182d904a602bc25384db12d61f8c04440af85b2010c45b8253037212fc13b839d015e136c2528e58815f010c4858179015e01742fb8dff01121082057c6410952095c4b580af0c6a02242ca81ea897f0cfc12984bf182212a42bf896b0b720a0225fc1790086242c129805d0c22062c1a58281097e23dc26d44bf8b8a0a021a5c6010bf615fc3ae84da85b309fc129833f04f609d416c834b088610847ae8c11097e132e388823d13662ab2210c5f30f890d2e009832183ee022216cc60f184a004c6f28088859b18042fd854d0e690996051832084a7132c26182531c0e0e52129c5210e7504ee0c7813b0da909465818363160105364a2834b0299093606780f6818f01ac0634135826a330a019c491006639fc126403385b2010401e803309221bec072826504a60a04500857708760942132c2d9008200cc37d80e5007a))) (q (ReplayFast.packedGroup 6 0x23402e814f003e09bc13e827b00e623f411c833c80e7017402f827b0fc5017600f849100ba01cc046806b01b5006623b801880e7007c02f827d049a023202ec8fd047609f4055833d015601ac36a401f84fa05140d9801f00ba0254055405d84de12440a281b3027a007c6b483ab008207bc0d78017004a017c13d814f0e8e04645f183351d8e01740e187a900e215741878be7040d007e0a281ef057e04f41018073002e009402f826f04fa09ec12681a703661d1c00f8761016a12dc18382d302d21ddc321860a82d32e4c62a8b2c827b04f40a2c8fd028904f60398017004a09f40f780cf169e3154593409580d60962039c073012a07f45a580cf83fa06cc248826f0926193c043813d1a8a0c1c16a409580e623f411b8169169501ce04a8169002e0094067807304fa09a41068095802e0094067807304fa08ec04a871904d3151c5dd40cf8406005c137827d044e1c645b68b8f177627cc06f82c51836033c6fb8d69029e1a641d58dda80e701cc134823b0e322e3a134c169171d09463a6808880e701cc04a820d84de05a45b6409584de08ec38c8b6c80e7010400b802501be0b1412d86990cc201cc7918101029e056404a8071041a08ec056420d82d21d1c56b416983fa05163a68144812b005c06f802504b61a64330827d0d2a1a0c6448f230202053c06c870b035e083422c845f09ba002c024804703ae02540678acb06722b72067c23b087a23f204ac4910ada178c0678f2b0129033e7a6844f052902565678337159101ce32d802502aa01cc04a4017819e0afc00b88fd0f9a05a211bc2370cd905a615f8168848b01ac28941698e9a02320adc47d02b5005e13d801715f9033e13d8017019e2bf20adc5ef0772051a067c15b04fa09ec067808d136e0cf2067c15b108609f40b4806b067a0964067416982b606d40d9826f04fa09ec0b48e1308da2bd41ad8af882d302d40b481a78e8e05e20b4c1b3092221c40b48a1513d2270c0d382dd15dd056e31a808d028b022445e40f7846a275206dc6f31cdd005e06d837d04f6005c54240db86ee09ec00b8a8904fa2bfc122826f150e036c54180f7011713dc438804104de09ec0458c3d1366227433f82930a62056c359814503de15942a0826881ef0d7413d8af481b73c8c30a401784fa09ec57f824504de036c00b803904fa09ec57f82450bda03dc1378251050e08d403f84d5015202b40358465145236144a14287850e2b9461c80090e023c42143c36315e9002634080d90011076e0fe8c768013151c00440db892e21c41d58287015308d426a8dbf067a31d200bc27d04f62bfc122826f08aa21c412a846f098e1154281846f04de0954040803904fa09ec57f82450bda120400b81b303f618440544017810210247c08dcb08e20e9c00b8deb18e213bc23584dd15fe151c43881db1e820e0c5718af115c22bcc16284a101b5140e137825508de1154438827d04f62bfc12285030f161852281c87115fe2b9457383b3050d131e773861515d20de4572446f84f609bc575445584de09541d5824504fa09ec57f828788de2baa12ac23509ee1754514424584f62bba07bc27b01ee2bba0a3c56d19ce1c9206dc1b10612118433b86f701b60a1c12a40f7844e03dc45e827d04f62bfc11784c7150a2bc40a38039166231cc57d8463048a004c51e4245847e01fc4db8227090211541bc8ae115f209142a087b9015903de13e827b045e131c0fd89b7150a03dc26a44c784f62bbc1158ae2855b009c15644c194ce08ac52544af9486298c540856114e1024615e809088df1854571446d88da0cfc57d446d868228f45ea8a85011e017c069846d0112078445e446d86ea2be419a8af300923c4c32c86ff1b5e1d1c57e443d867a02aa21cc93700d6203a213c44508860e7220ec0df0a8e30c220bc16d0bb21ee21efc56719f9065e3028196826b109c09a429188b60a421d7c59f1d81058611d81608753050c26043678dca0d86035866a86a706d43e4406789a6019a1a4c0890a25098e00d82631956281a14cc4c50f350a5624788de852735d425986b284b335a411d839b0a29077e6328348837701b40444199809237446d4407d8c8634a40b4807d09ae14fc745811c82d30f5c1e881638c86135c149407d80d6142c05584450a0e140432181630a4601f20b1c6431a69046e007808112a901f62c284c6807f312c14a8a08806f15442ec4015807e02ac01f827f006e005419f859500f9026e1b3881680fb140c0544015806e005401f80a880b3047c14c401588b600fc13f827b04ea05bc0b18169021a01640cc887100fa020403d819f0faa005410088fd04b2183c23385d9029a0d8442c8621023607a4758401580b200fc22d827f04f609d40b7816302d204340cc81bb10e201f4040807b0faa005423686bb0bb2183c469809a802b016400a82d9007e116c13f827b04ea05bc0b18169021a06640dd887101021f5401b89d903be312c2e883ff0a3a145404d41bb90e2005407281bb05b3118c0db81da837721c403e8c730e3e169a0ccc163020605a40b7845b0eb219441a080f88263258c153898481e30b8c4484059807e05a422d81630b620664081810d02de09d413d827f006e058402c843d0042242404086290c4a14bc29584bd082e03c41f789d281e321c42af8395036e05341b2813080b3) (q (ReplayFast.packedGroup 6 0x1c613d827d003e120c03b801713a20eac07080751bee1a64364800100e2022c0b38111003e09bc08a83eb17e60d1c03c82d500e5022e01c808f0115018600b807701c2014403a8df701b2007c13e8511008a0184000408b986a02b203ac04501c2007c16182c500e703dc5ad40618072023c2a3802501be197438581010ada053c176802916b601cc61a8d0880a3038403b8045002e000401280df003e09f4045851100a2036c0aa8133180601d4080865d0c920184088c32517d9018600b804502aa000401280e101be040432f865500ee0514141801f034e2cf4023806080eb007c028801701c200040228077011609f4288813304f62744241807517da045431640758a22036c09989d1090601d4601802501be06c418580490c961b2c1924075822201d42108bf28267036c0aa80df077e1c1a06dc547004a037c56d8ac5077e056c383831b01fe054c35f85e90cde070a028c04500ee17b400f827d01161444070801704f6014406d8155045e04cc177836b09fa1b643988b5908422fc206dc5ed0a8e03fc5614051808a01dc2f6801f04fa022c28880e10a8e000400b827b00a2036c07f8a9103da054430a82c5157a0eac1de888103de2b040a78c9882a32a440f6841c81b717b401280df02aa08bc22e813305de13f41d583bd16aa2d5c06d836b16a5036e2a381b10812045406d815107ca0e8c1d0801b08e20d520a8c49d061606646d480710d961bc41aa411587d60452028c04500ee17b400f827d01161444070801704f6014409981510fa226ca0a8c08b003e18b2028c04500ee007c13e808b0a22038400b800104f6014409ec3bf153104be1f581ae80a317b42a3802501be1dd42b6814700a21c2c38780d90e0637dc170813d157e1084097413d8da63d3c20089b3025f2af42708f10811701dc02280170002009407088710756022c24085ed0eea05645668cce811721c41d58497008201dc02280170002009407080df003e09f413d8acd1d8e183c0ab817902021974369808b0bde232c3ba840108fa3d441bf408b808a038400b807710e20eac000802501be007c56681570202197406c8df7058a2d7c04587a0819f3cfc660844a80ef007c13e8bbd00ee09f4058c36f173d01de13e8acd06e62eda022c27d1726007c5c88045159a0a32022c017108203840008017170a00162408547004a006425387690bce179435f80450d8100060708843003e005c13e8001150229a40028077149e0b146fb86990d8a129c5668a7080ef007c421800114d2005c137827d04f602c403b84ae8163053c0aa8029147101de5668005803e210c0008a6904fa2a0400b826f04f629ec1de81590bde12bc24b800501520dd451c4005803e210c534827d1502038400b826f149e0014162847d03de29fc11387188003210c52b80e11086007c00b800100ee151c24085ed01fe02c40678a3102aa08bc09982ef077a292c53784210381033e2f6848110e23b8c1d5813306e628da058c01700ee03842a385ed01fe000442180b1029e056401480cf10e23b8c1d586151499033e0678a6e81ff00b41df8018819f00a452584c10c2a10741d58c9914d502c603b85ed0002038442180170ac202c44f180cf01fe292c26082c503dd03fe01c826f04fa02a411a807f09aa03dc0148465036e390416a816d18460574312875b025e0ff44b740cf8bda12040708843002e29bc1de816881632a340004077908609f452f4029807208d46c44001802e038406f884304de09f413d80b1030604f453c8001147600a40aa80cf0202294432e86d311c60df42008a7313662b3453b836914f90006421827d1352005c07080df04de0a8c101825b0d361b5c6d3800114a202a412a849714ee0d8c539400181be096c34a86830d32198411584e300021c8c07f810102a201dc0ce828884070384421827d05860b1407b8a50827b09ec13e88430306038400b84810bda04cc09e4183875621c451f413d8bda120413e884304de02c407080170c2a15b4385871301b21b4c3628df7094e0b0c09e8a31146a28b456688e30116100a09ec84301ee292c5668373149903de13e80f6826700a40aa877481ef03dc05440e181c20cfc099826f16cd04ce1b7801f04de2dba070c26f01c22dac137827d16e2005c00f884301c20dcc5e38bbf14c62f1423e8025142e2f0c546836d17810386070826f159a2d9a070c26f04fa2dc400b83bf003e3064016831910860d1425386bf0d8e1b0c36986630dee03845b483eb022a16d2070c0e1169a3d3c62485e308023f3a08ac3c10746006c79440458ac21d140ce80d91bee04cc510854701be06c41df802d0612045416484e30dde011409e849b0621011602280770c8d04562c882f5022a1a9c35486a50d3e1c6c0c1861910fe389c24d84df0482147a0f7c6ab1bed070e06c8df6835f07bc13941a783de0c0a002ca6314d2293c2a387750ada1a84002415782ae05640aa8ad882af2ae40ab8bea82d313f43ba802514b105162a38c7e827b19cc3908e2681b72fb45a885b91575033e06f802902aa3314343810080e7185420e8bf2803f017400f81fb19d1007e02e827d00e622f40f780cf03c21c6400f801704de297c5248a5714a6291c52d82c5093e11f46fb8de10d2501ce13e80730c220232039c05d092239bc046405d836608ec128401f803e) (ReplayFast.packedGroup 6 0x79e000832c834300040d041e38002152a064c0010191076e000832e83af000447541c3800215d20e0c00111b506fe00089388363000449d4165800205920d7c00111f106b600087b8834f00043f3419b8002066a076c00101d9067e000842a833b00040f5419980020d3a033c00100cd0646000872e82ff00040bf418b80021eb20c1c0010e29060600084aa82d300040c0415d80021dba0adc0010ed50566000876682af00042aa4155800215320a9c0010eb905460008556828b00043ac41438002101209cc0010c6104ce0008a22814b04fc7a340998002029411a807f0132080412387b10442072c3944099814a08d403f88bf0da228a411081b7036a1d241678099040102962de8f3b0da204cc11a807f1452394465381850286152439580a48267122463a412f8a9e206208ac777022900ce0f88032822b1d8442285c2822701ac2e241118876344a083c20101ca23f439c8e7a81ef29740938afc81eb00042e040e989da0d84044851681c315dc2c3839481b7022437040b9817202da065c0010f4502e60f08012816f02e405b81e903c62cd205cca4714b6079405bc0091d6102be35986f5049102a629286b30ec9022e3208a41015e21cc334408388e612f2039c7b5102100161df80050d122e02030c22700c202a401c84690172032c05e80bb016e01cc0418b9114ae022c6eb834506ba0f3c5c440a983e62cc2045cb8f00122dcc0f4803905b2097c21f8c4b0ec6168c19983cf170e21ac5c24083844e018400480bb007211a403980b9019602f405b819505b206f40f98083039e33ec58f835306660f3c1a2408380c2089c01c80bb01720624004846900e60b640de81f30752032c0c78dd7011609fc04187d70eee352c1a24083844e02ec01c846900c201cc00480790105022e04582270072002423482810206041c743408b80c2089c01c80bb01720024234807301060b640de81f3019602dc13b80e901ea097c0458079045616ec2d48a49169e2d1c2ed8ae2811729745dc8bbd175e200c57e408381062e02039c18f0faa097c2784061844e02ec05b818f00c23eac004807310c5020e1158b3e80e7032c1138009007211a418b80bd017201cc0de811300f301ac3ca407780120a0203ac07503f221b4154887a80eb0abc44440738012118c23c8497036e122c1a2807306660fec388407394aa2dfc59582ad16e9018601c846901ea02dc05c80e9044e09dc06580bd00d601cc030833f0f16263401c822704ee02dc05c80e908d203d403980cb00c206540c4833f017a0f8c0008227161e1104638860680c301847b74073807211a407a80b7017203a41138277019602f419c8061117a31cc3c584630666002418b83f90bea3ac419983f912010186000833d0401014600086050a95011629681391109007e24b8c1c8003000400489de8003007c4f9833f0001007e00f89dd04ee007c4ee8275136e37144f681d703ca127c4fb85ab0a8a0edc2b5401f808a09fc00f404580a2075a00fc1d7050a011400f8051903627da022c9b703ae079425b82a30089007e6d2800183ae0be40c5819105f6278c00f800113be01840d689ad13ba116c1028285136e2734039805113ee2784162894d0366246461082e705d222a44a8860502e901ce0098061135a116c4db81d70002277c0d689dd050a007c0f284b7008b06fc17d82010cea267a000c00113c5007e4f989e1008a075c17c82fb00e6023c22d8205035a27344ee801f058a277c142894d03660a0447082b30b7a253a039c04513c61cb43cc8088808b27840eb81bf05f218bc022808313e601840d681d705f20bec4e689ad13ba116c16289b7003e35344ef899f050a049c433406186e2278a022c2f905fa01840478dab035a30844f981d705f20bec00f89cd13ba01144ef40618e5a278a00fc1fd003d01461df8326808b0a141628918803f0bec24c40178b5607a44d1400b81820e1a004c00b003e00040048b9c800301dc0228017000200940708049877e1214495400980ee01140708009002e038403b80450bda151c00580ff0091002e19f800a80932d0c00581db003e09bc19c862d0d6e2272005c0e100ee151c022801700020094028800b090217b402480ff001201843ba814f00522d0a004c5ed090208ac27180090e0213fa038c06b109d01860308049002e01dc0708547008a002c2f680ff1685018600b8077076e0eac024800101c2151c022800b0bda018407f89e300a209bc13e827b0052135407b8235015201ac19e81a9027e3614653819f08c637f46b980bb03ce1ee420b854116750186030804500ee002c2f680e10a8e03fc00b4061973601260228077001617b4240805101c2151c00b8001004a09bc13e849710e202a41d587750ada056438580d91bee2b34037400b80a200e403b8045002e000401280e1003e09f40058497015201841628b6108fa3b1c0248a1716b9018600588710756038403b8045002e000401280df003e37dc34c866102020564024cacd1769002e03b80e1002e002c0248df70d321b14253404981c201dc2a38045002e03fc17285608017007c13e851100a2038403b85470362005c13d8c0300ea37dc34c869700c2274424180710016020408a8db517da137424e830b08c1002e00b8001004a038406f81b1003e2fcc186800b008e012459e812f17d9)))) (q (q (ReplayFast.packedGroup 6 0x1542c480550afe020c15d807b04f239aa03dc2bb00f6353c06680548107002402a857f0196019c42a80c1010601ec03080391131033613b8be30539032e041800900aa15fc13b807b1a9e015403087910fd60a7413f8be28183020c02a85871839020e03d8fe100a901ee222807b10e2083a03dc06100aa019c2fd816d00f61804494808309aa161c2298139007215240658e13071a0fd43b189be810701542c3806100ce24a4229807b0c0217ec09c8155088631c426a8cf90ec613e40668399025e070203dc055010601ea045c9290af5020e24a8577097501ee710807b0c3e18a4221819910c901ee30f862900aa388422183dd0332181a02bc05704222ed202bc36f06e62e6202ac06700f6015c0b780c101fe0154110822c80ab015c084810300f605ac221800900aa0184083873f016a020c045815b0b32076c0db8192820f01ec30180c100ae05bc22180551a52047207fc0c100ae01ec0b784450886002402a820f0c0603fc09585070a0234a44e78aad020e215207fc0ff00f60154004805702de0304107860302d6110c39f812101163c2c0ed8b948243018403d805702de030405a820e81ff01ec030805500ae05bc060820f0bfa121c26b8e5301ea02d2060c75500af030402a81b71caa015c03d860300c211144388055036a181c709820e80af002402a80ff0af2018402a807b018203fc03b81510116111443881b51dbe015c43b40ff81fe01540db8061018201ec22280b50c12174c083c4e507fd03fe03080c1016a018403d8445001221c403b84270f1626940ac892900ea3202060c0550c8634d402a8009036e01ec222887100ee109c09585e308461e2c2a1826100ea2dd45c180ff15d901ee30780c100120154030807a8183058c02a407b81e602d426c87da80cf002409040558012048403d81091dd201ec086800900ce01543eb83ff04ea22f4051cc4b0e22320203dc00900ce01540308179008601dc45b841b088a0e7445e807b0f16028c3eb8365104d028e6a48ee90c061cfc00881c7016901ee009864318f2094c07283ff0a02141c2fe83990a3204e4293839e80cf002400980670c860cfc63d848b0b3a039400685010a6a101c099406780aa019c19f820e80cf018424381670169015601c800900a9015e1b3873f02510156030801500aa018403b88fd0c1e3b6c26a844302da21c467c8057040a11c4633860680af23f43078061032a04840f3405580c2019c0c78189032a00e402b805500ee05d412f81e7088a21c40608313014604c445184a3020d015603d816f18d203cc02a85ac80af00e4033807b0312063c030805702de040c13885b101e603040d04057857a00e4033807b0312063c03b817504be110c222802100ae1baa033c039001204840d6812300ce05bc222807707fe06f4245829702bd019e091860f1ce203cc5f1810d07fe1904439806702bd06b60d688fd0c1d02761d887051dd901860d4869d03521d7c04e80a100d601b421c80d71ac6018423481031f7e18f43028ce1131a01dc213878a806700cc67441c78b8e1eec2cd81dc838304940fc41b989d6091470941a787ae3de20abcc1517c2130c32184250a6a055a0bbc3d502ae070465c83ed081604e20b3c5b70d76394c0a14145873635a2098c16d02ce05140dc4111891216f426d40b78352078400981f702222cc463980b708c60f7a088c1e1002605da076c06b10fa01ac15882a510dd0356079815e817f11cc07a40a99daa1c5a04cca0302f1011e19c833f01520e4a002c00500d6011c48340659e32143a029c06101ad011e035894b046e221c1588047133210cc502404780d6221c158804712be014c0358c590d6a1b6c4c98d2d06461acc4c64047808e166c42f404780d6221c1588c590d6a1b6c4c6806b110e14c477c86b313260c8c19583e9132e050c2668a40800b08dc12081b3008e0012029cef91319011e004806d00a602ec0f08a5500ca092c595836110e2011c5c0820916e901960368053039638246b18b7304360922029c06500da02ec04c8de51382014c12485d71e8d0196036809900ca3b9204cc5cf054601d42b985810afe0264088409789ea05a2032c2a30352390c03a82310afe0192002c75f046e09040d9806d0009019635c8131192100160328e8701aa01940358005131a184477c8389074a36e45778b7317262e145c5870d14ad001606a861100ca025c0e38d63017e340c1c48d7106c236e40768b6317062bb452a8b7501be0012076ccab026232ba05fc06b1319025e05d80290495019605d80bf00da379433c81c9012e019205fc0bb027e069c0e480bf01d9069e7ca852b0a5e093206ac1a71f2a091c297852b00a60354126c13f0e91035602980bb0cf203520d3c0bb038e07241268065012e0352032c1a918d203b40d380650c2103b60d48c690dd201dc0768020849b014c12682e7123a216c1538fe306c23a74307424d80d6231a124c92505ce12b2123c0bb1f2a092c1b08e488263091c15384370261091e39b888a848301ac4a5423980263a8211bc06b1301033625c80cd072a10ec27c422184ae0dea106c18f081e28ac103c471105500060008298840b00041454037800200da101c001192505de000817683fb00041e441b9800206e20fcc001099d07be00084e683db00041a541eb800215c200ec0010039) (q (ReplayFast.packedGroup 6 0x4c0db803303fe09fc00e8217021202d425e81370356062c1c880c8803b004c0ff80c7006a03fc00e88d10a2a033413f8035016904261fe83db016900d600981f1002603fc26b827f036e031c1e3827508ea00540188815036600d422883071a6a0b4c32181150fd60b42063c0ff006a00c40448109018e30a47098df881ff023401ac3d90069021e04380330485021e01984ed043e021c312827505a903c61e0867c81b712344f4851703d61b42065c80900d6244a029c05301a50266194807c811f10ec530407d89763cba02cc00b10e1014602a80590a2901361b28f5b0be90126155809911d900fe2618c86807b166c2d6402f8b7a3cea013c3d300a100761ea804c803317e40654005800218140028019090e128c05a4019800a00043018605003221cc05a4019800a00041a4400580aa180c2fe86050a0e140403e82ff084613941d781b501fd00060cb80050a0a14340008593004d00060cb80050a1a141400c800107fd00662868505036100160cb806b0006180c2fe8005090e054c04580f507fe00fc3ca400580da065c03580550c06112435d80051ad2123c2f98b091382106400e81fc800b01b4069806d068a00141f8819c800b01ac02a8d110d761cfc17983328007006400185050a1a164c0028197004f06c41ff40058112000e02a80270c0a000c1fe81970169000e4388605000a00bc55b8019156611f401385e3155600f455785450766012405a85a90ad21a3c224870b000610041cb404988fa01b40a38a2e807b00bc0028aab004e00643018605009200f405a404995522adc25e8f0b02ee0e945768aa7005a012201ec005005e2aa401383610ab222ea017c0270e7e0064301860501560e6c0a2899b00da00bc6548f0b0fc100be30280ab0736009c35d8d110892124401c8f2112a9001630280270c06006406d8f0b00aa02d40cb873f01de00f411f8005005e01b404789c101e217cc584801c81e31f8452240ef80da08641948eb2807b015430280270c06006406d8f0b016a065c01783610bfa0a3c299815b07da169401e87cb0be629144c6403d830a063c0d78076805f065c2fe84490c06234474280691f1205dc4dd803d005d036e06d802709221f3428984eb1235036e0138605016a065c1ff4027959a01ac30285fd197a01540558df88033180c2fe86050bc6054c06d833f197a1404212834302ae150c52a8b7517062dec01383b30031036e30280db016a015430180db0bfa054c629833f0c0a0c040da875f1a1230a206dc5fd01ea01a4044808a819b15f406a40918122047c18b842918b902565c48b8506c62e42027c0890529002e00583d107860cd419f831f063a013c62887bd0a4a063c04a84cb0a7502564b8806b0f3a30fc0ef8ed5011227a2027c33507860f44005833f012a002c19f853b00760f5c1ec83d1001601ac04480cd009e22f2066c9cf019a05e446540cd953e0d7c5d2400b87a20f0c1eb8335013620c418f831d0d66036c066811b13660e1400580ef04d6225a06dc0f1066a026c01d883101b608f2078c335013620c406d803b015e08b440940db811217cc5848384813700ec1a080d2812b14ec1838411082a063c62887d280770d045668095067e00ec047833501e214ec18384fb091e0d9c06d80890f7a02ac02a8a15034a18343198949104a026c40740f1812a048479383350a5202043aa849710e22a343b980f10232081a090c095001200ec0d383350eaa125c14082671061025604a80090076069c19a8d630eaa21c45668a8d07fa048417b81d90fca358c09082f70c1e31c44658bd706ba2f7204ac03b034e0252090c415082618940408f2f0ee5047620f84331221026e11982e90135046e6cc8ddd075a104a084c0550429041e0358e990a29040e127821481ff03ac1d2807681e3319c220879f097604ea066c6b30449019e0338514819717fc09c40c7818e06cc02c40c19412073c01f4059808601ac06587e8808703340218b930182033402c85ab171d033602180c100b2031c06680550206173c03580f1056a041c07f822b04521efc00a807704be098408481b5036e06e403581d3104904265de85ab1771041e6a28dab0f7e303411785ab1779016608180cb00aa041c07880590f9d041e08380c70182010c066828303c22e4c5c78aef08ae1bf437f86c50ca6129c15c8b85024e0d0452b41078546032c066810d03a9040e06680c102063b5472f4103827e033406382a31cbe3dcc27481cf0e9103fe5a585ab169d033603580cb0fd5010e065806b0fd6010c08682a304f2032c7354043808603047cd405985d20b6c15a897680870a8c0638055019609dc02c81b5092a0a7414d81f517c6010c0e783cb02361d0a065c0550196033423884670a2e01ac04480ca819b0304151868c819703041518538818f0a8c2d084510183135c26985a08153045c1c74059839a0162052c3d3018d013e26b804e81470c84023404f80fa02a2026c04d009e06fa04cc847054e2382045c61f0c52057460a408383a21aba03dc07d1429019e02a80aa80c335a404c405580c2019c02a827d06b222f42bf858904ee3f841ff81ef01450186033805500c201ec30285f904fe05e401c81610afe1624052800904ee384c56880830c0a35a4345808b013a01d45be8f7716f225cc5bd40838b1215fc7c283fe80f7) (ReplayFast.packedGroup 6 0x1ebc49140378f1616cc773403380d6001400c8535068a007430f800b007e18ac2c586de8017017429a8005001601c403d84910845006602e806b0156006469a86430066002c5ca84eb0f0d00ce00c8d350c8601ac01986f91066135c02e800901b6113469e8bb28033001400c805900e1006600c803380ba001403585250f7a0e2c05780330a7e063c0c483070c86013c1a2801d05ae01dc0b881151ec5001602e8009000a27a403c833b066a039402d80870112113450a87a70b16336c1f987b300d620bc21c878b006e0a446fc4089800a28540048079010e27a419d833501ca016c3d3858b0f6601ac0a6882e810f0cec19a8e3701c901e619d800500120cd419480e500f218dc24880e880f301e430e8009066a0394195832900ba001424880e90a2e0bc40438dd7036a146a03cc33910a1001600485070c86140419a80050a4a0cec072805b191e34a40994005866a0024002833b01c9001619a850b0a02190c283806b0012016c6478cdb0f6605fc2938055073e3a44055800504d901de78c8e0080e3004c1a2404780122e02022c0e30e9d00d641a8981008a06a401a8d33131901160008887008e011406e898113ca0ac415a803d132e136452089eb1a7a3d7c5da4045808a011e023898080c3028c0694047918e10d450240459302221c15881b3007900d605b8034807f01ac4178525188a00cc29f403d900e23ec01a889b007a245417580b2807b00fc01a803d120e01140668cae808b2d042eb817b0e72033476b403f807a241c20d8ed707fa1ce201ac0cd00aa00d44738ed6806b00d44798071034624542e682df008a2454066803e808b00d4479803d120e01140d480a1020a004c4e08ea102e6042c2344045922a0b7c2e680710346106c48180bd047200fe6fe8d40806b00f448380cb006a01c415a813f007a241c0d185e3021a397c7ba858f0b92106c06e8dfd062900f6038863f007e0a8c4738045113633343c188f30dce1b8c71986db0dba00f4486404580aa24542ad814911b100fe0668a04807b01c408b863f199a02a430988f3121e052c473403580aa2452017c339067e0d0c00c802f006a181c107803d1e5e399c17b862909de10241fb803f008a0ff402384d10c2239ec1ab8078808f006419c803d008a0ff479780471d29011600c833f005e0d0c01e83391e5e18a473380350c0e083c17b840907ee00fc6b1861f04060b2a01fc3d30ea100f619f8019005e00d43038047007a00fc1078081036624a42298548807f0f4c24481ed01cd00f619f8019005e00d4107860702fa020402383390d6600fc0d9848b0072135410680770012029c73d816d033603c43c5873907fa00f42fa403f841e0a84303403580660004046402f80ae00040304019867e006435e805680330cfc1a1801900d60004069860709e63a3463580f51eba06cc00c806b0686034c19f80010c0e31ac74684f301ea3d742388339006a0f4c01780550072342201ace6701a6358c0c180010c0e184473d80450c2231c404088ad0882266c2a44019867e0d0c04584870032022401a808d098614dc07284a9027200fc2cf8bf6807f135c01f84eb11fa2e52046c089090e1aec39f8103095202fa045c831067e181c775820f1d1a03d4635847108ca31c40be84d70a7a12fc73d80a5105e3d0c3e8406180ae03e4044803318c1011e26b8009008d006604680018136000400c806d00d60d14030808b03c617fc2fc850503020382045c0610002026c00c806d068a070c0834061800201ac04d801900da0d14246819f0a2a0644729816907e216241ff400180ba000403583e70a29000600c800900d6018428a800101a9018603585150e7e0ffc00c80ef131a220c045800900020182045c97b0872230407d899080c3006403681a900c203447df808b06890066004801880d310e432288c08033142407f8069090e006426280f50c46050a00cc0ff000201b40608019094a03ac2c480550aee3c9403c80f31ad203e2079cf2513821b3433288c481d703fc00c800101e500663af810901fe01a400c80c106c20e6c036833907fe015473383f7036a1e14075807682130304035833f0e22318461440c180d622e406080ff00da042430e810f024631741cd83fe821f07cc14f41098992030407f8001090e2392060c0ff00d2121c03585ff0b1217e40eb80c107fd03fe03585090a29039e2de88bf0221037606e814f086a039a06ec9310ec201544a184330ec203fc02a894301ba2504151885d05622364153891f02123f2449341099ee6097472f81cf1846177c33340ff81ba2504502842d127903763b080ff10ba037437686b11dee24c2073c931195e039c50240ff80aa250a073c93111760c140738e2d0e39039e0c6885d056a0a9c4a0834d123d033606680550866039c40540cb87fa032a073c0cd08363ee408e8141035204340ba40cd886a226c03587f2815304d430b80a881932a1409e8aa4818f32a41d284b0814700ec1a2408b86622182043c46b0d21010e3c08ca3143500de1138042802f11f400b40358a6a022a019c4d7014500c61e28195006d007600e83fd07b600ca00ec1bb003a00c401a8055021e039c131403581fe0d0c01a803308a20852019c01d03760d0c27680b5060e00cc13a8de31a8900d600e81bb010e036a00ec1bb04ca00d406380ff0062))) (q (ReplayFast.packedGroup 6 0x4c1ff8c4b00e9000600080098012000c2d7806b10c50006001802f000a000411580170072089c01d806900d62d0c1b18b44800300040028aef170e00341a0801e801b2e3c23d8a5700ee010a000c0170676003419c80770001003600b800504560cec01c82270672000403085e08017089c1168029004a089c002822d04ee16fc2d7849504fe00bc01188bd1f0600340078011001602e401e400b8ae6160c01782271372023c005846b09661b3c1118f3f0af60fec00d8125009a08bc2b74023804a08b413f802f0b7e078410080230ac600da011c22d004a16fc2d7802f0b52001400584b3003608bc0118b8f14ae2bbc5c3847b1b7900960128059000a004c1fe804080570ff4016401b804a09dc549805904fe2a1454b84fb045a12540178aa108f62a640158379153e006c54e83b50636037c35f86c701b2198c02282e10201006e1e980310aa20d441fd820b068e012c00d83e102d1001e27d800680530cec057803e802700d427d802908fe0ecc0098006806b2a941178b92805303241178894804b000c02a822700a2005e02c820e800f01641bd4001800e005c000400780b2001400a80170092002401e8019068a016c2598047006a2dd452c8af1004a049c0148b9f0b56200c22b8b970dfa1bfc3d986610cae194c03182b9000e0a0c07e8083029e0192014ca5916ea005457881270072005c13b8b8504562d0c014807f00aa08742fb821b05c5012600482010079011e1b78b9a804f0154013401980320372020c0191ebd00fe00c806c807b006401e40378032382a019c019006d009e00c803280430064010401d8032007200bc017047600e402a80530076181a00bc1b30076005c11d8005016208ec0138019000a17b400e403586de0012013c23b000a00ec00fc36f1709005e00b827d04760f4c01d8583000a01c41664017803e009c00b803507ba010201ac017005a08ec11a801510e209dc00284950069009e00b8277005a08ec0028495046a00546808027006b027413e80310ab2371c7ad81b3025a00d4037804916f900d62f8803507762d0c5b38db116e900d65718aeb1b622bb2013c447004e10242b78035008e0b1401f4035806a2d0a01fc019007d011e5b38b69076a2baa01acb47076a2b8a00fc01f00720154029401f803e010200bc019006a005c4388055002a3b9c22387d1008308ec303402d803200d200bc0390476007c0298606802700141be862d00ce2a72002c01314ba0d040028015041d004e0028755008d0016004800514ba2e0400981e917720cfc0234013800a29745c0804700260cfc5dc401380822bf40028a5d024e009419a8ba31bd2196437f8017034e2ef2002c01306822e7457e834317722fa402e8bbd005a07ec0f88b81166e0cec5d180050cf61b1402b831a800b001413b8b6e80bb129c360864d002607ec0f88b8101862cda02bc3ab173a083c2da8057002a00e457e8053076a01545d78409088d011e02f804f041e005407b8046809f006402740538102014a025ccad018d00160f2804a800300140004031830e00c2026c2a30099009e7f380ce8017025c3944003800602142c48003000a0ff403c400380ba002c043805500ba0144001802700e610c40498a9e80e7017402880731cf9009e02a80050065000e002807b0012017439f85fd017e009c251807d0005021e02e800501b9021602e800a810714c474840678812251c1e6847107de36d4042816505810006000806680fb00042ee407b8002040a039c00100e50056000801480f3000405a40718002084a036c001106101ae00084d480d30004709406180023812029c001014d014600080aa809f00043f7403f8002208201bc001105100ce00087fc8043000441c401d90760006004804f00d600043af8039003a008401480ad01023c643128e03117600ec04a401d804201ac00e89910c76220c4bd81a303b2013c21c875f007202b44608069010200dc1ae8bca804306a40008033009e01b403580531a6624da00ec06d006600840d4875f09b2028c1fd801d0c36035a00ec03300da013c26c87cd07f61d7c01080a3000201ac04a8b0700aa00fc4bd843919b6007201fc03309b200fa010c03309b21d7c000804f00d6266c6888039004202043e6809500d200fe2b182c6806700bc03680d300da0144051800100d6240c01d80330c0e39ec02b8739007e0e04040840d144a27aa019c03300a201ac05e890280a302e4036805101760e7c030405180a200ce0d4803280a301ac02780dd00e201b40288077971e07a452b405180e2014401f806d14821ddc733834c80a30144038c0011702013c45e8e62809f01b4069803b009e000473d404f80da013c0d9807700f201f4038809100f603141c0839f18be356c04f808280fb06cc01f407b80fa3cbc2c084bc80f306cc08940778366044c01f81b300e21334262806d012203144ac80990c6e01f2038c4b519f6061c2b3405180d61ce2027c06b03661ce2025c2850096071201fc06b01da239a01bc2e7012608ca019c06d01ad007603582e905b600747b98974803b01ac1748708803300bc002853a80171454002c49100b20174004800500a22dd402a851709d630aa002c019001621c400c8535000a0174004859711a900160358005003214d41a2801d0c3e002c01f805d0a4202ac1ff8033006e) (q (ReplayFast.packedGroup 1 0xe027803d056e000c0198a0506e60012003c431085e009c00e4001803200240008003000a005400383d5000209d4151827f00b20054001800b000a) (ReplayFast.packedGroup 0 0x81b3000600cc010804f007a0ac450280070055))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22797 : (runProg 6 (evenMask 217) (s22797,get4 s22797 0) p22797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h40 h48 h76 h82 h88 h90 h94 h96 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u104 := (R u40 Z2030 40)
  have u39 := (R u48 (R u40 (R u38 Z2032 38) 40) 48)
  have u56 := (R u48 (R u40 (R u38 Z2044 38) 40) 48)
  have u8 := (R u48 (R u40 (R u38 Z2045 38) 40) 48)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s22797 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4772 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1021 u88 88),Z6446,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2295,Z7765,Z2295,Z2295⟩,Z3215⟩,⟨⟨(R u65 Z227 65),(R (R Z5011 u76 76) u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u90 Z1337 90) u94 94),Z6883,(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,(R u49 Z2546 49),Z3517⟩,⟨⟨(R Z484 u26 26),(R Z5285 u39 39),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1629,Z7097,Z1629,Z1629⟩,Z2781,Z3810⟩,⟨⟨(R u15 Z736 15),(R (R Z5735 u56 56) u96 96),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z2015,(R (R Z7510 u24 24) u88 88),Z2015,Z2015⟩,(R u90 Z3006 90),Z4208⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4846 u8 8) u56 56),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1072 u81 81),Z6598,(R Z1072 u81 81),(R Z1072 u81 81)⟩,(R u48 Z2351 48),(R u127 Z3252 127)⟩,⟨⟨Z287,(R Z5080 u39 39),Z287,Z287⟩,⟨Z1393,(R (R Z6956 u24 24) u88 88),Z1393,Z1393⟩,(R u49 Z2610 49),Z3587⟩,⟨⟨(R u79 Z556 79),Z5350,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1763 u102 102),Z7167,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u127 Z2834 127),Z3864⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5978,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2130,(R (R Z7533 u24 24) u88 88),Z2130,Z2130⟩,(R u127 Z3061 127),(R Z4440 u39 39)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4914 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1148,Z6742,Z1148,Z1148⟩,Z2381,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z5169 u39 39) u56 56),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6997,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,Z2678,Z3633⟩,⟨⟨(R u79 Z648 79),(R Z5415 u56 56),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R (R Z2911 u88 88) u104 104),(R Z4000 u8 8)⟩,⟨⟨Z922,Z6138,Z922,Z922⟩,⟨(R u108 Z2163 108),Z7595,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u108 Z3114 108),(R Z4624 u39 39)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4951 u76 76),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u90 Z1265 90),Z6812,(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u49 Z2524 49),Z3418⟩,⟨⟨(R u1 Z415 1),Z5235,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1508,(R (R Z7054 u24 24) u88 88),Z1508,Z1508⟩,(R u49 Z2706 49),Z3756⟩,⟨⟨Z695,Z5636,Z695,Z695⟩,⟨(R u38 Z1929 38),Z7486,(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z2965,(R Z4096 u76 76)⟩,⟨⟨Z970,(R (R (R Z6358 u24 24) u88 88) u94 94),Z970,Z970⟩,⟨Z2182,(R Z7689 u94 94),Z2182,Z2182⟩,(R u127 Z3166 127),Z4708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4782 u8 8),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1027,Z6462,Z1027,Z1027⟩,⟨Z2326,Z7804,Z2326,Z2326⟩,(R Z3225 u94 94)⟩,⟨⟨(R u65 Z238 65),(R Z5040 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1366,Z6891,Z1366,Z1366⟩,(R u113 Z2569 113),Z3525⟩,⟨⟨(R u90 Z502 90),Z5296,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7112,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2792,Z3830⟩,⟨⟨(R u79 Z744 79),(R (R Z5751 u56 56) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2027 u104 104),(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u90 Z3010 90),(R Z4244 u56 56)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4856 u8 8) u56 56) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1084,Z6702,Z1084,Z1084⟩,(R u38 Z2356 38),(R u127 Z3257 127)⟩,⟨⟨(R Z296 u102 102),Z5115,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1401,(R Z6971 u94 94),Z1401,Z1401⟩,(R u113 Z2624 113),Z3595⟩,⟨⟨(R Z587 u44 44),Z5361,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u100 Z1796 100),(R (R Z7307 u24 24) u88 88),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 Z2846 127),Z3875⟩,⟨⟨(R u79 Z786 79),Z6025,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2135,(R (R Z7545 u24 24) u88 88),Z2135,Z2135⟩,Z3071,(R Z4460 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4926 u76 76) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1171,(R (R Z6779 u24 24) u88 88),Z1171,Z1171⟩,(R (R Z2396 u102 102) u112 112),Z3318⟩,⟨⟨Z349,Z5177,Z349,Z349⟩,⟨Z1471,Z7001,Z1471,Z1471⟩,(R u100 Z2683 100),Z3642⟩,⟨⟨(R u79 Z659 79),(R Z5486 u39 39),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1911,(R (R Z7407 u24 24) u88 88),Z1911,Z1911⟩,(R u49 Z2926 49),(R Z4028 u8 8)⟩,⟨⟨Z949,Z6166,Z949,Z949⟩,⟨Z2167,(R Z7633 u94 94),Z2167,Z2167⟩,Z3124,(R Z4644 u39 39)⟩⟩,⟨⟨⟨Z179,(R (R Z4980 u76 76) u96 96),Z179,Z179⟩,⟨Z1277,(R Z6837 u94 94),Z1277,Z1277⟩,(R u113 Z2528 113),Z3437⟩,⟨⟨(R u65 Z440 65),Z5245,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1515,Z7078,Z1515,Z1515⟩,(R u113 Z2731 113),Z3762⟩,⟨⟨Z708,(R (R Z5655 u39 39) u96 96),Z708,Z708⟩,⟨(R u38 Z1933 38),(R (R Z7495 u24 24) u88 88),(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z2986,(R Z4116 u76 76)⟩,⟨⟨Z990,(R (R Z6370 u24 24) u88 88),Z990,Z990⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z7711 u94 94),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,Z3190,(R (R Z4735 u8 8) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4792 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1052,Z6490,Z1052,Z1052⟩,⟨Z2342,Z7839,Z2342,Z2342⟩,(R Z3229 u94 94)⟩,⟨⟨(R u38 Z265 38),Z5057,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1376,Z6936,Z1376,Z1376⟩,(R u113 (R u82 Z2574 82) 113),Z3553⟩,⟨⟨Z512,Z5306,Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7133,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2801,Z3847⟩,⟨⟨(R u79 Z749 79),(R (R Z5835 u39 39) u56 56),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2095,(R (R (R Z7520 u24 24) u88 88) u94 94),Z2095,Z2095⟩,(R u63 Z3025 63),Z4288⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4880 u8 8) u39 39) u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1100 u24 24),Z6721,(R Z1100 u24 24),(R Z1100 u24 24)⟩,(R u48 Z2361 48),(R u127 Z3263 127)⟩,⟨⟨Z300,(R Z5135 u56 56),Z300,Z300⟩,⟨Z1411,Z6978,Z1411,Z1411⟩,(R u113 Z2635 113),Z3613⟩,⟨⟨Z618,(R (R Z5370 u56 56) u96 96),Z618,Z618⟩,⟨(R u100 Z1800 100),(R (R Z7311 u24 24) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z2852 127),Z3882⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6096,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2143,(R (R Z7556 u24 24) u88 88),Z2143,Z2143⟩,(R Z3096 u44 44),Z4488⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4935 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1180 u88 88),Z6792,(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u127 (R u79 Z2446 79) 127),Z3325⟩,⟨⟨(R Z401 u104 104),Z5196,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1494 u94 94),Z7014,(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u100 Z2689 100),Z3651⟩,⟨⟨Z677,Z5597,Z677,Z677⟩,⟨(R Z1919 u102 102),Z7444,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u113 Z2946 113),(R Z4048 u8 8)⟩,⟨⟨Z960,(R Z6306 u94 94),Z960,Z960⟩,⟨(R u108 Z2173 108),Z7648,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u127 Z3151 127),(R Z4664 u56 56)⟩⟩,⟨⟨⟨Z194,(R Z4989 u76 76),Z194,Z194⟩,⟨(R u90 Z1317 90),Z6846,(R u90 Z1317 90),(R u90 Z1317 90)⟩,(R u113 Z2534 113),Z3460⟩,⟨⟨(R u65 Z449 65),Z5251,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7085 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2739 113),Z3767⟩,⟨⟨(R Z718 u94 94),(R Z5685 u39 39),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R (R Z7500 u24 24) u88 88),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,Z2992,(R Z4160 u39 39)⟩,⟨⟨(R u82 Z999 82),(R (R Z6388 u24 24) u88 88),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u108 Z2223 108),Z7745,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3197,(R (R Z4749 u8 8) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4827 u8 8) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1063,Z6534,Z1063,Z1063⟩,⟨Z2347,Z7852,Z2347,Z2347⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨Z276,Z5066,Z276,Z276⟩,⟨Z1388,(R (R Z6949 u24 24) u88 88),Z1388,Z1388⟩,Z2594,Z3560⟩,⟨⟨(R u15 Z531 15),Z5340,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1712,Z7148,Z1712,Z1712⟩,(R Z2805 u102 102),Z3858⟩,⟨⟨(R u79 Z757 79),(R Z5851 u56 56),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2115,(R (R Z7527 u24 24) u88 88),Z2115,Z2115⟩,(R u127 Z3050 127),Z4352⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4901 u8 8) u56 56),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1112,Z6729,Z1112,Z1112⟩,(R u38 Z2365 38),(R u63 Z3268 63)⟩,⟨⟨(R u79 Z331 79),(R Z5141 u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1418 u26 26),(R Z6990 u94 94),(R Z1418 u26 26),(R Z1418 u26 26)⟩,(R (R Z2670 u36 36) u56 56),Z3618⟩,⟨⟨(R u15 Z634 15),(R Z5395 u39 39),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z7319 u24 24) u88 88),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R Z2907 u88 88),Z3970⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z6118,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2153,(R (R Z7564 u24 24) u88 88),Z2153,Z2153⟩,(R u108 Z3107 108),Z4512⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4941 u76 76) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1259 u26 26),(R (R Z6796 u24 24) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2510 49),Z3359⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5205 u56 56),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1499,Z7032,Z1499,Z1499⟩,(R u100 Z2693 100),Z3718⟩,⟨⟨Z690,(R Z5606 u96 96),Z690,Z690⟩,⟨(R u40 (R u38 Z1925 38) 40),Z7450,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,(R u113 Z2955 113),(R Z4064 u76 76)⟩,⟨⟨(R Z965 u81 81),Z6338,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u108 Z2177 108),Z7665,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u127 Z3162 127),(R Z4684 u56 56)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5004 u39 39) u76 76) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1324 90),Z6873,(R u90 Z1324 90),(R u90 Z1324 90)⟩,Z2541,Z3498⟩,⟨⟨Z459,(R Z5261 u96 96),Z459,Z459⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7091 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2750,Z3793⟩,⟨⟨(R Z722 u94 94),(R (R Z5725 u39 39) u96 96),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u38 Z1941 38),(R (R Z7504 u24 24) u88 88),(R u38 Z1941 38),(R u38 Z1941 38)⟩,(R u90 Z3001 90),(R Z4180 u56 56)⟩,⟨⟨Z1006,Z6402,Z1006,Z1006⟩,⟨(R u108 (R u100 Z2270 100) 108),Z7757,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3208,(R (R Z4757 u8 8) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4773 u8 8) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,(R Z6450 u94 94),Z1023,Z1023⟩,⟨Z2300,Z7766,Z2300,Z2300⟩,Z3217⟩,⟨⟨(R u65 Z232 65),(R (R (R Z5033 u39 39) u56 56) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,Z6886,Z1341,Z1341⟩,(R u49 Z2547 49),Z3521⟩,⟨⟨(R u90 Z491 90),(R (R Z5289 u39 39) u56 56),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1630 u24 24),Z7099,(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2783,Z3813⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5736 u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z2016,(R (R Z7511 u24 24) u88 88),Z2016,Z2016⟩,(R u90 Z3007 90),(R Z4212 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4848 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1074 u81 81),Z6626,(R Z1074 u81 81),(R Z1074 u81 81)⟩,(R u48 Z2352 48),(R u127 Z3253 127)⟩,⟨⟨Z290,Z5081,Z290,Z290⟩,⟨Z1394,(R (R Z6957 u24 24) u88 88),Z1394,Z1394⟩,(R u113 Z2621 113),Z3589⟩,⟨⟨(R u79 Z557 79),(R Z5352 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1765,Z7169,Z1765,Z1765⟩,(R u127 Z2837 127),Z3866⟩,⟨⟨(R u15 Z764 15),Z5982,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2131,(R (R Z7537 u24 24) u88 88),Z2131,Z2131⟩,(R u127 Z3062 127),Z4444⟩⟩,⟨⟨⟨Z88,(R Z4921 u76 76),Z88,Z88⟩,⟨(R Z1153 u24 24),Z6746,(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2384,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z343 79),(R Z5171 u39 39),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1447,Z6998,Z1447,Z1447⟩,(R u100 Z2679 100),Z3637⟩,⟨⟨(R u79 Z656 79),(R Z5416 u56 56),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R Z7401 u24 24) u88 88),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z2912,(R (R Z4008 u8 8) u96 96)⟩,⟨⟨Z940,Z6146,Z940,Z940⟩,⟨(R u108 Z2164 108),Z7621,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u108 Z3116 108),(R Z4628 u39 39)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4953 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u90 Z1267 90),Z6816,(R u90 Z1267 90),(R u90 Z1267 90)⟩,(R u113 Z2525 113),Z3420⟩,⟨⟨(R u1 Z426 1),(R Z5236 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1509,(R (R Z7068 u24 24) u88 88),Z1509,Z1509⟩,(R u49 Z2707 49),Z3758⟩,⟨⟨Z702,Z5637,Z702,Z702⟩,⟨(R u38 Z1930 38),(R (R Z7489 u24 24) u88 88),(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z2966,(R Z4100 u76 76)⟩,⟨⟨Z978,(R (R Z6362 u24 24) u88 88),Z978,Z978⟩,⟨Z2187,(R Z7693 u94 94),Z2187,Z2187⟩,Z3177,(R Z4728 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4783 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1037,Z6470,Z1037,Z1037⟩,⟨Z2327,Z7813,Z2327,Z2327⟩,(R Z3226 u94 94)⟩,⟨⟨(R u65 Z239 65),(R Z5041 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1369,Z6895,Z1369,Z1369⟩,(R u113 (R u82 Z2571 82) 113),Z3527⟩,⟨⟨Z503,Z5297,Z503,Z503⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7117,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2794,Z3842⟩,⟨⟨(R u79 Z745 79),(R Z5752 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2028 u104 104),(R (R (R Z7516 u24 24) u88 88) u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3012,Z4248⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4857 u8 8) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1085,Z6706,Z1085,Z1085⟩,(R u38 Z2357 38),(R u127 Z3259 127)⟩,⟨⟨(R Z297 u102 102),Z5120,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1402,Z6972,Z1402,Z1402⟩,(R u113 Z2632 113),Z3598⟩,⟨⟨(R Z588 u44 44),Z5362,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u100 Z1797 100),(R (R Z7308 u24 24) u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u127 Z2847 127),Z3879⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z6026,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z2136,(R (R Z7553 u24 24) u88 88),Z2136,Z2136⟩,Z3086,Z4464⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4929 u39 39) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1176 u88 88),Z6783,(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R (R Z2398 u102 102) u112 112),Z3319⟩,⟨⟨Z380,Z5186,Z380,Z380⟩,⟨Z1490,Z7008,Z1490,Z1490⟩,(R u100 Z2685 100),Z3644⟩,⟨⟨(R u79 Z660 79),(R Z5491 u56 56),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1912,(R (R Z7408 u24 24) u88 88),Z1912,Z1912⟩,(R u49 Z2932 49),(R Z4032 u8 8)⟩,⟨⟨Z950,(R (R Z6238 u24 24) u88 88),Z950,Z950⟩,⟨Z2168,(R Z7635 u94 94),Z2168,Z2168⟩,(R u63 Z3127 63),(R Z4648 u39 39)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4983 u39 39) u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1280,Z6840,Z1280,Z1280⟩,(R u113 Z2530 113),Z3452⟩,⟨⟨(R u65 Z441 65),Z5246,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1516,(R (R Z7082 u24 24) u88 88),Z1516,Z1516⟩,(R u113 Z2732 113),Z3763⟩,⟨⟨Z710,(R (R Z5660 u56 56) u96 96),Z710,Z710⟩,⟨(R u38 Z1934 38),(R (R Z7497 u24 24) u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,(R Z2989 u26 26),(R Z4120 u76 76)⟩,⟨⟨(R (R Z991 u18 18) u24 24),(R (R Z6372 u24 24) u88 88),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u108 Z2217 108),(R Z7728 u94 94),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3194,(R (R Z4738 u8 8) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4796 u8 8) u56 56),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1053,(R Z6494 u94 94),Z1053,Z1053⟩,⟨Z2343,Z7840,Z2343,Z2343⟩,(R u63 Z3233 63)⟩,⟨⟨(R u38 Z267 38),Z5061,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1377,(R (R Z6946 u24 24) u88 88),Z1377,Z1377⟩,(R u113 Z2575 113),Z3555⟩,⟨⟨(R u15 Z513 15),(R Z5310 u56 56),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7134,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2802 u102 102),Z3848⟩,⟨⟨(R u79 Z750 79),(R Z5840 u56 56),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2096,(R (R (R Z7521 u24 24) u88 88) u94 94),Z2096,Z2096⟩,(R u63 Z3037 63),Z4296⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4881 u8 8) u39 39),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R Z1102 u18 18) u24 24),Z6723,(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,(R u48 (R u38 Z2362 38) 48),Z3264⟩,⟨⟨(R u15 Z314 15),Z5136,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1412,Z6979,Z1412,Z1412⟩,(R u113 Z2636 113),Z3615⟩,⟨⟨(R u15 Z621 15),(R Z5371 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,(R (R Z7314 u24 24) u88 88),Z1817,Z1817⟩,Z2855,Z3885⟩,⟨⟨(R u90 (R u82 Z901 82) 90),Z6098,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,⟨Z2144,(R (R Z7561 u24 24) u88 88),Z2144,Z2144⟩,(R Z3097 u44 44),Z4492⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4936 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,(R (R Z6793 u24 24) u88 88),Z1181,Z1181⟩,(R u127 (R u79 Z2447 79) 127),Z3328⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5197 u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R Z1495 u94 94),Z7024,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R u100 Z2690 100),Z3697⟩,⟨⟨Z683,(R (R Z5600 u39 39) u96 96),Z683,Z683⟩,⟨(R Z1920 u102 102),Z7445,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u113 Z2947 113),(R Z4052 u76 76)⟩,⟨⟨Z961,Z6310,Z961,Z961⟩,⟨(R u108 Z2174 108),Z7650,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3152 127),Z4668⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4990 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1318 90),Z6847,(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u113 Z2535 113),Z3463⟩,⟨⟨(R u65 Z450 65),(R Z5255 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7086 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2743 113),Z3771⟩,⟨⟨Z719,Z5688,Z719,Z719⟩,⟨(R u40 (R u38 Z1938 38) 40),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,(R u90 Z2995 90),Z4164⟩,⟨⟨(R u82 Z1000 82),(R (R Z6390 u24 24) u88 88),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u108 Z2224 108),Z7746,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3198,(R Z4751 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4835 u8 8) u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,Z6558,Z1064,Z1064⟩,Z2348,(R u127 Z3248 127)⟩,⟨⟨Z281,(R Z5070 u56 56),Z281,Z281⟩,⟨Z1389,(R (R Z6951 u24 24) u88 88),Z1389,Z1389⟩,(R u49 Z2595 49),Z3561⟩,⟨⟨(R u79 Z550 79),(R Z5341 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1736 u36 36),Z7159,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2806,Z3860⟩,⟨⟨Z758,Z5958,Z758,Z758⟩,⟨Z2116,(R (R Z7528 u24 24) u88 88),Z2116,Z2116⟩,(R u127 Z3051 127),(R Z4360 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4902 u8 8) u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z1121 82),Z6730,(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R u38 Z2366 38),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u79 Z334 79),(R (R Z5145 u56 56) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1422 90),Z6992,(R u90 Z1422 90),(R u90 Z1422 90)⟩,(R Z2671 u36 36),Z3619⟩,⟨⟨(R u79 Z645 79),(R Z5396 u39 39),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z7356,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R (R Z2908 u88 88) u104 104),(R (R Z3976 u8 8) u76 76)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z6122,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z2154,(R (R Z7565 u24 24) u88 88),Z2154,Z2154⟩,(R u108 Z3109 108),(R (R Z4524 u39 39) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4945 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1260 u26 26),(R (R Z6803 u24 24) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2511 49),Z3378⟩,⟨⟨Z406,Z5206,Z406,Z406⟩,⟨Z1502,Z7034,Z1502,Z1502⟩,Z2695,Z3719⟩,⟨⟨Z691,(R Z5607 u96 96),Z691,Z691⟩,⟨(R u40 (R u38 Z1926 38) 40),Z7451,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,(R u113 Z2956 113),(R Z4072 u76 76)⟩,⟨⟨(R Z966 u81 81),Z6346,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u108 Z2178 108),Z7677,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3163 127),Z4692⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5005 u76 76) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z6879,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R u49 Z2542 49),Z3505⟩,⟨⟨Z472,(R (R Z5265 u56 56) u96 96),Z472,Z472⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7092 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2753,Z3794⟩,⟨⟨(R Z723 u94 94),(R (R (R Z5729 u39 39) u56 56) u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u38 Z1942 38),(R (R Z7506 u24 24) u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,Z3002,Z4184⟩,⟨⟨(R u82 Z1010 82),Z6410,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z7758,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3209,(R Z4761 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4776 u8 8) u39 39),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1025,Z6454,Z1025,Z1025⟩,⟨(R Z2318 u47 47),Z7767,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3220⟩,⟨⟨(R u65 Z233 65),(R (R Z5034 u39 39) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1343,(R (R Z6887 u24 24) u88 88),Z1343,Z1343⟩,(R u49 Z2549 49),Z3522⟩,⟨⟨Z492,(R Z5290 u39 39),Z492,Z492⟩,⟨(R Z1631 u24 24),Z7103,(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2788,Z3820⟩,⟨⟨(R u79 Z742 79),(R Z5737 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2024 u104 104),(R (R (R Z7512 u24 24) u88 88) u94 94),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3008,(R Z4224 u39 39)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4851 u8 8) u39 39) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1075 u81 81),Z6670,(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u38 Z2353 38),(R u127 Z3254 127)⟩,⟨⟨Z294,(R Z5085 u56 56),Z294,Z294⟩,⟨Z1399,(R (R Z6958 u24 24) u88 88),Z1399,Z1399⟩,(R u113 Z2622 113),Z3591⟩,⟨⟨(R Z562 u76 76),Z5356,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1788 u36 36) u39 39),Z7171,(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,(R u127 Z2840 127),Z3868⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5990,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2133,(R (R Z7542 u24 24) u88 88),Z2133,Z2133⟩,(R u127 Z3063 127),Z4448⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4924 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1167,Z6747,Z1167,Z1167⟩,Z2393,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z344 79),Z5173,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1452,Z6999,Z1452,Z1452⟩,(R u100 Z2681 100),Z3639⟩,⟨⟨(R u79 Z657 79),Z5417,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z7403 u24 24) u88 88),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R u49 Z2920 49),(R (R Z4020 u8 8) u39 39)⟩,⟨⟨Z941,Z6154,Z941,Z941⟩,⟨(R u108 Z2165 108),Z7628,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u108 Z3117 108),(R Z4632 u39 39)⟩⟩,⟨⟨⟨Z173,(R (R Z4955 u76 76) u96 96),Z173,Z173⟩,⟨(R u90 Z1268 90),Z6817,(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2526 113),Z3432⟩,⟨⟨(R u65 Z434 65),Z5240,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1510,Z7072,Z1510,Z1510⟩,(R u49 Z2719 49),Z3759⟩,⟨⟨Z704,(R Z5650 u56 56),Z704,Z704⟩,⟨(R u38 Z1931 38),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z2976,(R Z4104 u76 76)⟩,⟨⟨Z979,(R (R Z6364 u24 24) u88 88),Z979,Z979⟩,⟨Z2189,(R Z7696 u94 94),Z2189,Z2189⟩,Z3182,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4788 u8 8) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1048,Z6478,Z1048,Z1048⟩,⟨Z2329,Z7814,Z2329,Z2329⟩,(R Z3227 u94 94)⟩,⟨⟨Z244,(R (R Z5054 u56 56) u76 76),Z244,Z244⟩,⟨Z1370,Z6900,Z1370,Z1370⟩,(R u113 Z2572 113),Z3531⟩,⟨⟨(R u90 Z504 90),(R Z5300 u56 56),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7124 u94 94),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2797,Z3843⟩,⟨⟨(R u79 Z747 79),(R (R Z5820 u39 39) u56 56),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2029,(R (R (R Z7518 u24 24) u88 88) u94 94),Z2029,Z2029⟩,Z3018,Z4252⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4858 u8 8) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1086,Z6716,Z1086,Z1086⟩,(R u48 (R u38 Z2359 38) 48),(R u127 Z3260 127)⟩,⟨⟨(R Z298 u102 102),(R Z5127 u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1403,Z6974,Z1403,Z1403⟩,(R u113 Z2633 113),Z3602⟩,⟨⟨(R Z590 u44 44),(R (R Z5365 u39 39) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u100 Z1798 100),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u127 Z2849 127),Z3880⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6046 u24 24) u88 88),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2141,(R (R Z7554 u24 24) u88 88),Z2141,Z2141⟩,(R Z3094 u44 44),Z4468⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4930 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1177 u88 88),Z6789,(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R (R Z2400 u102 102) u112 112),Z3320⟩,⟨⟨Z390,(R Z5191 u56 56),Z390,Z390⟩,⟨Z1491,Z7012,Z1491,Z1491⟩,(R u100 Z2687 100),Z3647⟩,⟨⟨Z669,(R Z5587 u96 96),Z669,Z669⟩,⟨Z1913,(R (R Z7409 u24 24) u88 88),Z1913,Z1913⟩,(R u113 Z2940 113),(R (R Z4040 u8 8) u56 56)⟩,⟨⟨Z951,(R (R Z6294 u24 24) u88 88),Z951,Z951⟩,⟨Z2169,Z7644,Z2169,Z2169⟩,(R u63 Z3128 63),Z4652⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4984 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1287 u81 81),Z6842,(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u113 Z2531 113),Z3456⟩,⟨⟨(R u65 Z446 65),(R Z5247 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1520,(R (R Z7083 u24 24) u88 88),Z1520,Z1520⟩,(R u113 Z2733 113),Z3764⟩,⟨⟨Z712,(R Z5661 u96 96),Z712,Z712⟩,⟨(R u40 (R u38 Z1935 38) 40),(R (R Z7498 u24 24) u88 88),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,(R Z2990 u26 26),Z4140⟩,⟨⟨(R (R Z992 u18 18) u24 24),(R (R Z6378 u24 24) u88 88),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u108 Z2218 108),Z7739,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3195,(R (R (R Z4740 u8 8) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4797 u8 8),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1057,(R Z6522 u94 94),Z1057,Z1057⟩,⟨Z2344,Z7841,Z2344,Z2344⟩,(R u63 Z3234 63)⟩,⟨⟨(R Z268 u8 8),(R Z5062 u96 96),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1382,(R (R Z6947 u24 24) u88 88),Z1382,Z1382⟩,(R u113 (R u82 Z2576 82) 113),Z3557⟩,⟨⟨(R u15 Z518 15),(R Z5311 u56 56),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7135,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2803 u102 102),Z3849⟩,⟨⟨(R u79 Z751 79),Z5846,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2107,(R (R Z7523 u24 24) u88 88),Z2107,Z2107⟩,(R u127 Z3045 127),(R Z4304 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4886 u8 8) u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z1108 82),Z6725,(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u48 (R u38 Z2363 38) 48),(R u63 Z3265 63)⟩,⟨⟨(R u15 Z317 15),Z5137,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1413,Z6980,Z1413,Z1413⟩,Z2645,Z3616⟩,⟨⟨(R u15 Z622 15),(R Z5372 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R (R Z7317 u24 24) u88 88),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,Z2886,Z3902⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z6110,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨Z2145,(R (R Z7562 u24 24) u88 88),Z2145,Z2145⟩,(R u108 Z3100 108),Z4496⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4939 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1235,(R (R Z6794 u24 24) u88 88),Z1235,Z1235⟩,(R u48 (R (R Z2477 u44 44) u47 47) 48),Z3352⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5200 u39 39),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1496 u94 94),Z7026,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2691,Z3703⟩,⟨⟨Z688,(R Z5601 u96 96),Z688,Z688⟩,⟨(R Z1922 u102 102),Z7447,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u113 Z2952 113),(R Z4056 u76 76)⟩,⟨⟨Z963,Z6318,Z963,Z963⟩,⟨(R u108 Z2175 108),Z7651,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u127 Z3153 127),Z4672⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4991 u76 76) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z6861,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,(R u113 Z2537 113),Z3465⟩,⟨⟨(R u65 Z452 65),Z5257,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7087 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2744 113),Z3773⟩,⟨⟨(R Z720 u94 94),(R Z5706 u56 56),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R (R Z7502 u24 24) u88 88),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,Z2997,Z4168⟩,⟨⟨Z1004,(R (R Z6394 u24 24) u88 88),Z1004,Z1004⟩,⟨Z2235,Z7755,Z2235,Z2235⟩,Z3200,(R Z4752 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4836 u8 8),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1070 u81 81),Z6566,(R Z1070 u81 81),(R Z1070 u81 81)⟩,(R u48 Z2349 48),(R u127 Z3249 127)⟩,⟨⟨Z284,Z5072,Z284,Z284⟩,⟨Z1390,(R (R Z6953 u24 24) u88 88),Z1390,Z1390⟩,(R u49 Z2597 49),Z3572⟩,⟨⟨(R u79 Z551 79),Z5345,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1752 100),Z7160,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u63 Z2821 63),Z3861⟩,⟨⟨(R u15 Z759 15),Z5970,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2121,(R (R Z7529 u24 24) u88 88),Z2121,Z2121⟩,(R u127 Z3056 127),Z4368⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4905 u76 76),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z6734 u24 24) u88 88),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u38 Z2368 38),(R u63 Z3271 63)⟩,⟨⟨(R u79 Z335 79),(R Z5146 u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1424 90),Z6993,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R (R Z2672 u36 36) u56 56),Z3620⟩,⟨⟨(R u79 Z646 79),(R Z5400 u56 56),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1854 100),Z7360,(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R (R Z2909 u88 88) u104 104),(R Z3980 u8 8)⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R Z6126 u94 94),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨Z2155,(R (R Z7566 u24 24) u88 88),Z2155,Z2155⟩,(R u108 Z3111 108),(R Z4528 u96 96)⟩⟩,⟨⟨⟨Z139,(R (R Z4949 u56 56) u76 76),Z139,Z139⟩,⟨(R u90 Z1262 90),(R (R Z6804 u24 24) u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u49 Z2518 49),Z3412⟩,⟨⟨(R u1 Z411 1),Z5207,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1503,Z7035,Z1503,Z1503⟩,Z2700,Z3733⟩,⟨⟨Z693,(R Z5630 u39 39),Z693,Z693⟩,⟨(R u40 (R u38 Z1927 38) 40),Z7477,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,(R u113 Z2958 113),(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R Z967 u81 81),(R (R Z6350 u24 24) u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2179,Z7683,Z2179,Z2179⟩,(R u127 Z3164 127),(R Z4700 u56 56)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R Z5009 u56 56) u76 76) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),Z6880,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,(R u49 Z2543 49),Z3510⟩,⟨⟨(R Z480 u26 26),(R Z5266 u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7093 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u38 Z2773 38),Z3799⟩,⟨⟨(R u15 Z727 15),(R (R Z5730 u39 39) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1943 38),(R (R Z7508 u24 24) u88 88),(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z3003,Z4188⟩,⟨⟨(R u82 Z1011 82),Z6414,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z7763,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3211,(R (R Z4765 u8 8) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4781 u8 8) u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1026,Z6458,Z1026,Z1026⟩,⟨(R Z2319 u47 47),Z7768,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3224⟩,⟨⟨(R u65 Z237 65),(R (R Z5039 u56 56) u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1364,Z6888,Z1364,Z1364⟩,(R u113 Z2568 113),Z3524⟩,⟨⟨(R u90 Z495 90),(R Z5295 u56 56),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1659,Z7108,Z1659,Z1659⟩,Z2790,Z3823⟩,⟨⟨(R u79 Z743 79),(R (R Z5750 u56 56) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2025 u104 104),(R (R (R Z7513 u24 24) u88 88) u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u90 Z3009 90),Z4228⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4852 u8 8) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z6698,Z1076,Z1076⟩,Z2355,(R u127 Z3256 127)⟩,⟨⟨(R Z295 u102 102),Z5086,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1400,Z6959,Z1400,Z1400⟩,(R u113 Z2623 113),Z3593⟩,⟨⟨Z579,(R Z5360 u56 56),Z579,Z579⟩,⟨(R Z1789 u36 36),(R (R Z7293 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z2841 127),Z3874⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z6018,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2134,(R (R Z7544 u24 24) u88 88),Z2134,Z2134⟩,Z3068,Z4452⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4925 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1168,(R (R Z6765 u24 24) u88 88),Z1168,Z1168⟩,(R (R Z2395 u102 102) u112 112),Z3317⟩,⟨⟨(R u79 Z346 79),(R Z5175 u56 56),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1470,Z7000,Z1470,Z1470⟩,Z2682,Z3641⟩,⟨⟨(R u79 Z658 79),Z5452,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u38 Z1879 38),(R (R Z7405 u24 24) u88 88),(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R u49 Z2921 49),(R Z4024 u8 8)⟩,⟨⟨Z948,Z6158,Z948,Z948⟩,⟨(R u108 Z2166 108),Z7630,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3119,(R (R Z4640 u39 39) u56 56)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4979 u76 76),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u90 Z1271 90),(R Z6829 u94 94),(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u113 Z2527 113),Z3434⟩,⟨⟨(R u65 Z437 65),(R Z5244 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1514,Z7076,Z1514,Z1514⟩,(R u113 Z2727 113),Z3760⟩,⟨⟨Z706,(R Z5651 u56 56),Z706,Z706⟩,⟨(R u38 Z1932 38),(R (R Z7491 u24 24) u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,Z2977,(R (R Z4112 u56 56) u76 76)⟩,⟨⟨Z980,(R (R Z6366 u24 24) u88 88),Z980,Z980⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z7708 u94 94),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,Z3188,(R (R Z4734 u8 8) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4791 u8 8) u39 39),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1051,Z6482,Z1051,Z1051⟩,⟨Z2330,Z7837,Z2330,Z2330⟩,(R Z3228 u94 94)⟩,⟨⟨Z247,(R (R Z5055 u56 56) u76 76),Z247,Z247⟩,⟨Z1375,(R (R Z6932 u24 24) u88 88),Z1375,Z1375⟩,(R u113 Z2573 113),Z3536⟩,⟨⟨(R Z507 u76 76),(R Z5304 u56 56),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7131,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2800 u102 102),Z3845⟩,⟨⟨(R u79 Z748 79),(R Z5822 u39 39),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2084,(R (R (R Z7519 u24 24) u88 88) u94 94),Z2084,Z2084⟩,(R u63 Z3024 63),(R Z4284 u39 39)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4876 u8 8) u39 39),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1096,Z6719,Z1096,Z1096⟩,(R u48 Z2360 48),(R u127 Z3261 127)⟩,⟨⟨(R Z299 u102 102),Z5131,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1404,Z6976,Z1404,Z1404⟩,(R u113 Z2634 113),Z3604⟩,⟨⟨(R Z591 u44 44),(R Z5366 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u100 Z1799 100),(R (R Z7310 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u127 Z2850 127),Z3881⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6054,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2142,(R (R Z7555 u24 24) u88 88),Z2142,Z2142⟩,(R Z3095 u44 44),(R Z4484 u39 39)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4934 u56 56) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1179 u88 88),Z6791,(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3324⟩,⟨⟨(R Z400 u88 88),Z5195,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1493,Z7013,Z1493,Z1493⟩,Z2688,Z3649⟩,⟨⟨Z671,Z5596,Z671,Z671⟩,⟨(R Z1918 u102 102),(R (R Z7410 u24 24) u88 88),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u113 Z2943 113),(R Z4044 u8 8)⟩,⟨⟨Z952,Z6302,Z952,Z952⟩,⟨Z2171,Z7646,Z2171,Z2171⟩,(R u63 Z3140 63),Z4656⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4988 u56 56) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z6844,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R u113 Z2532 113),Z3458⟩,⟨⟨(R u65 Z447 65),(R Z5250 u39 39),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1525 u26 26),(R (R (R Z7084 u24 24) u88 88) u94 94),(R Z1525 u26 26),(R Z1525 u26 26)⟩,(R u113 Z2738 113),Z3765⟩,⟨⟨Z715,(R Z5662 u96 96),Z715,Z715⟩,⟨(R u40 (R u38 Z1936 38) 40),(R (R Z7499 u24 24) u88 88),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,(R Z2991 u26 26),Z4144⟩,⟨⟨(R u82 Z998 82),(R (R Z6386 u24 24) u88 88),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u108 Z2219 108),Z7744,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3196,(R (R (R Z4748 u8 8) u56 56) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4798 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1059,(R Z6530 u94 94),Z1059,Z1059⟩,⟨Z2345,Z7850,Z2345,Z2345⟩,(R u63 Z3237 63)⟩,⟨⟨Z275,(R Z5065 u39 39),Z275,Z275⟩,⟨Z1383,(R (R (R Z6948 u24 24) u88 88) u94 94),Z1383,Z1383⟩,(R u113 (R u82 Z2577 82) 113),Z3559⟩,⟨⟨(R u15 Z519 15),Z5312,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7136,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2804 u102 102),Z3854⟩,⟨⟨(R u79 Z754 79),(R Z5850 u56 56),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2108,(R (R Z7525 u24 24) u88 88),Z2108,Z2108⟩,(R u127 Z3049 127),Z4344⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4897 u8 8),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1109 82),Z6727,(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u48 Z2364 48),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u79 Z328 79),(R (R Z5140 u39 39) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1414,Z6981,Z1414,Z1414⟩,Z2647,Z3617⟩,⟨⟨(R u15 Z632 15),(R (R Z5394 u39 39) u56 56),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u100 Z1847 100),(R (R Z7318 u24 24) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2896,Z3922⟩,⟨⟨(R u90 (R u82 Z905 82) 90),(R (R Z6114 u24 24) u88 88),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2146,(R (R Z7563 u24 24) u88 88),Z2146,Z2146⟩,(R u108 Z3105 108),Z4508⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4940 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1247,(R (R (R Z6795 u24 24) u88 88) u94 94),Z1247,Z1247⟩,(R u49 Z2509 49),Z3357⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5202,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1497 u94 94),Z7031,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u100 Z2692 100),Z3706⟩,⟨⟨Z689,(R (R Z5605 u56 56) u96 96),Z689,Z689⟩,⟨Z1923,Z7449,Z1923,Z1923⟩,(R u113 Z2953 113),(R Z4060 u76 76)⟩,⟨⟨(R Z964 u81 81),Z6326,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u108 Z2176 108),Z7663,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u127 Z3154 127),Z4676⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5001 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z6862,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,(R u113 (R Z2540 u81 81) 113),Z3467⟩,⟨⟨Z455,(R (R Z5260 u39 39) u96 96),Z455,Z455⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7089 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2745 113),Z3774⟩,⟨⟨(R Z721 u94 94),Z5707,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R (R Z7503 u24 24) u88 88),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,(R u90 Z2998 90),Z4172⟩,⟨⟨Z1005,(R (R Z6398 u24 24) u88 88),Z1005,Z1005⟩,⟨Z2241,Z7756,Z2241,Z2241⟩,Z3201,(R Z4756 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4838 u8 8) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1071 u81 81),Z6590,(R Z1071 u81 81),(R Z1071 u81 81)⟩,(R u48 (R u38 Z2350 38) 48),(R u127 Z3250 127)⟩,⟨⟨Z285,(R Z5077 u96 96),Z285,Z285⟩,⟨Z1392,(R (R Z6955 u24 24) u88 88),Z1392,Z1392⟩,(R u49 Z2598 49),Z3575⟩,⟨⟨(R u79 Z555 79),(R Z5349 u56 56),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1753 100),Z7162,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2829 u39 39) u56 56),Z3863⟩,⟨⟨(R u15 Z761 15),(R (R Z5974 u24 24) u88 88),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2125,(R (R Z7530 u24 24) u88 88),Z2125,Z2125⟩,(R u127 Z3057 127),(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4910 u76 76) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,Z6738,Z1129,Z1129⟩,Z2380,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z340 79),(R Z5147 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1435 90),Z6995,(R u90 Z1435 90),(R u90 Z1435 90)⟩,(R (R Z2673 u36 36) u56 56),Z3632⟩,⟨⟨(R u79 Z647 79),Z5402,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z7399 u24 24) u88 88),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R (R Z2910 u88 88) u104 104),(R Z3984 u8 8)⟩,⟨⟨Z917,Z6130,Z917,Z917⟩,⟨Z2156,(R Z7586 u94 94),Z2156,Z2156⟩,(R u108 Z3113 108),(R Z4548 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4950 u76 76),Z141,Z141⟩,⟨(R u90 Z1264 90),(R (R Z6805 u24 24) u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u49 Z2519 49),Z3413⟩,⟨⟨(R u1 Z414 1),(R Z5211 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1504,Z7036,Z1504,Z1504⟩,(R u49 Z2701 49),Z3735⟩,⟨⟨Z694,(R Z5635 u56 56),Z694,Z694⟩,⟨(R u40 (R u38 Z1928 38) 40),Z7484,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,Z2961,(R (R Z4092 u39 39) u76 76)⟩,⟨⟨(R Z969 u81 81),(R (R Z6354 u24 24) u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2180,Z7685,Z2180,Z2180⟩,(R u127 Z3165 127),Z4704⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5010 u76 76) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z6881,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,(R u49 Z2544 49),Z3512⟩,⟨⟨(R Z483 u26 26),(R Z5267 u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1628 u24 24),(R (R Z7094 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R Z2775 u56 56),Z3800⟩,⟨⟨(R u15 Z731 15),(R (R Z5731 u39 39) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1944 38),(R (R Z7509 u24 24) u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,(R u90 Z3004 90),Z4204⟩,⟨⟨(R u82 Z1012 82),Z6438,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z7764,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,Z3214,(R Z4767 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22797 ok22797)
