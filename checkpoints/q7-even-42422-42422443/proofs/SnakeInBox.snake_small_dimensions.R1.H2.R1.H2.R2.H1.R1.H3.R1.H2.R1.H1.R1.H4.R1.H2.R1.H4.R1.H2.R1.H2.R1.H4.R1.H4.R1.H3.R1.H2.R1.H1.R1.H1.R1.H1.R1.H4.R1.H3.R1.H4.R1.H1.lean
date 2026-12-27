import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s37286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 1062926485121433612) (lf 57349)) (node (lf 319523) (lf 900822190994817082) (lf 8117477217419641045042) (lf 319523)) (node (lf 99740291233317385855918146) (lf 963856087935975452) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712016041) (lf 8043744299713359953998) (lf 16712016041) (lf 16712016041))) (node (node (lf 79790579942186610048679940) (lf 3211625) (lf 9932406804) (lf 79790579942186610048679940)) (node (lf 1400875) (lf 5100470288) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 8264925063722461151272) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867093) (lf 115455096930340) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035244966473436872712) (lf 107212852920344) (lf 11408850980) (lf 10035244966473436872712)) (node (lf 1387139474911428628) (lf 954865381221548048) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 68725987057755) (lf 1116994970222805036) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 15570108511) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 107213658619944) (lf 129753513033766) (lf 14698127515)) (node (lf 1597507) (lf 123151745122328) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 9150539919346505515054) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 1044909887320358920) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1204363) (lf 3244363) (lf 828739301008605196) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 954873085252239432) (lf 8117477227315245695044) (lf 88859811120682653817520134)) (node (lf 51132458688525) (lf 837755297698627612) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772246187) (lf 882780300131205128) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033517067) (lf 3506553) (lf 891794094777827348) (lf 5033517067)) (node (lf 59926403964941) (lf 981870486713761808) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704470319253) (lf 7896107275837910876200) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982863572) (lf 122608700391472) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161436819) (lf 116559171977240) (lf 909824986230177828) (lf 14161436819)) (node (lf 100617327796375) (lf 123151745384464) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 138546787221548) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599021) (lf 76974940848136) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537361549) (lf 107214597963820) (lf 9003001993354556440618) (lf 10537361549)) (node (lf 97926681115943859833552900) (lf 900822184887795736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 9150485882748046737466) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 107761266884616) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 7453367388276404027404) (lf 4630814725)) (node (lf 31338833174565) (lf 138549404860492) (lf 120959567364166) (lf 31338833174565)) (node (lf 13893197967) (lf 7896134290838605381660) (lf 13893197967) (lf 13893197967)) (node (lf 7449731119) (lf 1004413776973873164) (lf 7449731119) (lf 7449731119))) (node (node (lf 24740957888517) (lf 123156241842243) (lf 108861583835156) (lf 24740957888517)) (node (lf 131403384938639) (lf 1134999473395925008) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804116164759) (lf 9298113868637915480104) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 891820484734795844) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558232961156) (lf 837759151358033948) (lf 909835981346619428) (lf 116558232961156)) (node (lf 8120639529) (lf 1135030259721961488) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344028) (lf 1135026961187029036) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 974943) (lf 9002677715489687502856) (lf 974943) (lf 974943))) (node (node (lf 270351) (lf 116561319460908) (lf 13153894448) (lf 270351)) (node (lf 98531217785703672605851654) (lf 138546787221528) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 9298086864632337252424) (lf 7449944167) (lf 7449944167)) (node (lf 3424553) (lf 134149546344456) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11208351879) (lf 3178845) (lf 9002956940865608237068) (lf 11208351879)) (node (lf 57728186064937) (lf 1008926176385433690) (lf 134154512400466) (lf 57728186064937)) (node (lf 102158438020456222074355730) (lf 837761893560320040) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679251) (lf 1004413777510744084) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301739535) (lf 109964249595920) (lf 765703198936973348) (lf 5301739535)) (node (lf 133603213631667) (lf 95662612267024) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825607806998102042) (lf 1116988373152940076) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1121531563521933496) (lf 1004418179181199434) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10330320810210796666888) (lf 92361929850915) (lf 1099005860212703268) (lf 10330320810210796666888)) (node (lf 16845856947) (lf 927833887449874456) (lf 16845856947) (lf 16845856947)) (node (lf 12987084341976450695200) (lf 900815588086579246) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3252619) (lf 91268592222216) (lf 3252619) (lf 3252619))) (node (node (lf 1237135) (lf 900827139535339566) (lf 15570108464) (lf 1237135)) (node (lf 57729259970569) (lf 6715371533333206204444) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 1117005965339246668) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309873) (lf 81373255860236) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 90119) (lf 3260741) (lf 91268860657676) (lf 90119)) (node (lf 1400995) (lf 954865386523361338) (lf 9003074055346641010738) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 1134992876326191132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 8043744303011894837332) (lf 1925227) (lf 1925227))) (node (node (lf 110512261111941) (lf 3244397) (lf 1098959680723779604) (lf 110512261111941)) (node (lf 90068884532266470469812234) (lf 123151744958480) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045637) (lf 819747496258879528) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389566565) (lf 120952655151140) (lf 8389566565) (lf 8389566565))) (node (node (lf 3422724115) (lf 4496654360) (lf 97859890708516) (lf 3422724115)) (node (lf 31339772796967) (lf 1135009369000722448) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398294557) (lf 954873077803057196) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 16375513183) (lf 2072701) (lf 2072701))) (node (node (lf 14698373275) (lf 963877533915988008) (lf 1044928579018031146) (lf 14698373275)) (node (lf 680003) (lf 837765192095219736) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 9150593962542034059310) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 7231925392399170682888) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3391821) (lf 990868890009862156) (lf 1597587)) (node (lf 100616656707719) (lf 1008916278633300040) (lf 115461874925636) (lf 100616656707719)) (node (lf 59928551661581) (lf 7896107269240841109532) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429613) (lf 1004418174752014344) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13624254603) (lf 3391869) (lf 1044916484390125588) (lf 13624254603)) (node (lf 59926403915789) (lf 92361929850896) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470204565) (lf 9298059825442386935848) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023543) (lf 122609640030256) (lf 2023543) (lf 2023543))) (node (node (lf 1946329107) (lf 123158389325848) (lf 891813885987192868) (lf 1946329107)) (node (lf 1107986675685277862) (lf 1008919572671741968) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123709890978005) (lf 1008919572671741996) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980549853) (lf 9002641686692668473352) (lf 16980549853) (lf 16980549853))) (node (node (lf 10805813397) (lf 109962102112300) (lf 11945787440) (lf 10805813397)) (node (lf 125908377182341) (lf 109956263641112) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315693637) (lf 927851479636213832) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 9002893888271801679880) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 8560172032700990390284) (lf 10000375941)) (node (lf 26940786663433) (lf 1008919579315667022) (lf 9003074066341757288518) (lf 26940786663433)) (node (lf 15101190345) (lf 8265096193911231774748) (lf 15101190345) (lf 15101190345)) (node (lf 1958063) (lf 1062972117002059788) (lf 1958063) (lf 1958063))) (node (node (lf 81000834017446539126980612) (lf 107212852920336) (lf 111060607123476) (lf 81000834017446539126980612)) (node (lf 130853629116558) (lf 109955994976272) (lf 130853629116558) (lf 130853629116558)) (node (lf 1108007568553951382) (lf 9150593959243499175976) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 1004418178778546244) (lf 2039929) (lf 2039929))) (node (node (lf 3691192343) (lf 107212853313564) (lf 13556596772) (lf 3691192343)) (node (lf 16711622839) (lf 783712100156669976) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 6863008546213539004462) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 801715503818375176) (lf 2056415) (lf 2056415))) (node (node (lf 778267) (lf 119859854393388) (lf 1098986069003108400) (lf 778267)) (node (lf 127008023060679) (lf 963886874261880856) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 9298113886230101524552) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 8707908112678497615880) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 134149814779916) (lf 13356032135)) (node (lf 89464347826477860678582280) (lf 1117015863829921888) (lf 134155183489116) (lf 89464347826477860678582280)) (node (lf 133605361361107) (lf 954855485616783400) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 14966489108) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 113260637044752) (lf 882796790993436708) (lf 11745222791)) (node (lf 1089973376418857106) (lf 1116988373152940048) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139083) (lf 100060658843692) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 1004423676739420234) (lf 2056315) (lf 2056315))) (node (node (lf 10330428900450345582600) (lf 783718705078321192) (lf 891803990382477350) (lf 10330428900450345582600)) (node (lf 138001260109979) (lf 1008898681950502936) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709958095008) (lf 9150485876150976970798) (lf 123709958095008) (lf 123709958095008)) (node (lf 3350935) (lf 765686706665242632) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 1008913530592428078) (lf 1062970465587003440) (lf 1318945)) (node (lf 15638012103) (lf 7895963154052764991516) (lf 15638012103) (lf 15638012103)) (node (lf 108807751456828358694338600) (lf 1117009263874179148) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424565) (lf 9002677717688710758412) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 7231889365801174908940) (lf 1138821)) (node (lf 6778363941) (lf 1008908582051905594) (lf 115461069619256) (lf 6778363941)) (node (lf 981897982089117834) (lf 7600842270470639566876) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960235) (lf 9298140914424935563348) (lf 16040960235) (lf 16040960235))) (node (node (lf 900812293645844612) (lf 3285391) (lf 7231889370199221420052) (lf 900812293645844612)) (node (lf 1053937981793255562) (lf 85764859985936) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544308438262509879316) (lf 9297978760649094119464) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905641320661) (lf 11140849702) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10134659219) (lf 95662008287256) (lf 393252) (lf 10134659219)) (node (lf 93696104730989123407757334) (lf 981894675969933328) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555767885) (lf 1117002666804314156) (lf 53332555767885) (lf 53332555767885)) (node (lf 14020102025499227619420) (lf 5460866824533992112136) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10477894764999764770828) (lf 1116999921246863400) (lf 8707664936990316838954) (lf 10477894764999764770828)) (node (lf 1728707) (lf 954858784151683096) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 9150485880549023481910) (lf 1925315) (lf 1925315)) (node (lf 3522841) (lf 8560090965708674318344) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3408207) (lf 7231925394598193938444) (lf 1409359877)) (node (lf 127005875298439) (lf 1135017068199903304) (lf 134153572876356) (lf 127005875298439)) (node (lf 12249124504285601153036) (lf 9298059818845317169180) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13429720636300764741676) (lf 1044909887320743944) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 13624369291) (lf 3539325) (lf 7305712375291212873748) (lf 13624369291)) (node (lf 26941189349415) (lf 900812289282998288) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098995421161226388) (lf 981877083783921704) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147447) (lf 1004413779524010034) (lf 8121147447) (lf 8121147447))) (node (node (lf 5704458261) (lf 756694358065217564) (lf 1062950674377408548) (lf 5704458261)) (node (lf 1515577) (lf 1008922871206674448) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 1008922871206674476) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056887) (lf 666607514862911496) (lf 1056887) (lf 1056887))) (node (node (lf 14832378013) (lf 10939367468) (lf 882806686598234160) (lf 14832378013)) (node (lf 8412670170696942895236) (lf 1117002666804314136) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 1008916274136842312) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 8117477194329896861704) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3424599) (lf 8117459182130410602508) (lf 1105927)) (node (lf 57727112241161) (lf 981901280086278228) (lf 120959835799626) (lf 57727112241161)) (node (lf 15034073288) (lf 8265105201110486532124) (lf 15034073288) (lf 15034073288)) (node (lf 16040911023) (lf 765693306889125908) (lf 16040911023) (lf 16040911023))) (node (node (lf 85771370446980) (lf 10939105296) (lf 8117513229723985657876) (lf 85771370446980)) (node (lf 26941055115281) (lf 117653515894800) (lf 26941055115281) (lf 26941055115281)) (node (lf 51133398278219) (lf 837765192095219756) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872496543863466164280) (lf 1044942872669577284) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 14093533220) (lf 14429642899)) (node (lf 1531963) (lf 1116978477548142616) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 8264961095818015064110) (lf 778319) (lf 778319)) (node (lf 137455464202462) (lf 9127100424) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 86441664369572614215221262) (lf 123158389325868) (lf 1098987168514752560) (lf 86441664369572614215221262)) (node (lf 7896134315035445444742) (lf 1135023662652096536) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257831) (lf 9150566955237920948296) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 6272559594774731063308) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40133315338247) (lf 3490145) (lf 9003074034455920082956) (lf 40133315338247)) (node (lf 128104447402121) (lf 1135043458626453624) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206034056162730178) (lf 1116985074618040360) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880243) (lf 93464864047140) (lf 16577880243) (lf 16577880243))) (node (node (lf 26939175854093) (lf 119857706909712) (lf 990883183660941348) (lf 26939175854093)) (node (lf 7852204083) (lf 100060658843664) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956933029675210) (lf 981884780365135916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 14966997074) (lf 8389615675) (lf 8389615675))) (node (node (lf 3959660571) (lf 878304193193394216) (lf 1098969576328527910) (lf 3959660571)) (node (lf 16980074653) (lf 100059182366744) (lf 16980074653) (lf 16980074653)) (node (lf 876647) (lf 1008901980485681198) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 801715503818473480) (lf 3326217) (lf 3326217))) (node (node (lf 2214797329) (lf 837769597188259894) (lf 1099008059235991600) (lf 2214797329)) (node (lf 128106595131529) (lf 9297915703657241051164) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 1135024762163740748) (lf 15638257865) (lf 15638257865)) (node (lf 3506487) (lf 801717702841630732) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 8560054939110678544396) (lf 1138823)) (node (lf 30239321546759) (lf 1135014320964337722) (lf 134152767569976) (lf 30239321546759)) (node (lf 51132458688581) (lf 7379517370382741323804) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 8265123247394833252438) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885787659) (lf 3375481) (lf 8707628896098669903892) (lf 2885787659)) (node (lf 26941055131661) (lf 85767007469584) (lf 26941055131661) (lf 26941055131661)) (node (lf 134705007206611) (lf 9150422822457658785832) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641205973) (lf 11409285162) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013723795) (lf 109962102112280) (lf 134148203610148) (lf 12013723795)) (node (lf 135802102669491) (lf 113254932774928) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555702301) (lf 117653516156972) (lf 53332555702301) (lf 53332555702301)) (node (lf 139105067245805) (lf 6567671468958578475016) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10478164980977407000588) (lf 95668450738220) (lf 8117450191423830261802) (lf 10478164980977407000588)) (node (lf 97926681115943860034904130) (lf 900819985864507416) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1597603) (lf 1116992771199696950) (lf 1597603) (lf 1597603)) (node (lf 3440925) (lf 8560117987306438590472) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 8560090967907697573900) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 119859854393420) (lf 9003056050843736145988) (lf 8486322021408760414342)) (node (lf 12322920488879339945998) (lf 981870486714155036) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980484331) (lf 76972189581324) (lf 16980484331) (lf 16980484331))) (node (node (lf 42333143932939) (lf 3506559) (lf 101165002326036) (lf 42333143932939)) (node (lf 91277957943850287122137102) (lf 963862685005709328) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104422856248672278) (lf 9150512894450206359592) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 1099000916571226162) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670533) (lf 85766403620892) (lf 990899676335603748) (lf 117108525670533)) (node (lf 31339772715033) (lf 1008926169741606928) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218653) (lf 1117010363385823276) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007735) (lf 7748299118475156291592) (lf 1007735) (lf 1007735))) (node (node (lf 14832345229) (lf 113262784528428) (lf 1062950674377408560) (lf 14832345229)) (node (lf 56630151028807) (lf 117653516156952) (lf 56630151028807) (lf 56630151028807)) (node (lf 16443613413) (lf 7896134315027861192776) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 9002956938666584981512) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 8117477196528920117260) (lf 9597689991)) (node (lf 31338833158153) (lf 1008923975214694486) (lf 9003002010946742485066) (lf 31338833158153)) (node (lf 102158438020456222141603906) (lf 9298167905236374257692) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1958121) (lf 1004400583371014164) (lf 1958121) (lf 1958121))) (node (node (lf 85771370446980) (lf 107214597963792) (lf 134150351650836) (lf 85771370446980)) (node (lf 1466419) (lf 138546786959376) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961290) (lf 954858784151683116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775554745) (lf 945864779774967878) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 963870385950048390) (lf 1008913529384468508) (lf 16375513124) (lf 963870385950048390)) (node (lf 11585104751532957843482) (lf 819747494782369816) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827023) (lf 837765193303277614) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 1098953083654012936) (lf 3162371) (lf 3162371))) (node (node (lf 1826977) (lf 138549404860460) (lf 1098989367538040880) (lf 1826977)) (node (lf 1646665) (lf 1117015860944044056) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 954876376337989708) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 7231790286609372577804) (lf 3506479) (lf 3506479)))) (node (node (node (lf 22541666230281) (lf 3195235) (lf 801722100888141844) (lf 22541666230281)) (node (lf 127554691580040) (lf 95660598820880) (lf 127554691580040) (lf 127554691580040)) (node (lf 8929206034056095482002) (lf 783718699239850024) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 107758515421220) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 82208726765350394861289480) (lf 136350381572112) (lf 801734195516096548) (lf 82208726765350394861289480)) (node (lf 3825508373) (lf 1135007169977434128) (lf 3825508373) (lf 3825508373)) (node (lf 9224371956382669815962) (lf 900822184887795756) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 1062972121699680338) (lf 16980599003) (lf 16980599003))) (node (node (lf 85232590957988797898440714) (lf 900827139132686376) (lf 107763280150566) (lf 85232590957988797898440714)) (node (lf 516151) (lf 113254932512792) (lf 516151) (lf 516151)) (node (lf 942115) (lf 9298086850338686091310) (lf 942115) (lf 942115)) (node (lf 3326221) (lf 909801896485978120) (lf 3326221) (lf 3326221))) (node (node (lf 15100813469) (lf 1008906383028650038) (lf 9002893911361545863218) (lf 15100813469)) (node (lf 50033081294923) (lf 900805692213264412) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638241481) (lf 1117015860944044108) (lf 15638241481) (lf 15638241481)) (node (lf 3440955) (lf 909804095509135372) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 1098955282677268492) (lf 90117)) (node (lf 352291) (lf 900827140340645946) (lf 134152364916786) (lf 352291)) (node (lf 99739700883462732043010058) (lf 981870486713892892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638012073) (lf 8265105228598277226574) (lf 15638012073) (lf 15638012073))) (node (node (lf 79791760605864921497911300) (lf 3309929) (lf 990873288056274964) (lf 79791760605864921497911300)) (node (lf 32438747504683) (lf 113254932348944) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158341) (lf 9150368779262130241576) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389599349) (lf 122609640030244) (lf 8389599349) (lf 8389599349))) (node (node (lf 10035244966473436856328) (lf 92369915805720) (lf 1044928579017981988) (lf 10035244966473436856328)) (node (lf 1387172460663029780) (lf 981886979388424208) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 53332555816989) (lf 1135009369000722476) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 15571083368) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698111123) (lf 927833893154439208) (lf 882798990016774186) (lf 14698111123)) (node (lf 565315) (lf 136347495268376) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 9298113871936450363438) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 1062924286098276360) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1335435) (lf 3260747) (lf 882782497342357516) (lf 1335435)) (node (lf 100617059377319) (lf 963880284506996808) (lf 8560199085085080240196) (lf 100617059377319)) (node (lf 59928551710733) (lf 900805692481929244) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224444023324234301610) (lf 1004410478170505224) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9597722763) (lf 3187075) (lf 909808493555744788) (lf 9597722763)) (node (lf 26941055082509) (lf 1008892084880637968) (lf 26941055082509) (lf 26941055082509)) (node (lf 134705007206597) (lf 8043681228427855724584) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027414004498644) (lf 111057050353712) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 7748434236364146507923) (lf 116561319460888) (lf 11945787428) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 136347495530512) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718491165) (lf 954876376337989676) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599005) (lf 8117197971152999383048) (lf 16980599005) (lf 16980599005))) (node (node (lf 121506572230797) (lf 102265520603180) (lf 8707908131370195288106) (lf 121506572230797)) (node (lf 125908377215173) (lf 102259682131992) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258181) (lf 9298059835337991585850) (lf 7047258181) (lf 7047258181)) (node (lf 3408159) (lf 8117450172732132589576) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3293523) (lf 7748515293456293724172) (lf 9463472261)) (node (lf 22542605918217) (lf 138551552344140) (lf 127556637229126) (lf 22542605918217)) (node (lf 16040714439) (lf 9150512887853136592924) (lf 16040714439) (lf 16040714439)) (node (lf 1958123) (lf 1004418175020449804) (lf 1958123) (lf 1958123))) (node (node (lf 42334217674757) (lf 10938941456) (lf 8707754996888236507156) (lf 42334217674757)) (node (lf 96218677297294) (lf 95660598984720) (lf 96218677297294) (lf 96218677297294)) (node (lf 135804116066455) (lf 8265105207707556298792) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 1004411581708681284) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 878304192388087836) (lf 13288128548) (lf 954848892909928580)) (node (lf 8120639513) (lf 1135043453861691408) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520860) (lf 1117015860944044076) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 747672307484622856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778273) (lf 117658683621420) (lf 990899676335603760) (lf 778273)) (node (lf 98531217821732469624815622) (lf 954876376337989656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 7896161336625625464904) (lf 7047274567) (lf 7047274567)) (node (lf 3506473) (lf 8560280116893024223240) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13355835527) (lf 3244381) (lf 120955675049996) (lf 13355835527)) (node (lf 57727649128457) (lf 1117012567442522202) (lf 9003002015344788996178) (lf 57727649128457)) (node (lf 120410953392339) (lf 900812289283031080) (lf 120410953392339) (lf 120410953392339)) (node (lf 7852679219) (lf 945837291984273428) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 10939367440) (lf 91262686642212) (lf 5301985295)) (node (lf 837769598262853778) (lf 927837185984806928) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510733439179) (lf 1135002771930857516) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905708437688) (lf 13556768842) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10330428900450345598996) (lf 92369915838504) (lf 1099008059235991588) (lf 10330428900450345598996)) (node (lf 12550758555) (lf 954855485616750616) (lf 12550758555) (lf 12550758555)) (node (lf 12987084341976450695200) (lf 7600959373956556062766) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3285391) (lf 8117315064743311228936) (lf 3285391) (lf 3285391))) (node (node (lf 1826967) (lf 107214061273134) (lf 15838576688) (lf 1826967)) (node (lf 1477237857281687560) (lf 7379454319987958022172) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 66527500509225) (lf 1135020364117164108) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326257) (lf 8117234002149041668108) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 765688905688498188) (lf 155655)) (node (lf 1466531) (lf 954870335869190202) (lf 107764488110136) (lf 1466531)) (node (lf 129207314800843) (lf 6715398554930970476572) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742795) (lf 8265105231896812109908) (lf 7315742795) (lf 7315742795))) (node (node (lf 92368171745412) (lf 3260781) (lf 6567788569145960087572) (lf 92368171745412)) (node (lf 102816082649227) (lf 136347495104528) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 7822239234749645635624) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566549) (lf 129757338239012) (lf 8389566549) (lf 8389566549))) (node (node (lf 5570207763) (lf 13086588952) (lf 101158828245028) (lf 5570207763)) (node (lf 93694038668630720082395158) (lf 109956263641104) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605901) (lf 963880277192015916) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727329366109) (lf 16376389748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618171440365453450) (lf 981891932425502760) (lf 1062942977795948586) (lf 8043618171440365453450)) (node (lf 1614019) (lf 900815587817930776) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 9298167915131978907694) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 7305712368694143107080) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 1044912086343614476) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 1008916280780783688) (lf 120959433146436) (lf 127005875314855)) (node (lf 59929625468941) (lf 8043681221830785957916) (lf 59929625468941) (lf 59929625468941)) (node (lf 68726792233005) (lf 9127583752) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476787339) (lf 3416479) (lf 1062930883168043028) (lf 11476787339)) (node (lf 11068532859376786292772) (lf 783718697226534928) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1098999269653364932) (lf 927833887450169384) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121147507) (lf 778288) (lf 8121147507) (lf 8121147507))) (node (node (lf 1946361877) (lf 136350381572120) (lf 909828284765110308) (lf 1946361877)) (node (lf 1107986675685277846) (lf 1117005965339246608) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139103322218715) (lf 1117005965339246636) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980484317) (lf 666607514057605128) (lf 16980484317) (lf 16980484317))) (node (node (lf 121506840682645) (lf 109955995164716) (lf 990889780730806320) (lf 121506840682645)) (node (lf 1026937276696404162) (lf 927851479636181016) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315693605) (lf 954873077803089992) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 108860778528776) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 8707745985290935238668) (lf 13221601413)) (node (lf 57727649128487) (lf 1117005970372755534) (lf 8117513259410799607882) (lf 57727649128487)) (node (lf 1695945) (lf 9150539909450900865052) (lf 1695945) (lf 1695945)) (node (lf 16040943823) (lf 81370236092436) (lf 16040943823) (lf 16040943823))) (node (node (lf 81000834017453136398098442) (lf 92369915805712) (lf 8707773011286746021908) (lf 81000834017453136398098442)) (node (lf 26941189365801) (lf 5100634128) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553853078) (lf 9298167911833444024360) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 70926621122665) (lf 13154115652) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838675991) (lf 927831143905607708) (lf 990902974870536228) (lf 5838675991)) (node (lf 136901614297257) (lf 900805692213133336) (lf 136901614297257) (lf 136901614297257)) (node (lf 794719) (lf 7379517380278345973806) (lf 794719) (lf 794719)) (node (lf 2023663) (lf 828737101985251336) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 123151745122339) (lf 13288128560) (lf 188431)) (node (lf 127008023109831) (lf 981901273039798296) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040927463) (lf 8043744296414825070664) (lf 16040927463) (lf 16040927463)) (node (lf 3326251) (lf 9003056017858387312648) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3408225) (lf 8560280119092047478796) (lf 1122313)) (node (lf 89464347826477860678565896) (lf 1117015865977405536) (lf 134155988795496) (lf 89464347826477860678565896)) (node (lf 120410819158163) (lf 963862685005742120) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 990873288258060308) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 113262784528400) (lf 891803990382395428) (lf 13892706439)) (node (lf 8929061901273685835922) (lf 1135002771930857488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733373595) (lf 927841584031383596) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615731) (lf 1062960569982378058) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269787) (lf 819747502097350696) (lf 11140464678) (lf 1269787)) (node (lf 1126002723126591642) (lf 1116985074618007576) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843877) (lf 9298059828740921819182) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 93467615510536) (lf 3178761) (lf 3178761))) (node (node (lf 2214830105) (lf 1116988376039227438) (lf 1098999263142838320) (lf 2214830105)) (node (lf 13490512009) (lf 8043537106642709839900) (lf 13490512009) (lf 13490512009)) (node (lf 13282196222757367775272) (lf 1135023662652096588) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3359031) (lf 747674506507878412) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 7305676342096147333132) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 1008913531397734458) (lf 120958627840056) (lf 88255274378863047984037892)) (node (lf 1053955576127045770) (lf 7822203199355556839452) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 9150593983432754987092) (lf 16846266603) (lf 16846266603))) (node (node (lf 109962438189190) (lf 3482023) (lf 7453250299084138692628) (lf 109962438189190)) (node (lf 1053944578863022218) (lf 783712100156669968) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12544308434414017740820) (lf 837761894768394280) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104664576213) (lf 14966636582) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10403094675) (lf 100066497314840) (lf 120952453464100) (lf 10403094675)) (node (lf 93696104730988573316399126) (lf 1008916274136809488) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725987057749) (lf 1135017065582231596) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025499227553884) (lf 630578717038575624) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 85837127537679366701088780) (lf 1134999476013858856) (lf 101166478721066) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 1008901980485435416) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 9298059833138968330294) (lf 1925283) (lf 1925283)) (node (lf 3244315) (lf 8707664918298619166728) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3440975) (lf 7305712370893166362636) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 113260637044812) (lf 8560280149878373056580) (lf 6715398561535624495238)) (node (lf 12249124504285601103884) (lf 927827290380402716) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13429788191944845393964) (lf 1098953083654234120) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 13624500363) (lf 3359103) (lf 97866467393556) (lf 13624500363)) (node (lf 91276186993368266130636814) (lf 92364077334544) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9003002017000365523092) (lf 1008898681950797864) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986667575) (lf 1004418177570586674) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946329093) (lf 878294296783290396) (lf 1098979471933243428) (lf 1946329093)) (node (lf 3825655849) (lf 1117009263874179088) (lf 3825655849) (lf 3825655849)) (node (lf 139103053766813) (lf 1117009263874179116) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 6567707497755597504520) (lf 1056879) (lf 1056879))) (node (node (lf 10537312397) (lf 5100822572) (lf 12348489776) (lf 10537312397)) (node (lf 1026937276495052932) (lf 1135017065582231576) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906709733) (lf 1117002666804346952) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 8707773004689676255240) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 8560181039900245147660) (lf 2617319431)) (node (lf 31339370061861) (lf 1008922877850550356) (lf 129755928952906) (lf 31339370061861)) (node (lf 1728595) (lf 8265123215508996046876) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 81370236190740) (lf 16040714415) (lf 16040714415))) (node (node (lf 85771370446980) (lf 4496654352) (lf 120956211920916) (lf 85771370446980)) (node (lf 1369121227842879528) (lf 119852807585808) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 67626206978123) (lf 900815587817930796) (lf 67626206978123) (lf 67626206978123)) (node (lf 13872528070710259417144) (lf 1062957271447494724) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282159239) (lf 981874339434151964) (lf 14764703780) (lf 12282159239)) (node (lf 11584834533905444192282) (lf 1134992876326060056) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843423) (lf 9150404811357684154414) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 990866690986508296) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 136350381572140) (lf 13556596784) (lf 1319067)) (node (lf 8486430125394151096454) (lf 1008926169741606936) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911047) (lf 9150593976835685220424) (lf 16040911047) (lf 16040911047)) (node (lf 3408175) (lf 666609713886167052) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40133852209159) (lf 3514795) (lf 747678904554389524) (lf 40133852209159)) (node (lf 128105521160329) (lf 85763786211344) (lf 128105521160329) (lf 128105521160329)) (node (lf 8043744303020015894674) (lf 1134999473395957800) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315731) (lf 122606955348004) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175854089) (lf 119859854393360) (lf 1044926379994693668) (lf 26939175854089)) (node (lf 3422855189) (lf 954863182198259728) (lf 3422855189) (lf 3422855189)) (node (lf 8191345281055680184474) (lf 1008906378532012076) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 990907373118521426) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 900812289282998307) (lf 101166210285606) (lf 6107144219)) (node (lf 2072733) (lf 102258474057752) (lf 2072733) (lf 2072733)) (node (lf 942183) (lf 1116988373153185838) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 828737101985349640) (lf 3178765) (lf 3178765))) (node (node (lf 6509830169) (lf 900819991971561526) (lf 101167015591986) (lf 6509830169)) (node (lf 15638012041) (lf 783712100156801052) (lf 15638012041) (lf 15638012041)) (node (lf 15638257833) (lf 1008926169741606988) (lf 15638257833) (lf 15638257833)) (node (lf 3522871) (lf 828739301008506892) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 8707628891700623392780) (lf 1204359)) (node (lf 56628540153895) (lf 109962102145096) (lf 108864805060676) (lf 56628540153895)) (node (lf 59928551710789) (lf 819740899189112860) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 9150593986731289870426) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033271307) (lf 3408249) (lf 9002776801278559600660) (lf 5033271307)) (node (lf 59926672416811) (lf 927827290380009488) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510330785941) (lf 900812289551695912) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664461525) (lf 14966669354) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161207443) (lf 10939367448) (lf 828760191729549348) (lf 14161207443)) (node (lf 101717107859607) (lf 116553870311440) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057693) (lf 119852807847980) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245789) (lf 7231754255613330292744) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10478164982626875768844) (lf 95662008287276) (lf 9002893906963499352106) (lf 10478164982626875768844)) (node (lf 97926090784102505085681668) (lf 100060658843672) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8929278100447367282850) (lf 1135007169977614390) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 9002839845076273135624) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 8707664920497642422284) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 123156241842252) (lf 9003074065242245660740) (lf 8486322024707295297670)) (node (lf 12322920488879339913230) (lf 1008892084881031196) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980484325) (lf 122604942032908) (lf 16980484325) (lf 16980484325))) (node (node (lf 24740957921293) (lf 3539327) (lf 107762072190996) (lf 24740957921293)) (node (lf 96218744414351) (lf 981877083783626768) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248573974) (lf 9298086847040151207976) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130743) (lf 882806688410271800) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771907383428) (lf 107212853051420) (lf 1044942872669356068) (lf 85771907383428)) (node (lf 66524279136297) (lf 1117012562409111568) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053717661) (lf 1135024762163740716) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007727) (lf 81372987424776) (lf 1007727) (lf 1007727))) (node (node (lf 8117288054694580748428) (lf 116553870049315) (lf 1098979471933243440) (lf 8117288054694580748428)) (node (lf 47834057990151) (lf 119852807847960) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676933) (lf 8043708267617806041160) (lf 15906676933) (lf 15906676933)) (node (lf 3309863) (lf 120955406614536) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 8707773006888699510796) (lf 10134560903)) (node (lf 57728185999397) (lf 1008923977362178134) (lf 9003074068540780544074) (lf 57728185999397)) (node (lf 102157552558725185994768402) (lf 9298275991627431346204) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1941737) (lf 828743701672427540) (lf 1941737) (lf 1941737))) (node (node (lf 10470137988) (lf 102265520603152) (lf 9003001981259928535060) (lf 10470137988)) (node (lf 3959873587) (lf 819750793317302288) (lf 3959873587) (lf 3959873587)) (node (lf 104575551798932480008470554) (lf 963865983540641836) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905775456441) (lf 13288333382) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143619751945) (lf 1116999920441557020) (lf 1062970465587003428) (lf 18143619751945)) (node (lf 94905178124557991190806554) (lf 837761893560287256) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 7822257252446690033710) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 747672308155727880) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 138551552344108) (lf 14093533232) (lf 1269911)) (node (lf 57729259987013) (lf 1135043453861691416) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 963883575726948428) (lf 15503777959) (lf 15503777959)) (node (lf 3178801) (lf 7305577262904345001996) (lf 3178801) (lf 3178801)))) (node (node (node (lf 40133852274697) (lf 3309923) (lf 882786895388770324) (lf 40133852274697)) (node (lf 1044936279962468488) (lf 100059182202896) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1744981) (lf 7600842277067709333544) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 122608700391460) (lf 2007157) (lf 2007157))) (node (node (lf 10035172900632860393480) (lf 136352529055760) (lf 828755793682972708) (lf 10035172900632860393480)) (node (lf 7852204069) (lf 900822184887795728) (lf 7852204069) (lf 7852204069)) (node (lf 1810525) (lf 102259682132012) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 1099000918718709842) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361555) (lf 92364077334563) (lf 8117450189224807006246) (lf 10537361555)) (node (lf 516143) (lf 116553870049304) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 7896161322331974303790) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 945830694041813000) (lf 3375377) (lf 3375377))) (node (node (lf 1843361) (lf 1008913531129298998) (lf 108863597101106) (lf 1843361)) (node (lf 58829174317131) (lf 85767007600668) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638241449) (lf 1135030259721961548) (lf 15638241449) (lf 15638241449)) (node (lf 3473723) (lf 9395535884) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 6567788564747913576460) (lf 155653)) (node (lf 417827) (lf 102265520750650) (lf 9003001997752602951730) (lf 417827)) (node (lf 99740291179273090748661770) (lf 1008892084880769052) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835670185) (lf 9298122896727891165262) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 79791760605869319544422404) (lf 3342697) (lf 1044916484390027284) (lf 79791760605869319544422404)) (node (lf 58827831894059) (lf 116553869885456) (lf 58827831894059) (lf 58827831894059)) (node (lf 46734814781461) (lf 9297942731852075089960) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131109) (lf 778276) (lf 8121131109) (lf 8121131109))) (node (node (lf 1204243) (lf 2953076760) (lf 1062942977795899428) (lf 1204243)) (node (lf 1387172460662915092) (lf 1008908577555300368) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 51133398294605) (lf 109956263641132) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846119099) (lf 15838576735) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627467) (lf 927848736896958504) (lf 891806189405732906) (lf 12550627467)) (node (lf 581699) (lf 138546786959384) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 8265123225404600696878) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 1098953083654111240) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1597579) (lf 3342667) (lf 909804095509233676) (lf 1597579)) (node (lf 96218610196615) (lf 981894680869027912) (lf 8707773037675025088580) (lf 96218610196615)) (node (lf 59929625468997) (lf 7600959364060951412764) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 909801897895477256) (lf 1941613) (lf 1941613))) (node (node (lf 10403029131) (lf 3219847) (lf 9932505108) (lf 10403029131)) (node (lf 59926672416805) (lf 1116978477548142608) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330671253) (lf 8265042157312772997160) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 122609103093808) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1220629) (lf 119859854393368) (lf 1044932977064558628) (lf 1220629)) (node (lf 135801968320663) (lf 138546787221520) (lf 135801968320663) (lf 135801968320663)) (node (lf 105181121531399715726983244) (lf 963883575726948396) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 139104664527069) (lf 8559919828922833928200) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14832345243) (lf 107214866432044) (lf 828760191729549360) (lf 14832345243)) (node (lf 117111478853765) (lf 954865381221548056) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 981886979388571706) (lf 7047258149) (lf 7047258149)) (node (lf 3440927) (lf 8560172030501967134728) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 107761535320076) (lf 10000343173)) (node (lf 57727112241189) (lf 963883583041880142) (lf 129755660517446) (lf 57727112241189)) (node (lf 13893165199) (lf 9298086840443081441308) (lf 13893165199) (lf 13893165199)) (node (lf 1958119) (lf 9396019212) (lf 1958119) (lf 1958119))) (node (node (lf 42334217805837) (lf 13086425104) (lf 9002902902068126203924) (lf 42334217805837)) (node (lf 130853629149350) (lf 100059182366736) (lf 130853629149350) (lf 130853629149350)) (node (lf 1108007568553951430) (lf 8265123222106065813544) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 909834883244310596) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558702747780) (lf 900809546141335580) (lf 1062958370958917668) (lf 116558702747780)) (node (lf 66524279021593) (lf 756690501989793816) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135028616763703452) (lf 1135030259721961516) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056439) (lf 765686706262540296) (lf 2056439) (lf 2056439))) (node (node (lf 221207) (lf 117660831105068) (lf 1044942872669356080) (lf 221207)) (node (lf 98531217821735768159698950) (lf 1117005965339246616) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274535) (lf 8265096218100487585864) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 8707854069482969071624) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3277149) (lf 127552744914956) (lf 11208417415)) (node (lf 57728185999369) (lf 1135026963804553306) (lf 127558113624156) (lf 57728185999369)) (node (lf 133605092925651) (lf 92364077367336) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 1004418175557320724) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 5100822544) (lf 801731996492808228) (lf 11745222795)) (node (lf 1089973376620322978) (lf 954858784151683088) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003542139091) (lf 837769590141796396) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905708339384) (lf 14966931530) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 10330428896601853558792) (lf 92363473387560) (lf 828753594659766310) (lf 10330428896601853558792)) (node (lf 16845856939) (lf 963862685005709336) (lf 16845856939) (lf 16845856939)) (node (lf 1585337444088922144) (lf 7822320302841473335342) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3293443) (lf 8560036922513145774088) (lf 3293443) (lf 3293443))) (node (node (lf 1826959) (lf 963865988708352046) (lf 16375513136) (lf 1826959)) (node (lf 1477237857281671176) (lf 756690504405811228) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 13282196222757368004680) (lf 981901273039798348) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375413) (lf 8559955859918876213260) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 6567806579146423091212) (lf 77978150488493595035746308)) (node (lf 3020234789) (lf 963872585778118714) (lf 108863999754296) (lf 3020234789)) (node (lf 120410416439435) (lf 7379481341585722294300) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742763) (lf 8265123246295321624660) (lf 7315742763) (lf 7315742763))) (node (node (lf 109960357789828) (lf 3309933) (lf 9002758786880050085908) (lf 109960357789828)) (node (lf 837765199679471754) (lf 138546786795536) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327672045589) (lf 7896026211044618059816) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582389332) (lf 134155384815652) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570256915) (lf 95660598911000) (lf 107756703318052) (lf 5570256915)) (node (lf 93696104730989123407855654) (lf 927851479636181008) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398229021) (lf 981894675969933356) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658419804) (lf 1062970465587028060) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 1008898686447255592) (lf 1098971775351783466) (lf 1286173)) (node (lf 1630403) (lf 95662612267032) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 9298276001523035996206) (lf 1892515) (lf 1892515)) (node (lf 3473689) (lf 97865662087176) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1089541) (lf 3539277) (lf 1062926485121531916) (lf 1089541)) (node (lf 100617059360903) (lf 1117002669690388552) (lf 127556503011396) (lf 100617059360903)) (node (lf 12249124504285601153092) (lf 8265042150715703230492) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429788191944845590604) (lf 14966390792) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13624270987) (lf 3441021) (lf 1098959680723877908) (lf 13624270987)) (node (lf 11068532857727317475340) (lf 819747494782369808) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 990909030104334484) (lf 954855485617045544) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8121147495) (lf 1826864) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 136352529055768) (lf 12348489764) (lf 46731190542357)) (node (lf 1107986675685179542) (lf 1135020364117164048) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709890977949) (lf 1135020364117164076) (lf 123709890977949) (lf 123709890977949)) (node (lf 1139548161054703836) (lf 6124985639985762959368) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10805813389) (lf 109964249595948) (lf 1062947375842476080) (lf 10805813389)) (node (lf 954873085387358340) (lf 954873077803057176) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564549) (lf 963880277192048712) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 9002902895471056437256) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 9002893890470824935436) (lf 13221666949)) (node (lf 31338833174537) (lf 1135020366734786638) (lf 8707809069770579001418) (lf 31338833174537)) (node (lf 1843407) (lf 9298113862040845713436) (lf 1843407) (lf 1843407)) (node (lf 16040943791) (lf 122605478903828) (lf 16040943791) (lf 16040943791))) (node (node (lf 81000834017453136196747268) (lf 107213658325008) (lf 9002920916466635718676) (lf 81000834017453136196747268)) (node (lf 26941189365777) (lf 113254932512784) (lf 26941189365777) (lf 26941189365777)) (node (lf 9076798001593970114710) (lf 9298275998224501112872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077753) (lf 14966882372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 927848736091652124) (lf 1062960569982205988) (lf 5838921751)) (node (lf 16711622825) (lf 85767007469592) (lf 16711622825) (lf 16711622825)) (node (lf 778331) (lf 819750794793762862) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 882780298319003656) (lf 2023647) (lf 2023647))) (node (node (lf 778263) (lf 123156241842220) (lf 990900775847247920) (lf 778263)) (node (lf 118211393151111) (lf 1008922871206674456) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577798375) (lf 8265105225299742343240) (lf 16577798375) (lf 16577798375)) (node (lf 3391789) (lf 9003074032256896827400) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13745036271623) (lf 3440993) (lf 8707854071681992327180) (lf 13745036271623)) (node (lf 101716168335497) (lf 1135030262339436640) (lf 134156257230956) (lf 101716168335497)) (node (lf 133605361377491) (lf 981877083783659560) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 1062972117538930708) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 116561319460880) (lf 909818389160312868) (lf 13892968591)) (node (lf 3825623077) (lf 837769590141796368) (lf 3825623077) (lf 3825623077)) (node (lf 138003407855819) (lf 954863182198259756) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615723) (lf 1062972121162809418) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378259) (lf 878301994170105896) (lf 990883183661023270) (lf 1946378259)) (node (lf 1532061) (lf 1134999473395925016) (lf 1532061) (lf 1532061)) (node (lf 876645) (lf 927837185985052718) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 8117333079141820743688) (lf 3211529) (lf 3211529))) (node (node (lf 2214830097) (lf 1116999921649516590) (lf 1062977062656868400) (lf 2214830097)) (node (lf 15638012101) (lf 8264898035527627112476) (lf 15638012101) (lf 15638012101)) (node (lf 13282196222757233557544) (lf 981902372551442508) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3408183) (lf 765688905285795852) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 93467883945996) (lf 1335429)) (node (lf 1368103) (lf 1116994973108994106) (lf 127555697705016) (lf 1368103)) (node (lf 1053962173196812426) (lf 8264925057125391384604) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726091) (lf 9298167936022699835476) (lf 15906726091) (lf 15906726091))) (node (node (lf 109962438189188) (lf 3277173) (lf 93468420816916) (lf 109962438189188)) (node (lf 8633913991695749628042) (lf 819740897712504848) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308438262509764628) (lf 8043618178033072422952) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104933028069) (lf 882798991828877354) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 102265520603160) (lf 127550328537124) (lf 12013707411)) (node (lf 101717107957927) (lf 1117002666804314128) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555767837) (lf 113254932774956) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020088513050675347548) (lf 6272523563778688778248) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10478164982626875818004) (lf 1135014319756378152) (lf 7453367404769078444074) (lf 10478164982626875818004)) (node (lf 46734412161093) (lf 1116988373152940056) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 954863182198439990) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 9002812823478508863496) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 97865930522636) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 116553870311459) (lf 8707854102468317904964) (lf 8486322024707362447522)) (node (lf 1695823) (lf 954848888547278876) (lf 1695823) (lf 1695823)) (node (lf 110016824868412175078228012) (lf 1099000913752653832) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7453250302387237781643) (lf 3383707) (lf 8560090972305744085012) (lf 7453250302387237781643)) (node (lf 91277957943850287122169894) (lf 927833887449874448) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098999269653250196) (lf 1116985074618302504) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130803) (lf 11946156082) (lf 16712130803) (lf 16712130803))) (node (node (lf 5704491029) (lf 85764860043292) (lf 909834881834975268) (lf 5704491029)) (node (lf 3825655833) (lf 1135023662652096528) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218709) (lf 1135023662652096556) (lf 139103322218709) (lf 139103322218709)) (node (lf 1056863) (lf 6789068426640514777096) (lf 1056863) (lf 1056863))) (node (node (lf 121506572181645) (lf 13086851116) (lf 990893079265738800) (lf 121506572181645)) (node (lf 1630279) (lf 113254932774936) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1135017065582264392) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 9002920909869565952008) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 7748542315054057996300) (lf 4764803079)) (node (lf 26940786647049) (lf 1117009268907638868) (lf 134153975529546) (lf 26940786647049)) (node (lf 50033618231379) (lf 9150566931048665137180) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040960233) (lf 122605479002132) (lf 16040960233) (lf 16040960233))) (node (node (lf 9463480452) (lf 13086588944) (lf 127553281785876) (lf 9463480452)) (node (lf 1369121227842879504) (lf 123151745122320) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 51133398212635) (lf 95662612267052) (lf 51133398212635) (lf 51133398212635)) (node (lf 13872528070710125199416) (lf 1062972120760156228) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429642887) (lf 981891931620196380) (lf 15570108452) (lf 14429642887)) (node (lf 11585104751532957909034) (lf 92361929850904) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1827035) (lf 9297978763947629002798) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 1044909887320260616) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319063) (lf 136352529055788) (lf 990902974870536240) (lf 1319063)) (node (lf 8486466154191170060422) (lf 1117012562409111576) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 9298167929425630068808) (lf 16040911015) (lf 16040911015)) (node (lf 3440943) (lf 6567707499954620760076) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13745036271621) (lf 3539297) (lf 765693303332306964) (lf 13745036271621)) (node (lf 101166412513416) (lf 92361661284368) (lf 101166412513416) (lf 101166412513416)) (node (lf 8929188018558074372242) (lf 6862972514117985091624) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315699) (lf 6375735332) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175837705) (lf 123156241842192) (lf 1062940778772611108) (lf 26939175837705)) (node (lf 7852154917) (lf 1008906378532012048) (lf 7852154917) (lf 7852154917)) (node (lf 9224371956933029675162) (lf 1116992771199516716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 1004423677276291154) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 900812295390167080) (lf 8560118003799113007142) (lf 3959644179)) (node (lf 16912957596) (lf 109955994976280) (lf 16912957596) (lf 16912957596)) (node (lf 942187) (lf 7822347324439237607470) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 882780298319101960) (lf 3244301) (lf 3244301))) (node (node (lf 6509830161) (lf 900827140072210486) (lf 107764085456946) (lf 6509830161)) (node (lf 1044945627757707400) (lf 819740897712635932) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915977) (lf 1117012562409111628) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359035) (lf 882782497342259212) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 9002776796880513089548) (lf 1335431)) (node (lf 56628540203047) (lf 109964249628744) (lf 8117459212916736180292) (lf 56628540203047)) (node (lf 42336231399437) (lf 7822239228152575868956) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 9298167939321234718810) (lf 16846250187) (lf 16846250187))) (node (node (lf 2885902347) (lf 3424633) (lf 801722100888240148) (lf 2885902347)) (node (lf 24741897609229) (lf 954848888546885648) (lf 24741897609229) (lf 24741897609229)) (node (lf 134704470319301) (lf 7600959370658021179432) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513108) (lf 1062972119015325738) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12013756563) (lf 13086851096) (lf 882803388063301668) (lf 12013756563)) (node (lf 135802102669479) (lf 117653516156944) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556749) (lf 123151745384492) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980599029) (lf 7305541231908302716936) (lf 16980599029) (lf 16980599029))) (node (node (lf 86322065875085) (lf 107214061027372) (lf 108863060230186) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 954863182198259736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 8265123229802647207990) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 7453367386077380771848) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 101164465455116) (lf 2483200005)) (node (lf 1384489) (lf 123158389325900) (lf 111063962566726) (lf 1384489)) (node (lf 13893198023) (lf 1116978477548535836) (lf 13893198023) (lf 13893198023)) (node (lf 138554371817700) (lf 1004396184787566604) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 42333143965709) (lf 10939293712) (lf 9002893894868871446548) (lf 42333143965709)) (node (lf 131403384971431) (lf 1008898681950502928) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 8265096200508301541416) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 12348809272) (lf 16577880279) (lf 16577880279))) (node (node (lf 954848892909928580) (lf 783715955829489692) (lf 1062957271447273508) (lf 954848892909928580)) (node (lf 66524279136281) (lf 1135026961187029008) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520916) (lf 1008926169741606956) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1007711) (lf 8117233999950018412552) (lf 1007711) (lf 1007711))) (node (node (lf 270363) (lf 116559171977260) (lf 909834881834975280) (lf 270363)) (node (lf 98531217821735768226848834) (lf 123151745384472) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547845) (lf 8265069196502723313736) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 127552476479496) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208302727) (lf 3473755) (lf 9002920912068589207564) (lf 11208302727)) (node (lf 57727112224777) (lf 1135024766928781398) (lf 120960372670546) (lf 57727112224777)) (node (lf 102158438002440724053245970) (lf 783718697226567720) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 15973843176) (lf 891794096455729172) (lf 15973843176) (lf 15973843176))) (node (node (lf 1171471) (lf 107214866432016) (lf 9003056024455457079316) (lf 1171471)) (node (lf 7717969971) (lf 837765192095219728) (lf 7717969971) (lf 7717969971)) (node (lf 104576584825608357357961242) (lf 981880382318559276) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905641238713) (lf 14966898758) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31337759285257) (lf 1134996726765027356) (lf 1098999263142838308) (lf 31337759285257)) (node (lf 12550824107) (lf 900812289282998296) (lf 12550824107) (lf 12550824107)) (node (lf 1585337444088922204) (lf 8264979110216524578862) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3219847) (lf 6567788562548890320904) (lf 3219847) (lf 3219847))) (node (node (lf 1269903) (lf 819750800632234030) (lf 990907372917112880) (lf 1269903)) (node (lf 40136939708425) (lf 756690502258327580) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 981897974504865868) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211569) (lf 7453151215494289850380) (lf 3211569) (lf 3211569)))) (node (node (node (lf 40134926016521) (lf 3342691) (lf 891794094777729044) (lf 40134926016521)) (node (lf 1044936279962468488) (lf 102258473893904) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 51132995625029) (lf 7822203205952626606120) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867123) (lf 111057050353700) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035244958226898321416) (lf 138549404860432) (lf 882798990016725028) (lf 10035244958226898321416)) (node (lf 7852204053) (lf 102259682131984) (lf 7852204053) (lf 7852204053)) (node (lf 53332555817045) (lf 954865381221548076) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315739) (lf 14764728412) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 92369916100648) (lf 108862791794726) (lf 10537361547)) (node (lf 1515681) (lf 117653515894808) (lf 1515681) (lf 1515681)) (node (lf 1892581) (lf 8043735274921919152174) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 9127198728) (lf 3408145) (lf 3408145))) (node (node (lf 1335331) (lf 1116999922186387510) (lf 8117459203021131530290) (lf 1335331)) (node (lf 43435877294091) (lf 927827290380140572) (lf 43435877294091) (lf 43435877294091)) (node (lf 136904835899593) (lf 1135043453861691468) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506491) (lf 990868890009763852) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 7231871351402665394188) (lf 286725)) (node (lf 1368227) (lf 927843788759089210) (lf 9003056040948131495986) (lf 1368227)) (node (lf 99740291233316286277107722) (lf 1116978477548273692) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 9150634525732254580904) (lf 8265123242996786741326) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 110512261111943) (lf 3178861) (lf 1062930883167944724) (lf 110512261111943)) (node (lf 90068884478223274941366282) (lf 119852807421968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158293) (lf 7379517376979811090472) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121131093) (lf 1826852) (lf 8121131093) (lf 8121131093))) (node (node (lf 1812111379) (lf 10939105304) (lf 1098971775351734308) (lf 1812111379)) (node (lf 1499191) (lf 1116994970222805008) (lf 1499191) (lf 1499191)) (node (lf 68725718605909) (lf 927851479636181036) (lf 68725718605909) (lf 68725718605909)) (node (lf 9298289549712696230074) (lf 15839518828) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111115) (lf 954870334661230632) (lf 11408900138) (lf 14698111115)) (node (lf 614467) (lf 819750793317302296) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 9298140893534214635566) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 6789203534629336137736) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335443) (lf 3375437) (lf 9395634188) (lf 1335443)) (node (lf 127005338443943) (lf 981894683016511560) (lf 9002920942854914785348) (lf 127005338443943)) (node (lf 51132458639373) (lf 7822320292945868685340) (lf 51132458639373) (lf 51132458639373)) (node (lf 68726792478765) (lf 945830694914506760) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11476770955) (lf 3375485) (lf 990873288056373268) (lf 11476770955)) (node (lf 59926672416781) (lf 1134992876326060048) (lf 59926672416781) (lf 59926672416781)) (node (lf 134705007206549) (lf 9150485872852442087464) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461982748884) (lf 115455096930352) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1677893651) (lf 123156241842200) (lf 1062947375842476068) (lf 1677893651)) (node (lf 828762948696850582) (lf 963883575726948368) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 105180088500219139439820828) (lf 981897974504865836) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980549869) (lf 8707493781512778776584) (lf 16980549869) (lf 16980549869))) (node (node (lf 88521223348365) (lf 109955994976291) (lf 882803388063301680) (lf 88521223348365)) (node (lf 125907571875973) (lf 1116994970222805016) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852630117) (lf 1008908577555447866) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 8707745983091911983112) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 8117450174931155845132) (lf 13221568645)) (node (lf 31339370061863) (lf 1008919577168183374) (lf 134153707094086) (lf 31339370061863)) (node (lf 8781650092016033906830) (lf 8043735265026314502172) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958095) (lf 14966423564) (lf 1958095) (lf 1958095))) (node (node (lf 80999653353768227677749252) (lf 89620666875920) (lf 7748542319452104507412) (lf 80999653353768227677749252)) (node (lf 130853629149326) (lf 102258474057744) (lf 130853629149326) (lf 130853629149326)) (node (lf 999917328870719638) (lf 9298140890235679752232) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 1004413780731969604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1237015) (lf 89620667269148) (lf 1098987168514752548) (lf 1237015)) (node (lf 12416639145) (lf 85764859985944) (lf 12416639145) (lf 12416639145)) (node (lf 1135030266232471708) (lf 1135043453861691436) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056431) (lf 74770012209160) (lf 2056431) (lf 2056431))) (node (node (lf 221199) (lf 119857706909740) (lf 1062957271447273520) (lf 221199)) (node (lf 118211393167559) (lf 1135020364117164056) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986798663) (lf 9150539933640156676168) (lf 7986798663) (lf 7986798663)) (node (lf 3195179) (lf 9003001974662858768392) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 129751768203276) (lf 13355901063)) (node (lf 89462576903014139050622984) (lf 1135026965952036954) (lf 129757136912476) (lf 89462576903014139050622984)) (node (lf 118211795902611) (lf 927833887449907240) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 9932890132) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 13086851088) (lf 828753594659684388) (lf 13892706443)) (node (lf 1089971177395601554) (lf 1008901980485435408) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439131) (lf 900819985864507436) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905574121656) (lf 990902975072010314) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10330428900450345598984) (lf 107213658357800) (lf 882796790993518630) (lf 10330428900450345598984)) (node (lf 16845856923) (lf 981877083783626776) (lf 16845856923) (lf 16845856923)) (node (lf 15101304993) (lf 7896107279136445759534) (lf 15101304993) (lf 15101304993)) (node (lf 3318163) (lf 9002758780282980319240) (lf 3318163) (lf 3318163))) (node (node (lf 999887088542466190) (lf 981891932828155950) (lf 1044956066809086000) (lf 999887088542466190)) (node (lf 13490512069) (lf 7822176177757792567324) (lf 13490512069) (lf 13490512069)) (node (lf 13282128667113555558440) (lf 1008922871206674508) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391797) (lf 8707529812508821061644) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 6789167508031340363788) (lf 1106053)) (node (lf 3020201989) (lf 981886984287633466) (lf 111063023042616) (lf 3020201989)) (node (lf 1053962173398212802) (lf 783712102170083356) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 9150566961834990714964) (lf 7181262891) (lf 7181262891))) (node (node (lf 900812293645844612) (lf 3342701) (lf 6567806583544469602324) (lf 900812293645844612)) (node (lf 1053944579064422562) (lf 756690501989793808) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135043605) (lf 8264961092519480180776) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028083) (lf 882796792805621798) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570453523) (lf 95668450738200) (lf 108856349163556) (lf 5570453523)) (node (lf 93696104730989123407855638) (lf 954873077803057168) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 1008916274136809516) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227619436) (lf 1099000919389798492) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 51129237020685) (lf 1008913530189774888) (lf 97867943788586) (lf 51129237020685)) (node (lf 1663171) (lf 927837185984806936) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 900819986133090358) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 8117369107938839773192) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3359055) (lf 1098955282677366796) (lf 872488965)) (node (lf 127005875364007) (lf 1117002671837872200) (lf 129755526299716) (lf 127005875364007)) (node (lf 12249052438445024641036) (lf 9150485866255372320796) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13429788191944845590572) (lf 990866691188293640) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476885643) (lf 3506557) (lf 7231925398996240449556) (lf 11476885643)) (node (lf 1433647) (lf 837761893560287248) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 963862685006004264) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8121147479) (lf 1004410480989077554) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677893637) (lf 138551552344088) (lf 1044936275599491108) (lf 1677893637)) (node (lf 1107986125593821334) (lf 981901273039798288) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053766869) (lf 963886874261880876) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056891) (lf 6272559592575707807752) (lf 1056891) (lf 1056891))) (node (node (lf 121506840682637) (lf 5100634147) (lf 1098976173398310960) (lf 121506840682637)) (node (lf 1026930679425286276) (lf 1008916274136809496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852564517) (lf 981894675969966152) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 111059801817096) (lf 3195173) (lf 3195173)))) (node (node (node (lf 882786900221427845) (lf 3408215) (lf 108861046964236) (lf 882786900221427845)) (node (lf 57728185999399) (lf 1135020368882270286) (lf 9002956974950468698186) (lf 57728185999399)) (node (lf 1843401) (lf 8043744272225569259548) (lf 1843401) (lf 1843401)) (node (lf 16040911055) (lf 747678908379611156) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017453136398098436) (lf 2953076752) (lf 115458653700116) (lf 81000834017453136398098436)) (node (lf 26941189333009) (lf 116553870049296) (lf 26941189333009) (lf 26941189333009)) (node (lf 1794139) (lf 819750793317302316) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515448) (lf 990899676537126980) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159251) (lf 954870333855924252) (lf 1098989367538040868) (lf 12282159251)) (node (lf 136351858475176) (lf 954848888546885656) (lf 136351858475176) (lf 136351858475176)) (node (lf 778327) (lf 7822239238048180518958) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 891787497707962376) (lf 1958111) (lf 1958111))) (node (node (lf 778255) (lf 123151745310764) (lf 1062958370958917680) (lf 778255)) (node (lf 8486466157489772093634) (lf 1117009263874179096) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257863) (lf 8265123239698251857992) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 666609713080860684) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541129293831) (lf 3473761) (lf 9003001976861882023948) (lf 22541129293831)) (node (lf 128105521160359) (lf 1135030264486920288) (lf 9003074078436385194076) (lf 128105521160359)) (node (lf 133605361344659) (lf 1008898681950535720) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880275) (lf 1099000914557960212) (lf 16577880275) (lf 16577880275))) (node (node (lf 927837190347636870) (lf 117660831105040) (lf 11140382756) (lf 927837190347636870)) (node (lf 3825623061) (lf 900819985864507408) (lf 3825623061) (lf 3825623061)) (node (lf 138003407790235) (lf 963870381587218476) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615707) (lf 14093639762) (lf 8389615707) (lf 8389615707))) (node (node (lf 1946378251) (lf 837761900606865448) (lf 1044926379994775590) (lf 1946378251)) (node (lf 2072763) (lf 95660598984728) (lf 2072763) (lf 2072763)) (node (lf 942181) (lf 954858784151928878) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 9002776794681489833992) (lf 3293449) (lf 3293449))) (node (node (lf 6509830173) (lf 1135002774548742190) (lf 1099005860212703280) (lf 6509830173)) (node (lf 13490495625) (lf 9150341751067296202780) (lf 13490495625) (lf 13490495625)) (node (lf 16712016103) (lf 1008923970718318668) (lf 16712016103) (lf 16712016103)) (node (lf 3424567) (lf 76969035464716) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 8117333081340843999244) (lf 1597573)) (node (lf 30239724216359) (lf 1135009371618508858) (lf 129754720993336) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 9150368772665060474908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 9298276022413756923988) (lf 15906726059) (lf 15906726059))) (node (node (lf 1138699) (lf 3252619) (lf 8117333085738890510356) (lf 1138699)) (node (lf 26941055131685) (lf 900805692213133328) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510330785989) (lf 8264979106917989695528) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028053) (lf 1004410480452206634) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161191059) (lf 107214866432024) (lf 129749620228132) (lf 14161191059)) (node (lf 101717107957911) (lf 1135017065582231568) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057741) (lf 116553870311468) (lf 68725987057741) (lf 68725987057741)) (node (lf 14020102025498824900700) (lf 630578717843881992) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10478164982626875817996) (lf 95660598984739) (lf 107763548586026) (lf 10478164982626875817996)) (node (lf 42336097181701) (lf 1135002771930857496) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990819) (lf 1008906378532192310) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 101164197019656) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 8117369110137863028748) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 116561319460940) (lf 9003002007648207601732) (lf 8486285992611741450374)) (node (lf 61028197556295) (lf 963856087936237596) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429788191944442740780) (lf 1004384090159480844) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 24740957888523) (lf 3408255) (lf 8707664924895688933396) (lf 24740957888523)) (node (lf 91277957943850287122169870) (lf 954855485616750608) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761367) (lf 1134999473396219944) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 14966734898) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 89620667007004) (lf 13153894436) (lf 117108525670547)) (node (lf 8120639543) (lf 1008923970718318608) (lf 8120639543) (lf 8120639543)) (node (lf 123709890928797) (lf 1008923970718318636) (lf 123709890928797) (lf 123709890928797)) (node (lf 1056831) (lf 7231790284410349322248) (lf 1056831) (lf 1056831))) (node (node (lf 14832345237) (lf 113260637044780) (lf 1044936275599491120) (lf 14832345237)) (node (lf 47834058006599) (lf 116553870311448) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 7822347338732888768584) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 115457848393736) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3539287) (lf 111060070252556) (lf 4765048839)) (node (lf 57727649128485) (lf 1135023667417153620) (lf 8707854105766852788298) (lf 57727649128485)) (node (lf 50033618214931) (lf 9298140883638609985564) (lf 50033618214931) (lf 50033618214931)) (node (lf 1958125) (lf 801722103908155412) (lf 1958125) (lf 1958125))) (node (node (lf 10470137994) (lf 100066497314832) (lf 129752305074196) (lf 10470137994)) (node (lf 1369121227708629008) (lf 136347495268368) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 67626072629275) (lf 927837185984806956) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775554793) (lf 1099000917779185732) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429905047) (lf 1008895937198424092) (lf 15838576676) (lf 14429905047)) (node (lf 11585104751532957909018) (lf 783718697226534936) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827031) (lf 7379535394676855488558) (lf 1827031) (lf 1827031)) (node (lf 8658034785) (lf 1062924286098178056) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319055) (lf 138546786959395) (lf 1062960569982206000) (lf 1319055)) (node (lf 8486466157489704943750) (lf 1135026961187029016) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 9298276015816687157320) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 6789068428839538032652) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133852209157) (lf 3162467) (lf 81367081975828) (lf 40133852209157)) (node (lf 127555698237606) (lf 2952986640) (lf 127555698237606) (lf 127555698237606)) (node (lf 8929206032956583854226) (lf 7379481348182792060968) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16309182643) (lf 122607492284452) (lf 16309182643) (lf 16309182643))) (node (node (lf 26940249612301) (lf 123158389325840) (lf 93461709930532) (lf 26940249612301)) (node (lf 7852154901) (lf 1116992771199516688) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956933029609626) (lf 1135007169977434156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 1044950569250971730) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 900812289283219496) (lf 7453367402570055188518) (lf 6107389979)) (node (lf 516155) (lf 5100634136) (lf 516155) (lf 516155)) (node (lf 942147) (lf 9150512897748741242926) (lf 942147) (lf 942147)) (node (lf 3293453) (lf 891787497708060680) (lf 3293453) (lf 3293453))) (node (node (lf 1319069) (lf 927848737836482614) (lf 8117450195821876772914) (lf 1319069)) (node (lf 1663051) (lf 837755296490553372) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 1135026961187029068) (lf 16712016101) (lf 16712016101)) (node (lf 3391803) (lf 891789696731217932) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1597575) (lf 3162443) (lf 801717702841729036) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 927851487487967304) (lf 111063828348996) (lf 88859811084653856798556166)) (node (lf 59929625469003) (lf 7379535384781250838556) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250155) (lf 666607518017028104) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033385995) (lf 3449251) (lf 882786895388868628) (lf 5033385995)) (node (lf 59926403964965) (lf 963856087935844368) (lf 59926403964965) (lf 59926403964965)) (node (lf 117112149942421) (lf 7822320299542938452008) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135043461982863588) (lf 107758515421232) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 113262784528408) (lf 891810587452260388) (lf 14161240211)) (node (lf 135802102669463) (lf 119852807847952) (lf 135802102669463) (lf 135802102669463)) (node (lf 51132995575837) (lf 136347495530540) (lf 51132995575837) (lf 51132995575837)) (node (lf 139105067180253) (lf 7453115184498247565320) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361557) (lf 100066497314860) (lf 129753781469226) (lf 10537361557)) (node (lf 97926681115941660810297348) (lf 1116992771199516696) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 900822185156345914) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 7748515291257270468616) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 9002839847275296391180) (lf 4630683653)) (node (lf 26940786663461) (lf 136352529055820) (lf 115462009143366) (lf 26940786663461)) (node (lf 16040714443) (lf 1134992876326453276) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 1004400582834143244) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 10939293740) (lf 7453376399873705295892) (lf 42334217707533)) (node (lf 131403384971407) (lf 1116985074618007568) (lf 131403384971407) (lf 131403384971407)) (node (lf 118211661586583) (lf 9150539916047970631720) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 14966784056) (lf 16577880247) (lf 16577880247))) (node (node (lf 116558702747794) (lf 878301993364799516) (lf 1098986069003108388) (lf 116558702747794)) (node (lf 3825541145) (lf 1117015860944044048) (lf 3825541145) (lf 3825541145)) (node (lf 1008927827197329564) (lf 1117012562409111596) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 974959) (lf 8707529810309797806088) (lf 974959) (lf 974959))) (node (node (lf 270359) (lf 116553870237740) (lf 945863679390810160) (lf 270359)) (node (lf 98530627489893313900199942) (lf 136347495530520) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008067021611204) (lf 9150512912042392404040) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3375401) (lf 129751499767816) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 115458116829196) (lf 13355786375)) (node (lf 31339370061833) (lf 1008926174237950042) (lf 129756465823826) (lf 31339370061833)) (node (lf 102158438020455122562727954) (lf 819747494782402600) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1990771) (lf 909808494965243924) (lf 1990771) (lf 1990771))) (node (node (lf 3154255887) (lf 109962102112272) (lf 9003074038853966594068) (lf 3154255887)) (node (lf 7718002739) (lf 900815587817930768) (lf 7718002739) (lf 7718002739)) (node (lf 104576584825608357357895706) (lf 1008901980485435436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905708437736) (lf 945866978798223434) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 84626873552489231146975240) (lf 1135014318951071772) (lf 1062977062656868388) (lf 84626873552489231146975240)) (node (lf 12550824091) (lf 92364077334552) (lf 12550824091) (lf 12550824091)) (node (lf 1585320401457348640) (lf 9150422825756193669166) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227907) (lf 7231871349203642138632) (lf 3227907) (lf 3227907))) (node (node (lf 1826971) (lf 837765199141748782) (lf 14764703792) (lf 1826971)) (node (lf 57729259986953) (lf 6420223628153316507676) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1008919572671742028) (lf 1908841) (lf 1908841)) (node (lf 3244337) (lf 7748299120674179547148) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134926082057) (lf 3178857) (lf 909808493555646484) (lf 40134926082057)) (node (lf 127555698237576) (lf 109955994812432) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327672045651) (lf 8043564134837543878696) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389566579) (lf 122609103093796) (lf 8389566579) (lf 8389566579))) (node (node (lf 10035244966473436872716) (lf 138551552344080) (lf 891806189405683748) (lf 10035244966473436872716)) (node (lf 7852040213) (lf 927843783054671888) (lf 7852040213) (lf 7852040213)) (node (lf 53332555817037) (lf 1008908577555300396) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315707) (lf 14967079004) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 92364077555752) (lf 127554489745446) (lf 12550643867)) (node (lf 1507488) (lf 119852807585816) (lf 1507488) (lf 1507488)) (node (lf 1925349) (lf 8265096203806836424750) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 990866690986606600) (lf 3440913) (lf 3440913))) (node (node (lf 303139) (lf 1135014320695902262) (lf 9002902918560800620594) (lf 303139)) (node (lf 50033081278475) (lf 954848888547016732) (lf 50033081278475) (lf 50033081278475)) (node (lf 16712016073) (lf 7896161339924160348238) (lf 16712016073) (lf 16712016073)) (node (lf 3350935) (lf 1044912086343516172) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p37286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15fc2dd912d242e0914109829f05ea4c3c8c94881a25a014402f920d0f5a1d6c3db805d22e608042e18245043e22048c982b12365220602f920d0b8601748b987ad0eb61edc0288201048a087c15785850afe0a4240fc2e723e51d762ce85b9242e44b4984929d261a1ebc40f875d0ae2220498585e6a61b44b42de920b00821674988930ca5d74bac3e25311a25a16e490b92ff854a46ca94ed309225a16f490583830b72485c2ce85850b0615fc2be83d907b60f8497f920d1f2e42e402f83d3086a10f4907841b253a464c179930f85260d748f9529d8c16028414f929ca61344b42de920b00820e0c2dc92170b3a4c24987839d03570f640d5530fa25a16e490b92db0b7a482c020859d10161d9c3d9930da4f24c2e12b91b2a613106c2149307a41e02a481e481f8f661d9c405912d0b7a482c02083830b3a207c85c92ff073a10942149213207a06d4982c04901a54c0e2099301886a10f490685c300aa0f0297fc5bd241616d490a83d907b60f849068f9700be4bee022808c903f1ecc3b3880b0f5a1d6c40f912d0b7a482c02083830b6a48542ce85830afa4bec907841b073a0f641ed83e1241a3e5c02f83d3086a101404d903d25fb010c04652fb8b7a482c2c1857f25fa4bec20a52fda25a16f49058041070616d490a859d0b0615f41cf83d907b60f849068f97087a017c1e952fb890a122c97cd21309c6484297bc5b7242a16742c285830b0215f475f82ff24f242e411e825d048a013408a8f9722e60ba4173805d064208dc1af802b01ca079c0d4813aa5eb44b41548625007248640ff859d0b0a16041c18393085216fc97a82ff23e642e408a82e906a20d748c980990c1a0a243e2875b1006221c1d0868b0c694bd62da912d05ea4862977c6c502ae0caa973c5850b024b3e1ae82e8835706ac90780b30152464c81e92cf25bf0a7489652cf8356483c977880b0ece1ecc40387610eea02a481e92cf0b3a025c96f80c883574b3c1c1859d0afa025c01280190356200c403875b0ec2207c43b888925ce48542d985b5225a485c90c81ff25b6182c31a84050cfe10d42bd83d307724832973d2cf0356200c3ad881f070615f404b802500320f6c90683d3086a10143079193014e40f489692e7054646ca973c60f2326029c81e88070ec21dd42ce809725ce0322967c03525e906ae1c1859d0afa025c0128019035648642dc85b5242e4854896860b07b64b6c90683d3086a4a720d5c3830b3a0e8423d92cf0912120c85c9213242206ac97b920c835700942c0802108ee061c23a857d0032004475f83d3097e039c0f381ab02854bde1ee92f5a5a63e5a977c3830b3a16040128021015240f401d83a108f64bbc90683db242a16d490c84890906484c979d21125e3138c23b52ef8afa009400c92e0a5db207c975c8a310054b9e40587670f664b9c89652e98c1618c2973c019002249e411e808f25cb3e5c07a91b2a5bf02a481e803b0166464c10192df042644b2971c3db241a4b8621e83d2a5bf0064008823d00fa023c7cb52dd8b02008c01085bd243244b417a82e923e54a76318929d08094b6e14f82a92326029c81e52c78b76485c8968097004a004496390b925b640f421182a9075a16ec90b860b070e16f490c859d094a127c90992110e16134495a929d080d4b6e89692c7217216ec90b860b070e07fc2db92150b3a025c0128011014e4b4c8c98f97075a0a7c019825d094a127c109921324221eb420f84d10eb6207c20352c78b7a4b1a96cc81f11461eb296bc02500220eba96ac03b04060a742d88212a5a70064008808ca5a30e0c96790b9004200441cc839d091200ec909903d036a04f2967c5ad007e123c1d052cd8caa1d42965c6750e0a0ba2964c6c502ae1322963c2ff24314b1636b8750a587012c1d752c182961abc95fc1670da64af63c7887311414aee0eb81d505921d2c19652b98c920b2231bc37902921ac418886d30fd622d444c41458df213d209fc145002604fa04ac0a701a1024e04a800f0125044e1c781128c671744137831b00ca08e22b6c6370ada18ca95bc11102754ad6305841f0c69044e31080b308250446089811103cd001e14d8006a567130c36352b18ca60b2293ec5590ca6111a3dec20b24f91da63b487bc902f219c40b52af8366036a956c8a3103d4aae3ad880ea553203c451887e9057224c415529787164a5a953c8a30f89001e00380030c1a0a1a420c41f23851d8e3b18840a54b170c1e052a38eba220294dc5b7253520463ae8810a543208444b883ea53f18d494ec81f1146221a3e3c7c7043d1ee645287b8a5370e2c1f683aea53316d42db913ea52f16f425483b28f8f1ee445287c6a52b1f3c449879aa527228c3db529190de1e064498780a51f05440aa802aa51b054c0a7802aa5171be40c084f4886318ac05f8430a51301a411c52878fea22d445346a7822a0b9a07cc0bb01f11a8635385810d41462e80d900b0552462a80dc2a505460a5c80d50f79fde445c15090f6a50b081c15d828ca507455c88882a71ff54a068b19119054e400a93fc2a9054a40ba93ec1150cda0b9a93dc17d030210527d5c3db07c23eaa93cc1ff042549de030806503cd49d602583b2a4e749cc93a802f00663f3a93ad2731e5600e47885273806200dc01e8f12a4e349c4833842724cd49c6214842520c5) (ReplayFast.packedGroup 6 0x2a420a52198dfa11a427a487190e621c2444c6f302ee0d5a40fc703101f190c3a847b78aa614dc2b447758aaa1c143a8476d809a0eba3b0c1fb06fd1d7633b812105cd1d6e2e48057078519f604187af114a1db22f0c3f3011d15ce024813a800f001c90a85b7241616d42d9921725ea40f4896921905fe0bd485c91f3042704543b340078b3a16142c0875d2432001c7cb87750ae6483c1c3912d03fe097410991730b8a014c2f0920b07c24b443ad87b704420c1c17f82f521721a9c8f945e18b76485c2f085bb242e001c7cb821322e6014c2e2912d04ba07fc3ba85850afe0a7c96d9193253a0a443d682af0eb61edc10f45e1800e3e5c109917300a61714896825d03fe1d743ba8573241e48642ce85850b0249e43d6875b0f6e21dc1109319060e198c98b881e8427001c7cb912d04ba1dd42ce82130b76485c97f92790f621d8444487ad0eb621dc2b9920f0c1607fc2ef875d0dce486413f8c710c5e1a0433e8c6926320e8c2f08c628427001c7cb912d04ba1d7490c85850b02482c10982ff05ea42e48f9811505d20d748c992d5207a1d9e02481b30275084e0038f9724160f843ae87750ae6483c1c392190b3a1ecc3b3880b073a0e7c20e841908f6123c407903d242642e40348049036a084c09e480f800e3e5c90583e1225a09743ba8573241e0e1c3ae92190b3a48342e192d10eb6203a968c80310fe0e7c34385e8901f001c7cb920d00aa170c2ef83f524160f843ae85bf225a09740ff86e70eea15cc9078387243216744078877254a18ec13f8c9b1952329c1fd867d0af54b1e37d87508eeb00cc89645738ae6160c2bf8775070a483421e84128eeb15cc0038f970eba48642ce85830afe1dd490585bb225a485c20992c7207a012c17f80d9036642e2963c25d055249e43d6875b101e4c0421e83df24191f1e44087b08f8b213445a87868eeb1d7490c8573000e3e5c1f0877510061d6c40785830afe4c0a3bac59d0b0615fc1cf848909064be420a4573800e3e5c3ae92190b3a0084054903d005e15cc905838307c21dd4968839f260e4bcc9094775800e3e5c054903d005e02cc8c992df0b3a202c3b387b3225a15de12e92788ae7001c7cb80a9207a00bc059919325be080c01080190eba48642ce85830afa16ec896921704ba183493c87ad0f621d6c3b08877111206ac909857324220e24330857b0b8648341f392e08ae7160c2c0849725e106ae385842b0c69001e3ae9219000e1f1c33191f30356482c2dd912d242e4b6c2b9920f015240f401c92f70f5a1d6c3e292dc8ae7001c0d592c7241506ae3ae92190f8e15dc003859d0ae6484c244930703560e64401880b0eb61d9c3e287b30eea40f4053919325ce4c5498547758f8e15dc3ae92190ae6484c244859d000e4c1c0d5839910061d6c3e292e30eea483c97380b3232515ce3ae92190f8e198490880070042160c2c09313241e02a497984e3207a11e401d84b70ae54c86403931f8ec2222431845738eba4864330921109c615dc2b9859d0b0615fc2078435087a48341ed839f077a4c769558802a627001c00892e3207a06e406d530ba63a44b2973c75d24321f1c33191f30af215d400380970042485c98585850b024b9a971c75d24321f1c33191f30af215dc2ba8573000e025c010859d0b0a160420e81ab0eea4b4490b88030eb61f14971919305424b9e144835105d14b8e01d92e68f8f001c98992170b76482c98f930724264b8c8c980a701661f1a983c42708324c1a971c59d2626485c98a912d23664b3c3d98767101616ec9058383000e008400c875d2432160c2be9321241e4bcc1cf83d925c54c862ce9313242e4c5489691b3259e1eb43ad88770b76482c1c181ff000e0064008860f0af6170c90683eb01194bce2c1858108f6120c979531fa626485c2dd920b225a4c54003875d243216740d592d110161d9c3d98775207a029c8c9931da3664b3e12b829724f11dd62ce875d2432001c2dd920b03564b4440387610eea44b498a80210b0a160498e920f263e464c17a92cf23e54c7e40587670f66200c3ad87c5225a07fc2dd920b012e00642c2857d25aa0a74307823d048a0a1c8b982af046d4c7604b8021002202cc8c9829d019a0bfc0c6813b21714c4e989912ca5a30e0c1cc847b25a14c6e2c1857d07d60f4a989c625000e1d742ef85bf26264b1e1f792c6a627177c312875d0b7e001c96d9219241e02a481e803925ba1f143ad87ad25ee0bd48f952dd800e483c05991930c1a177c312875d0b7e4b6c0ff809705120d4496e40078eba4864003931322594c661c3860b0af54c5e3308663242204848f953138b0a160c17f82f5217247cc022811500551f1e81e841d241d084e08287b30ece202c3d6875b10760e0c3ae92190b3a045408b91f32422198c241845d073e12dc2c1857d07b20f6c1ea920c800f084c2c2857f1d7e44b401c903d000e4c4c8c94007842644b402e9173048a4c5490b820100be48342e1805123660ac43e38006a62b16ec896804124154c4e149805b00b2003c986931186c6079a973c59d073a200c3ad88770af6198c97391f2a61f201c440c8971111084e440821322594c360d680d0a6170a6c8d9421380ba45cc100801b0eba48642ce85850b02091410982f523e60ba41ae9309a3260a5c8d9529d84021d7490c859d0b0a)) (q (ReplayFast.packedGroup 6 0xe8222ec38908b90efe1c283be87830e141e043c5870a0f1222cc38908b111861c4846088b70e2422d44db8a9a136a26fc54d09bd10e62a8843889b3153426c479790021e5a3f9c8010fe51e4640087908f0b20043c241d190e607423cec8730f3920de43988368fff21cc42f478390e61e0a3c7c8730f1d1f8e3ff87e28f6b1ffc3da47798ffe1de23b8c7ff0ee10036433800c8eef219c3bb484390ce210a41ac89310692076449881c8faf224c3eb47cf91261f3a424c89f10911fa644f87e890a3227c428481b913e206a43ec8ab1151216e455885a908f22ac4234829915620a23fbc8ab0fed1f9e45587e68f9b22ac3e647ab916a1eaa3b2c8b50ec9216645a8858909b22d4426482f916a20ba3fac8b50fe91fae45a87ea90f7224444a4865912221920bcc89702f1218e44b88629043225c41047df912e1f7a3eec8a50fb91ea645187a88eb3228c3ac483b914620ea3a1c8bb0e8521e645b874290ef22e43a147ab91661d0a2bdc8790af51ea643b857a8f4f21f42bd47a590f615ea0e8c7a903a11e863d381d08f2f1eac0e847938f4a07423b2c7a103a105e63c98178801b1d94006475f8ebe00323acc7590019158e0f7854b0ac621ac455879702e2065445486f10e2221a49d6c8b50fea0bdc1ab53ab809a12941d9435b86ee0d6a1a9c37706a50d5e1bb835686b30ddc1ac44e18a9a138226ec54d09b912e62a784b88977153c25d443b8aa210ea201c3870805101e1c3840688030e1c200445f8712117a9cac54b0ac115762a5855c8abf152c2af539187164e529c5c55527214dde1c59376828b15540a25355840e4d5293ac38b24e94d861049360a6bb0e449ae52f58bb64bd2997c60f265d4bc61c792f0a5e70e3c97952ff8cee4bfa94ec38f25391ede0fc87b6a637017c98d52cb84164b2a444c37711114b761c792dc8eb70e143ad476d87161db2961c38b258548662aa9218a51714cc94544478ab2111a146c20905190a461048290851f082414743b187160ec21d7c38b075d13c62aa84f0875b0e2c1d643b387160eca1d5c38b0755105e1c7841688230e3c208440f871e103a353c20b0d4d11c61c884708473081c11c4235840e08d211dc20704750a4e1048292a50b02ac94242e384160b8a173c20b05cd11e61c8847888e70e442394233840e08ca1eac38d07a913362ab84cc8997155c26544c98aae1322175c20b05d50b9610582e485d3082c174429584120a521ebc38d07ad0f4e1c683d2879f0e341e743d1871a0f42209c38f082510561c7841488ef0e4423b44c58aae1312263c557098d15a62a9856889f3155427c44f58aaa13d2279c55509e513de2aa84f6a4f70e3c93d535f871a4e2a9a9c39126a54d0e10493428b3316649af52c98aae4b223aec20b0eb94a6e025929a8c67081c3195297809a4a5a9d4c5b50d3d4e9e0b193a590da1e2e44f878a81f307b405d80f9038e06429d1c2330472175416353a1822e050a9cfc649058d4e760f287508f471e8c0e8539b807e0e7a9ccc5890d3d1f0644f87c090ab21cc42a47ef913e1fba9cbc6490cb94e562dd83b2a72718e431d859aa723061c0a2538f80ba01a41fa538d8ea20b040f3538b80d2176c1eb538981d20394015439f87060e7a9c3c58b003e08da9c2c5350ad14e0e9c18487090642ea9c1d0cf091e48a223ac39108e94e063ab851526de4dfe0f7937d90ea4dee0ca879f90021e7a9bcc1770de6115426e45658a9615929bbc04707614dd62e88606a6e71914321859aa6e321b444ec89f11394dbe2a581ef0a2a15829b6c05d008a022a9b5c41b08524172931d0db246e121493144758cee11d29b4c391071612c223ac12108e94d9e4c8892d00f223ea9b2cca7176201e458a5363901e4d442cd5361871e18842cd535f8b16007c11c47cb8ffe1f2a9aec11708ed4d6e00b801f01154d669a89354a6af454423e9136a6ab017411c53538aaa155c23853518bb217543a8534f8722045c23a534d872211d29a5c8830edf219c3b75349840e174411a534781be0ae29a2c57b04421da443e53438c4202cc14953418ea61a0c388533781321834063933726714cfe2d185e8a67b0b1499dc6510c9a166a1cdc38307354ce6101809905114bae1fa844307ad48b65858c2301763412836d06d245a0f7c90d524385424baa836c3e107ba490a82ccb51151602ec5c1504b866a0cdc5df5041a082412c823841b20d9412e82090590832412a82dc3e10b460e7a82cc41f2083416c82c842520814cde9538772a66b1d1437253338842107491a533180764caa997c20301420a22996c6a10cd612b2995c5a907414bae21485a90c1a0e0c101809900760a2497583a09017219c40553298b721c9c34f53278b0e162438353258afe160438352898bb64a22991c13503294c6695387aca62f4b7c3a85315871a15642ab83d6a6271b6c3a8530b81420a1a983c5290a5634d2981d3030b5e16ac91d5303a27a169c89f530184aa09248745167a21a090c8b352ff824211e2187c379061d4be601a839ca5ef0e3403180ed07ad4bd618a9288a5e702a420852f1830205f420847d1916a1f42973c54b0ac6064c971c86b25c322ac3cb52df8dee1bd42cd40db8a06346a06bc0d70022036a11bc207046d4b760548412a513081c94452db86920dfa96ac1c701fd4b460b984dea53b) (q (ReplayFast.packedGroup 6 0x1592429c0e110a6213441a886908761ccca82551582961d5ca89c1f32a23058c3c5886d0ac9543e0c4870509e9520e3aa9482817302e40b78196aa1b1bc41ab550b8d860cbaa84c7550a024e52a83c1f5288554160fa8564aa070d341bf550186da5022a0dc283283553fe28d8196a9fb052c35784b8a9f71fbc3fc48798fee21e28afc7b50f4d3f268f68fc904aa457aa7cc25922294d1e9a38716a9ef14046fa4f999f3253dc8978255236d53de131825d22153e667b98f9904ae3d2aa7ac6f126b153ce2b294eb0fe621d2a78d28f099553be28785091c2953b60f781730a064f0292bc33d24ad53ae19e81490d620c42a74c49909f1539ea728d410a063022a72c5010a36300a941d28329ca0aa41529026a9cb478c1519066a9c7055c26654e18dde4d62a6fc1f302cd537635786cea4af0524a64411fa0822294910842924ad046e08f811b03cd536e2358542a9b31bc49ee54d782965322a6ad25320ce107491754d38a2e146427f8c56a9a3118c26254cfa99e145c28d8b4ca99f2f0428c8b52a4e349c491554cd87de513aa65c5170a32144462654c98eae503e0f9940ea98f003ca62c01901b1530e1a3876082ff05fc0f3482d80f620b2a39c14d28e5530605394bf8c2e0a42a5ec7f506b152ee16880bb1fdd4c8e0b9850926454b560f687830f3a4b52a5bc0bd296d52e607094b783da52d6967929101fd52ce0a686b303a21fc4187422d81d208b416447a18f4203fa9fec1f527fa0402a58c46309914cae2a5814b26561592079c17106ee07b4079819101e203d4a57c7930f16057a079c7990f2a1e2c3b280f302bd5256a4a818305c552b62dc869ea957014c11054778ca651daa54c07b02cd52563ae949505c9529e30f8292a94b07141ac54a3832a07140af54a1825607ac0ca549f8dde1c4aa4ec16729371e3c3f853e7a7ce066aa4cc2f51f09525e9c2819a8ac71d542b152cb85d24b2c33b84f4a92b19d427a5493a6160232a48c439291f20d4437548d85b62222a45c51303e6520aa3fc14d28fd522618187e70f11521e08a82e2a90b055c2655483a72a52069a38710a8ff153c1bb86b305b61d0e18787f30e8535de07080df1aed4d663aa9358a8fb0b24112822d069d51ee9c482c8a8f30e441c784f2a8ef03b4164547583960402a39c6b3061d51c600d813aa1b71a2c09a90daa7774eec0c85415a82a20ca41cc797107151bea01815ea8db0d1c1bf546b8f3e065aa34c169280603eaa33c15f2776066a2b1c51b0ac551961bb87f50eca0d5c0a382d90655518e951857aa8c3088c16481e10659517e23192c8a76303b49d853f382524fcaa2ec3352821516e9518804a8b301ac10a85df04f9515e0259390a8ab0114985802aa8a74c2c0455451a68e4e52a27c047075951362eb83d4a87307bc096943926dd512e9708196a89304540a054478afe163c351544590b621aaa21c0e101fd510642688690ac905f60bd817d005550fe10a827c905b05240b347858f0a20b23d0c7810f4150f642d8830a8771594a1cd3a502d150de31a8779111d50d6814902308324092a19c41d238d50c635e8750a85f0fe4a16c641087119c63388750a857190415b5429a5461ebaa13c14906215096a128427084246f2a12d1c3083a4752a11c6c50ee9508640d83e2a83f1e04437855ea83b1d549ca541b82e21bc41ac54198c2e0a3a40ec81d10dd505e1418358a82b214425d541380f60402a08c1f500f6503e2b2940da74a059aa05c04b0759502616182c90c9a0a4aa03c72b280b07ec2b454038f161dfaa00c19725c221ac2af53ff8f6a20329fed2910ac94fee3e8877aa7f31bcc1fc84dea7ef038c21d53f58e0a13e29f9c16d03294fc627c84f708c6151a9f7c3b727db1acc0a684baa7d7160417353e98eba0daa9f3c7990f16058a9f2c8590f294f8e97087a28f3f1e7c45853e1832e4e1407f53df80ba08da9eec7550a2e18ac9ac52d5a5aa065a9edc5d1046d4f662dd83aaa7af052c0b353d5830213da9e9c5db07a94f4637784dea79f1c9c25a53cd8f8e18d29e5c1890e0a13da9e4c539276d4f1e3c08100a78b05c40cb53c3815203629e0c197277f4b8c9ca53bd8df213da9ddd2e10f114ee6198837ea76f07e42b453b5876e0f8a9d9c63d272d4ec632982c6a75f190415c53a38b6e0eaa9c2c7810f354de63b1880889bb1bbc26e536390fa21e29acd3950e264d1e43e886aa66f02ec06b8feea6671f2c3d353318296058a995c76510d14c360fb837ea617016402d81e68f4b00343d2530183a221da97cc01901154b9e3778872a5a3038408052cf8eaa146c9ca52a58c920b128b3c1210cee0ba282dc20726c522ee10393a29173081c9ac48b783de4b9a45ac2a1266d22ce98091668ac31d5c2b041ab8b4e06aa31bc33d0c6d22ae2a99384915315349bc48a588464cca451c4292661227e01a905a901f1bdc407489786f64d1a44ac3832655224e1c192f89123183c98548738a9a4b42433c3852549217e021930c8bc3010c2f048018b4a4b3a15bc37b056d0a261018288850f080c1434409870e10221dec38507790f0e1c283c286230de418842218402088210fc201043d0ae61bd82b885670dec1594405870e1012189c37906250c361bc830c86170de4185435586ee0d5215ac37b05690e761c1839c87330e0c1cc43a18706) (ReplayFast.packedGroup 6 0x1be4278445d89e213442108de4886b13446f243c18c2e18f21d4c6150825002e00582ff008e3d421d3c6210829002e0238fc08013012c023804d005a004c00885bd0b760e9c1d485b700160f042438fc10022004c01683c1090e41a40088013005a0f0424391590022004c01683c10012121c93640098022004c01683c1090e49ac12e859d055249e43d687b325561dbc3bb8008818f1c242b64009890e15fc22e8413086a43b43b48131026a020400480c68ed303d4acb91d088bb49548f280f50136108c06443c1a1aa3cec2c0857f0b3a3f841e0845d0afe1674840876921913cb629e81810a8d28d629e854710cf060427c47698826097415492790f5a4aac21a90ed087a430222ed0df210e432c22e84130f5a10d495590ed087a430a1e0c3c121ad117612e845d05ea42da1e0c3c12101081698f9278801716042bf859d0afa00b40098011001e0e24229959d0ed2219c0058fe71f9e3fa40ff8661040a1eb495392ab107628d47968fdd0c161ea42e18fdb07aa0bd47ea8f2f1fa24cbc964835105d53cbe2c0801306ba4b241754f2d882a104c267843508b243b425b83d51fb528d61528fd2840b09742c0859d05ea49e47ea829f040a3f42005c00b21ad117693c829d213208161ae82e8801716042bf859d0afa0814840825d055249e43d692ab00160f048668413087a10d487690c48783097415492790f622204202400b84ba0aa493c87af25461ec4440800b080a43ac1e044058c16108c31843c188a642fc1ea92c905cd002e330825d055249e43d6883b2556105420984cf086a117c22c800b096e0f54acf90c0840b15fc2ce857d040a1eb41e0825d2af10f0684490790cc2043c202907f082a104c21e84cf086a41f4ac585c307be015441e88110781101604d860b084636ac1ef907d07a60f5421a84b7080a4a8422e42058afe15f41c4883b146a422483c8661040a043cac5845d099e12dc20a83d520fe41f404d80550eb128d62ce857f14693c4604d860b2b4528d6154825d24f21ecc3bb81ff216620ec1c4810f2b16569c26784152191219e1c48f3f1e563d04788866103fe16042ce82f505f63ccc79a82e705d20c541a8835d1e5a3cbc2e2860d266656923b4c0130022003c7b3876905fe3d423b4c5810b3a3fac3b482ff0cc2042c8ab82f70afe15f4433883d107e20444108a3508464484209843d086a447c876c5c307be01541e04a358afa36ac1ef911f07a6565c21a91210136182c202486788ba117c25b84cf07aa105488f959b22411da62be82ff0ed208f4132825110ce44c4a5590f490cf198408585810afe16742be93eb05d209441328867071243b43e4884308ba117c25b84cf07aa105451a50edab520c547cc486787be01546d5842321da105420984cf086a117caa98866a1db44ac18a90ec8ed315f42ce82ff0cc2042c2c0857f07120bf417382e90ed22114442845d08be12dc26783d5082a28d4875c5c307be179a51ac351225245148a0831506ba108c87590ff146a1714150956c8ed30d4418387cb0ed24d14ad48315226256941ae90faab530d4487a95a506ba4382ad2c60d05424ce2acdc42307be36aa7f5c66107123facacd54ab862a08e29a2c5c529553fae17f82fd05ce0ba48008ff3060e0c541ae8feb1fda08042e2825100a618349a2559b85ee0bfc7f84f679ece41a27b7c5c307be17a23dcc7b924f13d9e93685810b3a00b400995a51eb20aa41798f952b520ba47b3835106ba0914acd8f6eab530be417383151f355696085859d005a0e248ac81ff0552097493c87ad0f661ddcad295a78136108c3ac80c900e236aaad2cd0907be4954acb9246ab47108c20255a1862a0b9aacfc3df10cd567686a926b05fe4552acdc60d24f24c6499c559988520e72a71c6c529c5565e2bf857d087a0f4cacac01908254a7e04d860b08464a7c2025593807200cc78d5591847e49e23dcc7b90f5d563e271935cab1b008406a42198402086410d87a4ab17043c332845eab131c94ac3c5b90d49561630a863caa5f16e4a9755838afe163c34e558189a2117aabfc01901a9531602194c4aafb004c01080d2a6434c841d0557b8e5618f2abcc2a924f106ae30681aaaaef134420352b5819a143c95a5575810655ce9a585e6aae3170c2f3556f8cd64d32ab6c60f26664cbaab5c5870c7904f60db813caad3052ca6e9567a57a058aab2c61525b9558e2718470810b015404255618b1e1a7aaafc66b022e12849a6555d801e006c0a0555b85ca0b8c2c4801b0475556631080b30529518ea3185e8aaaf004c1d955558b0e104aaa9c763102955462a880e303a1553e2ed8069047555362ff86deaa9716dc1f6876ca98b5314046531fa63e1ec21dec5c307795526271929caa8f017c1ea55458142183c203554381360332aa0c5bd094649d2a9fc047075d54f62db9274aa77220431755398cda0b92a9bc099019954d60108140aa6719aca98c5b50d4554be33587250d4954b6053828c87870f7c2e1805507854cfe1ed85c3267d54ae2509529822e0502a93c04707e20ebaa92c66b26b9548e1bb86f10f554ffe9ff9278aa43082410382c4aa3f180432e46718cea19c2186c6b105b60cdc18647138de21c4aa8ec5bd258550b6071942caa3710a485d55198e961972a8bc5010dde1d540f79481259d52460fa80e12922)))) (q (q (ReplayFast.packedGroup 6 0xbfc85a55d585ea0bcc86e55d383be574633882e8ab9f081c1c685db25bd57162819394ab6f2d440988c4aab53145486955a783e207cc59f50d188aa1424868430385b60c0aac0c2792ae7191411d55578c96166aa8ec0b109d61052a84c0a7052551063a3872ca73731a403c8acea6ef05cc8a05353a88a157a990c1ef03294ad60fa9508a28307bc0cb4e0f8eae53722bcc75703e65104a7e447385fe0bdc73b43bb87b64e6a066ce0f070a07640ef85550ab2177c23995a70af2391c778821f006e049443d81bb1dfe063c42192b51dca566c20891411d36025c7838203054210ac0668c3918660eec3b952b589a2108461c4c4f8aae155428c85031bd9210e2a985570aaa30dc62784ff18a115e6239804b0b7a0ecc2bc85a51d0d15e623985bd2b3a38b4a8e83d90af2220cac590991d5915e623995a71de212a4734810b08f6550477f95b71dca16f47078843256a15e402583852b3a38b402a8031001a025c06a52b582165602239c5df08e657127eec5570aaa3c3e335847888e73b342398e0f2b7e168c01f839f100a4a8c7874fdb913a1b3a787d58b0bce3a1c12b8eac9df719b434f4c47988e312277ac84d113138d63ab94ec9c5313447ed8fdc88e711cc7148ecd091e3c2a714ce2908f64ad2714c473090a3b32239ce0f08e611ec2c093530b7a3bd4ad494cd1c5111ce239847b07de4dda239c47b1c1e155c2aa932124ea38a4aab84729c533bec714848710f638d277dc12524e63a1c1ef958b0b4a0974098957301093bd677d8f0f090e3bd277dc48d09023bea997c8170f654c8623d932f26423bfc2468f0aa65f3bfc2408ef0a6334c6499755cd822a050aae5c1b326094d561369354ab93163c2c0863cab8f029c14855c59cd2087c72392af80924aba895c5570ab244aa3b8c771103110d623e84190869570e18a82e4ab8316ec96155bf87b63b3271ece3d2b363902aa9c2e706d53aa6aa98ea8ab7b07641bf4ef99dda134477c55b589324c82ac5c5c50b86383a74ec0210275101e154829d1d39087e10f9141080d4e460db9331822a04ea980c0390b4a0a8c12b9278880f1d3c32e421f843e3c1c2038e690aa615540db872b0a854bfea2d839e8bcb1794402421f8e9e189432e40538b8a014c128821e8aef16942bb52a18b4a49e22a0c1b70aa6155425385409dd3185c1494e55854e395243dc5530aaa128cada46cb8e521a92203c4071cd1135661e85031bf1101e2038eff09aa3b9436592a10e9a1b7c21085551de213446fa46cb9dfe101c26a8ee508424a8478185570aaa21ec78586cb1de2134477492ff1bda15942aa92ff066221b43c5933117754bfe0f98bba9dd3154c2aa8df290f73c2c3668ebe90731e1c0b34457907210e21ddc45707761d62346c0e127f913563468ecc89a7135426993008d1b1d3420386df1dfe3c0c2a985590b4600ec43d9425100a4a8c785868d0d9a3afc77485c525fe38b412884511e06168c1ec85e6a5ff011474382f51d6e554c08a84ab02813ba62ab85591d264d7c70983f504da4db270bcead05463a1a709c5530ab21142707c5570ab23a4c9af8edc90f71224785468d9e1600ec2d185530aaa1224a12880910f63ba42558e0f1c261404281868d1c2e312c32f86630cc20dc44038eb29dd3155c2aa839125fe3a1c770c2f51d6d11760269390880f101c73492971dfe3b843a48ee908ba4ad2406c5530aaa142440652b5a6423bc222ec47d08b93ba621093210e92154c2aa8ec909a211746f985131bee1c9c76a8d1b055239ea770d3211dc23ba4763842708fa4ad477685530aaa37946f385010e4e37aa95ad3211dc23ba4763847d084e4ad468b480d8a2a37ca203c4071cd11f2e268958a8bcb4a8c2f244079dfe3c0c23d84a90942101c74d8ee50c1e203476484d11fba209441187cb0ec6562c75795b906a24ce414e8e7a901b183c21085a300760e84401880d255a1ed47ee8e8310023aa2adcc66d100f04541744407894212a423d95b91e0e3b3477f83831146201c440880d0ef2200c956842900763c0c2cf84071dc94ad61548e7e880f026c3058fdd080e4ad41548e82a56b026c95a55b98b7256e2addc3150f7956e639383c0ab6f15542ac92f2ab6b1ca429e55b383e61d5c9ca95b1a6e21b4aad7c14b03e61d54ad6d3a7272956ae20d860b107e1d8c4108809080e000c44a55a98aa615540dc853eab4f127499055a58afa55aaad1c5bb2755567e20e83a0ab3b0fbca9f52a1893e4a820d5c2a10355566e2aa85590166188420b45418e521502abbc66d05d155b644e86d2aaa7155c2aa9144a86b140c5dd542b80824ffc1d05425884e0e829f5c0e328554f4e2ab85551bda14046f848798de621e4a464e3f85e638fa950c5570aaa4a82990c66b26a54a8608b8472a28b0e4497f51418aaa1564898c615081d44ae02f83d0989b1d5438b4c47989a140462351298c1616a499050f5a84a50d2851cfd32146107484f50ed8a2e1b3c9b89394a1d7081c13b50cb80d24f4a861c54b0a261a042b090bfa6e21b3a85bd45b0bcd426613185e6a0f3015c10f4feb8ba252aa3a1c6b10e853f7604d84212aed3cce3fb83569e573ccc17a82f71e553cce79982ff1e913f6e2ba845e9ecf173c1e94f3f862a0b8a005c00b1e7d117622984fb08b93cfe023804d1e753cbe39583c08ed3) (ReplayFast.packedGroup 6 0x43ec7f98297201d43ee151829921f55c1e0f59702ae0b0a647fa56db818a05c4b6d57038256058ab80c2f705fe4492b7fc6831a895bf63a5834d0dc15bee4d389aaadf31d6c83c52638d0e498a7c8c6830e1d3d567aa82f51f2156de09595b6adef074c27a5415a82a10ea3e2c14b2dba1f140b356f587f2487ab79c13f1f555bc60a88476addf0e5428f9046addb42ec86083db21a95bae0cc83f709f613dab74c3b529095b760a596dca277071445b4fa5a27609547d256e7829257a2b72c1ef27895b8e3ab94f2adc30524b6fc12b27755b761db86af097553ce0f994f2a10b42d4842507da16241f29ddc1eb2776058ab6dc1ef278314649e056d9a1360a5c84456d78a5613dab6ac7ef062141b60e5843a82f341b40bc56d382560662097c12f03cd4d2e02a934b2ae104460888158ada31ac419e86d2ad9f34d428b8d16ad9b04740f35611ac221eb2b65c5b50b6e3ea27d9d6cb1f66107479356cb88363ebab64c5c907891ee63dc9078ad8f0d2c11d56c5806615dc1ef80550cf95b0e0b392bd0d9d58feb1f80faad835afc93c501382ae0cb278acf1520260f7c80c56bf8f621f7c16956bda54e0a1ab5dc12b2d215ae6a428ad0ad6f006c04656b585b62b1a4d5c9ab1a0e2b246738d1306f25ace3588149020d564e0209592aa7754ec3d856b1a52203ea83cc5c920f1422e84582f521195abe08e9666ab274ffcac9546b82e651aca4f56ad9f7e48bc1ee92449f2b3cac7a082f31f295aaeb3484f6833306640de819aad5300f493c56a789f650120b4c6d511421e3c0b2c169037e0592b52c13527015a8e0f6851b11465a44436886b01ea1e2c97094a2ad4307140ca569f8a2e3192b4ec0bd18c95a6e0ab8c6aad3304c4b4bc7b718d15a5616d9190ad27229c38756918a36228cb47d2e303355a362fe9618ad174d7c97b82c2ad130f4c07482c2800300041ce426184c2091c8795687ad0e0d0c19b8a7aad0f2bdc19a8a8aad0b0d0c53a510580ca08e27f6cfed2209447e17b9074a0fb451c83e82f7223d5a0e2949404ad0302a406a5639aa120db404a5493a2ce0cba023c0470119453696980432c724b4c3a7804310be524a89ed13d200210748a6567f96ba04ac5f1567d88aa15e2b3dd5c7250559e61ef8ff6aadb06241b5515baada453489e841922b559de03482369e873d0c1258f54ac870194b21567580960362b28d6511ea159ce8ab829b220144168828299200159c63f387ecacdf3d5c14d8f449fdb0a9c14d8fecacdb3cac7ac56238e8e588ab35c3f920ad5026936841b24613eae343875f826243620e8c683217e15920bccfbd1f563e82097c1dd28120b0a083c6830ea603842a881f10d9e228444c878f106e0744a9187ab02c6059c21c8107013e1bbc095812f00da05e43af5669831206041ba566786be0ba2b31c1f32cc551760a4945cacc71ac40a487572cc5599623184aaacc7159443696618f161fbc44e95e902c60bdc367565f85b657a2b2ec74b0dc9596e3a986830d9d59668aa824b21dd595e31981e6acab1d5cb29c1f30ac9449e17b9126aca30924877564f85ee4392b26c0d703725012b25c41b112559260a4940eac8f04acab45645a61e225240bc00f2c751d6e3dd88170eb5590e18d8238ac8301ec03f8aa8ac7f108c21c563d888601a41e9563b814a58e60d080d8ac6f03d45655421a84220cab1acf51226e0f748a1563387ba3412b17cc672c5e318a40ec81d0ac950261b180af281158c61b18292ac5f0edc63556178eae585ab16c1b7027d58ae1db84baac530dbc174562786e6035ab12c131113d4d2e9a58082ac4714d4396562186fe06b406b561f9a6a1a0c69953e783d64f9ab0ec1b901ad586e08d8478ac331d2c36f5617ab621592b0ac13117fd033e0678564ac271ac4369556daada44e420f9134aadb106c212914a819f21b4358956c8197033c00180caac23042c3ac560f87e6024ab06d3710ac9582eb05913508463fd2b05c42908363fe2b04c0a701a9581e34586871a8d581691d925b083a41c2b01c11905cd580602180d4abff10fc96e55fd8296503aafdc05f07a557e685b839cabef226436754b38a9e52caa1dc1f328754cae0f9932aa8fb03a4a3e55f58c321052861c753218544a620d9128a133167c84c54e18a025382a7fc1ef29fd522e3aa948a905b07c441650db8a42436aaf8d5f32be1574e08e95d2ab8b07bcae253778a064ddaabcc0392af1567e01d959e8777168c1dd542580765092aa8c37b2aa153be28194eea85f038ca1753f982ee4fe22b0c54b0ac1564e2d895f4850f0a84143552f893254ba2bbc0330aed203628f880ca68b09449a252cf8082564a451c1ef259d0e0e1c188a2913f0e0c44f489184062242a92c4a12a494a2e2aa928aabeb01041ce55f3859e0b344b155f191960b2c46853c380964f0aaf7cf9904a609847aa42878132183414355ed89c61052a42c6c52909172e2e585cd0ea1549e2db9526abd716dc96155e18a625782af4c6b1061d579e05380a3058d57969ca95e3a91e10eaaf0c4632bb9577e0108013035e034aaeec18109e9576e03f833929bd57663a587470cf24dcaaebc06707a157560ed81d5037553e630c8416a40f09cc04951ff8ba60f4a862c06303cd099612f826529f142c685882f505e64312858d0b105fe47fa85ad5d5240e)) (q (ReplayFast.packedGroup 6 0x2f4291819b0f321e6c3f7878101f601ac13c827f042a0d1c22794eb19e554462278d1c933717ec095899b1f8a54448d18d1f017a1464b4756f3a83e03eab47c1f12cdf5a3c2af563fa74e157aa88c74b1a8e50e61a686e49f8b0d0c3ab9714933704ac3a58f272d460cc41a186e51a3d265e28a81f106861d5c89d80f5287122161d1823d0c922dbc16987db0fc64a9c4428fc50c8e192466b83d91336265c31f845129861d846678331069a0de40a48ce10d6220b4083878719c61fac1b7830f05b633427e2c6490bf6334c66a81f1047a15fc2ce8657089e337c7e28ce306e62fcc05e8519227633848d1c6952df944ee09583430eae44eca884fc58c92334c2278cdf0c8e335c07081f10e8e18fc38485170eaa4e54af288692ae220bc21c83f707f2224466e8f2717e60db4b55828f0372406421191a29e4f07c409580bd2d2131d656f82cb15610e8e7e283a3012619242bf8c7505a208341658a7915be01fc793836d051e195cb374f2795c22a4c06b80c51e2531d67e283a30c9215fc63a8aab1e4e0db41b9828f155e5cbc1418ab30c56525e32b919ea037055c1974f278c920e8c7e28c751556191c55a80e3156229d4049863f151e04ac0f580d71566031480d972f0c5620ac32b8f26a03715fc7f6c63b18ff0dbc1478c7ba0363fb2415c0c50a4618ac0cd87950f3620bc415843b07ba10ca63ac6490c8e1d1c31f82cd16ae31dc63d81f100f60384a4b8bdf06da0dcc0fb8c752e5e0dfc198963f190231e405f80fb0ef620bc21c83f707f25bcc63f563f8de201ec0f88755281e54140e2886910de1fd43c08359053203eaa4bc0e103e21d1c31f80bb025603ec3bd877d105e4b8421c819b03220fdc27d816b02e613dc63f53ad817a3c827e2c3a30126191c3248747292e0db41b981f706fe0cc4b4c972b2e463f145668ac315962b245639641275a5cb4b1f883310921edc5678131072a1a2c28e8494ac7f50bca16973115a54eb637881f30eaa145ca1d8565281e520c43481c527593f1632386490c7e0b3c03c81f119ae3354b1f972d2e66195c7e2573382ca04c43db8cd89f8b03843c3878d105e1e0421c80fb07f210842118cdd0a5a3f12b4cc3310c8e19243a38b5518c631746338c652c821144b9988330f165a640b25733a85e50b4636973187ee5bce29696aaa92f19241d1809301ae525cb959725067e5bcc56496410c8e2b345658649158607ac095865702ca5cc43c3878915b220bc970836f285a2b1c0b8819108420652b98cacb0a462b340f581650f0e1e2441792e1285a066c2118fbeade71924167807919aa02f432c8f2504ae3c4aa4bc6470c922d546318aa918ba31945ee964103e2037c05e812b01f611443bf87610f160cc40b24c858256228c28d886d10d61e2c9708161038a4c821d1c5f9089e0e8c3248c8505a208341658a7915c22b9c19f81f3292e2a4c1b6837315ba5364575549783e61d2c09580c50a32066c3cc92e10fd221ac18293950cf61d5cb9b4c858c9232141b683732e5e5cc455e82cd190132163a58c8514ea2acc5478abd2e16146409580c52e66066c56092e110d64e543ab9497157d32163a582cd16ae31e45ef8c812e1602fc28c812b2e66066c64292e110d64e543ab8c83292f1a5436f43a3889e191c32487470c7e0e8cb95972d03e6525c1b683732e461d54b1f8acd15862b2c56385170de24e54434886b105e21f4a16942f0e220fdc569868b2d5614c4567563f8eaa07cc167807919ae335466880e10a2e1bc49ca935910d221bc41787812c7d525e32483a32e560cfc227972d0c8e1d1c31f97250256525c5668ac31596038c1bd85192d1a2b640f9854b06de2b1c0b893210f2a20bc3b2843b0292052cb5cc3b52d722b12b46cacb0a3204ac38488a32b5e21a44358ad1105e4b84a16942f26420fdc569816b27e1525e324972b2e4a04ac0f98647059e01e466b8cd501c2146405e8fe7a92e03ea1d1c649089e191c3a38b5518ba319c632970b18de0e8c1b6837318c231cc37887550a2e4e54434886b105e21f4a16942f0e220fdc636868b2d5614c463443a38cae113c6378b552e1631943238c670c922aa431f80d717ba04ac05e969118e60e8c2de86950d365ca409f875729223f9c20d8fd887472d5432485f90b7e5a341d197292de631a2b9bc6df15d15cceb99973594ea2acc54781f302560314b485733859a07d45ab8c7917be02fcb5d57318ab65cc453a8ab3155e5c2ca6c5731859a07d463a94d918f15cbe64282cd15815cb656a82cf19bd3136a288c4cae5729dc1678b6eae5331c4b93cad7059e3382b92ca91059e2fcab91cad9059e338ab90c7570d064d1ab8bc6b12e2d5c7e27d96aaae3b421483e83df1f295c6e0a684b8a68f146c9a388a2a6c74d8c3874fd59f2a03d47e78fe905ea3f52b0ac12b2c295c6603c9256ad2718fc1b68373160a2d0437895230d065a4ab8bc6f12a465a4ab8ac1f30aca21ac970812b2a2250ec0e2971381ea064243cc37910f14dfe9bf9394ae23088c13b570f86921b82b86d1070532400ab85c1f303e22af23b8c26304aa1dc2b36c171277530766249663183942d667696631a61421685a8771a10a5c048b0408380aa0f0c3b880829f2b3e54b36570982965b7ab2fc1492cbd43ee34187530f121e3c43e88a1201f1c3c39c86ce9fe7) (q (ReplayFast.packedGroup 6 0x2ba23f9c1f30c922b844848a930173031428c913a80e301c416683a30c921fcc05c968f172902e603882cd0c8e19243f98b8f0aa22e341d1823d0c7e02e45c994c30ec22e1c19883790d6222c41b6837317122e5c482c6f10ea61a0c315936291630b345c386b1171a02fc5a480d71162066c5cb48b1970e16042bf863b06de0a3c5c482e505b640ec14d900c83371d4c34185230c561c5c7ed88ac8173191c3248b8f171a2434488863f0ab607d43ab819b169226cc05c419b86da0dcc5c494d9172d02e60fa80e1017e1464af2939510d621bc97087810172066c07d47f380e20b341d189050fe619242c088b106da0dcc0fb837f2a060d1c6c48d731aa6357c6c682e5017e0b6c315844f1ad2195c03d903b229a3e4a458c1f10c8e192463f88b107b201ec4d394c30ec20cc41a68d77182e354c07d812b029251ba458c64911621d84227834d1ad122c6324968f1b111fce4828071074622c403d81f1059a191c32485810afe0d0c605836d06e607dc147837f068e1fcc1728657181a30443c6878101f603846bc8d6d0c5643ea608c07b02ca20b409887b71a9d303616682a7017e0a646ac96951a99302e03d81f118fe303460a8c112986038460580fb280620b2606c6eb0256071c0e593ba9163241403882cd0746191c324863f181a0db41b981f706fe0d1c3f9844f1ac635846b58d4b1aae154431587530d065c5a3f9c3431ae235446ae8d03029257a43f98d8b0c561bc445887531f2130364828071059a192406b8c0d18ff02fc05d8c0e981b1924606863b0c9215fc63f4d039aa20b6c6ae4c0d9a0630542278c0c9a0704ac6818d491b16113c6b54d498ea61a0c49a4d039ac2113c6b849358c56148c0cc879f0e2d24160f88071059a0e8c48289351a92340a49ac64906da0dcc0fb89352a0635cca6c8d5e9a9307c416685fb0c8e19240958d4901765aec49a91a31ae635dc28c8fe69a9304ac0f885fb0c9203d4b5d8935234635cc28c966e9a071924b478c16926b1924b478d8c920b07c403882cd07461924484890503e218bc4378781059a0d0c7e294c9181e072c05f80fa921319241b6837303ee0dfc19883472cc635246aa94d91a992416035807107460b342fd86490686598c7e28c0b110b0d1c13f47838eae18ac34185170e2d1bae0f880bb025651a2317c7570ac90ee605e8bf880e30e8c323863f126a2de42a8807106da0dcc0fb8b73170a0dfca818331068e2e0c5b882858d621d4c341809faa4657da038c647126a2de44848905013e0f6444280df06f60e8c2fd86490b0215fc2ce857d0c7e2d1c0f68d031702530c3b08b7106620d345c186b116ee035c05e8071170a18ec1b7828f16e60b940b882db2966403481d903905620a143179005110e09b4b1e92ab1e320f0c81940718ea61a0c3678523017a07b42a880df06f6228444c879d0f0620dc3d593f30172066407d843b0dd61bb4099807107721e92681c55b13670f642284935813e22141d1937d00f624d44d9836d06e607dc1bf950306620d1c67a8d011a8e052437882db06161e1c416430b8fd60c2a4d9c1f101be17ec4d994c30ec20cc41a68c0719ea04ac0a4815f0f1a1e0407d89cf817a273a4d9c74b1fad24d603d81f101be0dec323863f068624d41b6837303ee0dfc1a389af22be1e1c4d987eb1a06597c67b515f80f620b40b281310f6e33b24d9c6830ea61e243c6878f21f621f43c088a101f61b3c39c86b1268210ac67449af8686544249ac34306f6191c2ce863f135e24d45fe8939180a530c5fa81490d6220b4083878718121fac1b795e905b62fda4d7c34300f607c406f812b02ca1e1c3c6882f0f0203ec05e8d1d1a2a26cc4d794c30aa250b421d8ce9077205248af80f31a420dbc67d515f868604ac0b2878f11421e243f387530d0605a418290fb0d9e4c0430586ab22bd51463aa945ca6fb156c04f83d9134f191c228476b9a66340428a817126fa157a04fc8850746027c5ba876b089e2e024cdc021003603ba3b5d68f17062ddc0fa87570ed62d1c1b6837316e62e14378851728a24d023b5d68f17061d5c0fa8b770c8e2de4484890501be08f431f80bd0a324e54af2886910d621bc41792e10f0250b407d83fd033701540cd93f302661d643b58084813f22141bd83a303e2027c1b6837303ee0dfca818331068e266c4d38d11089e350a4d3c1f706fe0cc41b9836d0c8e18fc4d395118e8635124d3c1f706fe0cc41b986470c7e113cb7d47438ea634a467f8cf30aa21bc416d81490e85266e4cd8d011a8e347c67a86f105b61d5428b8149272a21b443487ef06171fd418582b106a9266eb318cf719d2339434185170de2520a04fc3a3110a191c31f80d7013e341c4d38bf90aa204ac4cd8d0f29861d846738331069a052468880f319f20dbc4d5409f813e5a3c6039511089e3012b47c5fb28731d2ca1c55118686598c5fa8347000d027e4cd85fb0e96027c2278fd7a872350a4e7cd1d1a3e272e1a68760813f04ac0f880df0bf6191c2c083432d1e544405e844f1a5235144e58cf30292027ca3780fa813f07c406f807500da027a4e5c74b068e0dfc7eb836f03aa201c195409f9396273c1a1812b0b3a18fc0a4809f0f0e058a04fc6b1029215441a1837b0fd620bc3b294eb061e50b421d809f02da172416e83fb0f495a3e09581f12a22) (ReplayFast.packedGroup 6 0x11b4aee5191827e42ea8c7c1490d6207ac89d517f826a02f47f4515fa42e482c214903ca29b1ac489d81310d0e07ac3678a9111360db43f38303158d44ee09886871209448e3a3863f038e05ac0b9843916fe0fdc23684f8a1e71194876c4c9098a05541e950d787220e3426250bf84160e4433b859aa0770cd4562503995ae598c56244d78a961d1c31f8b7916e229dc5be8379029a1ac40fa80e10aca5244436886907ee21443d587650972135c0b58453206713e45bf500f868e51b411192baa00b53cc92b94592c253fce483890b0b353fb64e989d50b353f6e4e689d10b351dc63b88f949faf010c0484fc585ee448a7e1c1f3025a4e9c9b74f91a90a31aa6c6c1311b193d964868a878e8e1d3c54388b91b133624b2c4dc985fe1b426c6c68702d1362eb0a8b7b026a2d1a6c4c257047e45fa6bcc66b0d4520ae415926a8dab435ca8d8fe08da31b5439886d09aef1ca43504d7391aa23442cd4d718b3635b623292c884bf57bc12f8f989ad7003c11d4d69817a41126aec7551ab9357e07781e69a9b1a0c3ab8d4c92231d5c343851112212bd6436868715e9027e358809e9abb145c2ae4ae99aba0b441658ae89abb320c1668abe9ab31a1c3418cc09aaf5cb46374d558d0e587a4d9c55b0a2e26cc6a9c2cf1595354628885131a413536681855c9a975c945ee4d0390da21ac44e887d0d9e305e39c9340982b2b3c1678c6898235c8c6394c0b83de302a606c0c529d9302e2af886b018a4b849bb4b9788a613e25cac42b20892e4e26596f109892e3e05582909713375c3438dc8970f1a1c6fe4b49acf62a4a59ed3f9165b50f4a174b198256301c584d66317e92c1e27c81db09992c160988be695272a4cb394b038292576a57fc1f315fb0524b1f4af781c62a6e0a68a9a95eb1ac47ed4aed8e222bae3cf819495cf1fdc3d14ae38de20d52570c5b90dbd22c634188b095bb08348ac4adb818a5b4a550c683201d2a6e1db86b328290b7628e839502621a2c16e816295270a5c152919e950f3d4412b8fbc9507052453d4a7d84ae08fc7b24a7b8eaa503a53ccf5304ae3f0a4d9d69f18dd244685f855c87cb178c1f2490d84aa4552484c7530a2e07cca41873921d922c63a988a78a2e07cc626482b84ae45623f9c2630492095487947838a3a0e5421943fb8d36588a1d1c07b068603840f881310d0e0e540b287870f121e3441788470f0250b424a842101f50b7624a88470f110a160f990c30d021ce4a45421d8a664f520cdc07b0f8901c610e83a32d1e1fcc03886470c9216042bf863f03362c8c595828529862bdc16e836d06e60a3c58382e50f062d0a16eca8b15ee0524b4380e31646035c55280c50256113c58a82dd16860dbc14783fb160d0b7606281eb0a4620aca33428596462a2cad38b3f050a0db41b98b0729b22d0a142cb3f1516569c5918aa5018a04ac28c96bb03322d0c3ca92e106de1fd44358b07272a0a0c0b8872f06b1066e10e83a32d1e1fcc03886490b0215fc16e94c32d0e0a145408a7b03360db41b9828f14fa0b94546878385060b6c31588b0833729ec3588a8101ae29cc062819b151a0dbc1478a7d07f70b941fd428587465a3c03882dd29865a1c10e87f30c9216042bf878306da0dcc14782e5050a2c2457c828305b6463a142c63f0c8e0a1432b858105ca19242bf828f0e8e1d4c341862b114e1ac44848aff0d9e228444d883710fa50b4a17871707ee5c7c581490985065a52453caed0506525a142cb1915e22c9457e855105091e0e1d1968f00e20b74a619687043a1fcc32386490afe1d1c06b8fed0f062c945968aa715f207ac062812b02925b840b1816b02e61e1c3c48b3d105e4b84b75942c8f071d4c34188a702921ac4484862b0f062a6c36788a1113620dc43e942d285e1c5c1fb971f1541242654c81eb02562416ab386ce914f2a545788783818a04ac49a42dd843a1fcc1bd80710746191c3a3863f05ba2a0c5408a890aa21d5c4848a7306da0dcc0fb8a7d151a0dfc3c186f1068e229c48287aa92131d5c0f780c50a324e54434886b105e4b8443e942d285e06648a0878307ee2a1c09a816b151a13dc2978a8485bb087403883a30c8e0b741b6837303ee0dfc1a3890916522c8457a8b410aa21ac43a9862b2d2524261a181f32cc62bc457694d915f10b761a1821d0fe601c41d186490afe1d2c06b82dd068e0dfc0ea832b1fe61e9e1ae828e85bb035c32485810afe0b745908aa315ea03140958d4916820dbc14782e5160a0fee14182db20190b761a181f32cc62a5405c8af0843b0e8cb4787f300e208f416b87e315ae2b2c3238acd119e234c53b859d06862424a618ac502921ac410e878711320b741b9965b15b10b7653b83432e0e2a4210ec14906861fac41794eb2bd250b410e82dd07f61e9a484c34315961d1c3a58ad503e6598c3178ac510d20d1c417837f285e50b40e981d503ee2b4c1fb832b152213e48b3968d06de2b62482c6b114f51fce038864915c2191c571855114f22b0c1d1863f0fe6530c3b08adb069a0de457486b112120db41b98add120a2baa484c3a300e219245708ac314f21fcca6189090ec20d345748adb02920cc4549812b1a922bacb6f836f02e22b72484c64915b62b0c2c0857f054e0a640628a9306da0a3c56e82e505b622c632b91908fe7192457387f32d1e))))) (q (q (q (ReplayFast.packedGroup 6 0x191c321864900e21a0c16cc1eb19c634b467b8ad906f61544071814905b205cc3c987650f161e54b89815e85b3350429482d88cfb07ac198809f0c920d3c608867d0ea6591c32286470c921d2c4d9876b0e86113c879474395a231ac1678cda8cfb1a0c608430d832a1e7c9a04051813e1d84198874306de58544e2834700a22ffc5fa8bf70d0e052435882db060659c41874051813e1d844e283470e86585409f86490c860dbc14781fb0c8a191c198807101ae2bd434389d1047a426c1868fe9056242349aa826f04763d0486e800f00a2422407a867d0766555c5654af5959e348c6768cfd0aa2052407949c5813e1d0c09f86490c860dbc14786450ec20d3c57a8d4b2c2a1d8460a80d70d0e271257ac1fb13a335dc2b449c5a136422418682b1211a0c549ef8f411faa0954554430d958645fc66a42858c8a190c142830d0ea624160a486b112091dae32286430c9201c46b9876b26e526ce1c8838d29c627124d7c32b0652054c11b47439aaa1a8409f961521b1135e3aa952288cb1d5409594ec861b26844cf937285c31d1c3a582e12a360cba16cc2851a8259a490c428593b2276c2cd41e983e618bc9b8830c813f1924038874b013e07a4b948ce113a6275456b8b831a86037c323937303ea11941bf81d503ee301c16c8cf517060cd414242d99a560dec19582d905c234040b88d6d1a72052c99595510e5e1ff41ab44659a862e0c3248ce10e8e18fc198834719ea0524142837306da351c68087550de20b6ca3f830b1a7221a4af092b51a7d0a165c18cf50292350c2a58b19180e03cc680836f2d46351a0f4c09f0c9207a456a8b811aae0a141bf81f7180a07543238d290aa201c44e689d126e607c43a583430256135c679814901e633fc1b78d452dfe1d4cab484651a6d135e3238d290aa201c44e689d126e61d2c19582e119fe03cc0a58d6d1a6d0a163248cdf06f6191c5c0863f068e0a141b9836d135d0a161a38cf30d622e040a483310c8e34a42a881f1180a04ac0798cff06de3514b7f8753120907a604f828503d10c363ab900483d30dfc0ea81d303d21d5c03887470c7e1d2c26b8a77120e242c32186470c8a4dcc5bc94910aca0c341fb8869066e1fd45b8832b05b242fc17084f916e622245bf446588ca1322186c64716f219245b780df0c8a190c1bf81f7168e07540e981e90eae152c03887470c7e1d2ca4885650e860fdc4348b8506de2dcc0b8830d16e20caca3290bf0de640ca26bc37f03ee074c3ab80710686190c32289b3152235cc09584d728d926ce1bf81e903a607dc32286470c860d0c0ea875700e21d1c31f874b0e8626ccb8a836f17fa2fdca48862f2cc60fdc4348bf50fea0cac16c90bf111213e460149b3ae2a30223a1c7570e8e18fc384946917fa52446a683f709f65aaca7244d789f6140ca1e4285813e135c1b6837306621d5c2a586490e8e18fc1429567170a2dcc1a386f116e251fc3588b7d10f257845bf428586da0dcc19887570e8e0a143a1834719c91d0e3248683121235344d98cd489af027c3a184d6932f267416789668ed757cc4cc44d78eae152c324807114ee2dbc483890b168e559c32381f501be4dcc1a38b7909ae11943b58869272a14645bb476b86f618fc3a5882f27ee448c1da8765028e13323a1c3310c921d0c6a5834716111d0e3ab812b066251b428c971515950a16198864918220d1cb318cf6813f1dac1b9836d013e53645c1409f8ed607dc1bf833106da0dcc324863f013e337c5c08d571a8a191c1bd83470e85027e04f8a7716f62e145b981f50a261bc43439482813f1d5c198809f068e30541428c108ed7265c1bf81e915ea2b5c5c18d331a86301c28a812d0abe1dac435836f25c2351c0cc8afd81ea321257ac99715ea2e046988c05025a2bf2576c52115d92bf61a1813f21712bd64cb837f03a61d5c3a3863f15ea29dc5bd8b470c8e04d428a868726de4e045bc886d02e652444248b7f07ee2e5c2484af5827e58541a190b8932f4e6c1a38331132e2b5c5c18d331a86301c67a81f50256145457e4997a7360d1c1988649132e2b5466f8b81180a33cc0f880df06f604ac8c781490e6a1d4c0b18d450f0e1d940b8836f19fd265e1988757132e2d1c5ff8bf503e64e9a4cbc7570662265c5bd8b7115ea4dba4cbc331216a265c81c4c15982a33629cdc6492ace5ca46ab8d4b06624e6aab3d72b16a94e6e09581ef0eae18bca1d886d273622744cb86870da2098c55454698ea651a2186c2db10da21a43f787f5061a0ac41a9546983de51a2aabc12d072a42eaa91c1f30262144cad6551b83b60daaa88c6930e5953ce22184caa93f07cc8614aeb82e62baca4f4ce583e61594b31886d19ee339444e86832bc2383c6774ce599ee339467886830de21404a4154ed8a3651b2a6ccd431a66351c680948b8d161bc4a45409f83e6027c69a93a719ed027e2a58683050a33b404f8cfca31f34c4602918f19e54e9e0a493a6a967081c1058328a92f186cae3546fa6e21b42a36c1eb272a21b4435878b25c25a840b154698a361a0ca33cd0327295166b1685688cfb00cc33e8576a87b48645695415867a598a327c64f2aad4eee33686e2a74f1ac489d419b83e2066a9d2c3310ec14df628a812d0abe4d8e9d2816081b3005c01280d8a57742ec86083dd1e75468e23495dc88db) (ReplayFast.packedGroup 6 0xcf4482532182e6140c990563da04e47048e99111083a564e2d895928d9b40ac366902eac1b477c8e091d3086a476aafbd1b323c21b348f250539e4a41241ee9052ab5304b4ad455f3871a0e2c1fa55ef824212c2af4c391002e0e2c01495e5827612b2aedc82910d556c6a588542a247060c89155ad88d2151aad3c5b91df507463ab81d09c1f1d5cb068e0eaae70f7482255678c3210fc20753c1abd207141ab52258a5e1cb2820c1f527812296834842324a9047e820811f114a10ac2139224aaaf14b49db5523a85e523c2af53c1817a4f02a8dc08d04f1041e1a186af0296041a57ec1f315f9544602b822095fb2bf4b5d550180f60592799c12b02920cf416d817101e65b9c39e8f330fd953c60ea8568a9db14b49ea54e581f61e1421954d984fe0c6c13c43fb8a6a0fec95a9372982f305cb2d547f8d424362a34c1f50c5d1c3643e870ca8cf5ac49ca5465a70a03ea236c75708d95166abe8572a883048423b543d8a561cb2a1cc0572d91506e3aa95e4a7f307d4b0b53bf90e254129ddd4c707a54e9e08b84aaa737459cadc84aca703005401180d2a6fb4dbc07a8f6b05623d829b7d009056240529a0d04f07be4192988c37f03aa0cb2975c4f103154ad63a39510960f1d1c3a58b06a50f0f6cab8520987b641f28fad20d242a0f6c90551a38e9e1d2c19781e72cce463e3a781192d9945fe0f58adc903b0cac136832e87c720741f151278ba60f5a891d12309f1421e8939086a29b19b4173513b85e64822891c4f708d6151a879c5c3213143760329572a1af0d0ca3450bfa4563eec1ee9240a16b4604158919ea11b58d483e8f9507ba422691882f523e941b601082e8a073174c1e750338d0e1a0c5e85005a1ae53c27ead2eb0ba60fd27b2c5230a1e37ca77ac69b288135ce30c84129adb029405181e69aaf540406b412f8e9e0af415f812e9aab1d3c4cb8b8f2621354e007801101dd352608e835f05c531d603183d2939f273c1668c7499df1abc1db906d097533ae30d829099cb0b6ca394c158a3232b2608c3730c792e5e05781e696ff07bcb484b498c324b72028c0510c86192432b8b48817307ac05c4b19847609da584c3e11e412bd60ee836a95bf07cc1a189be95bb04ac1864a9b8a2e4e52543c1eb2d751ff609685210eaa51b2389c51b28361c4c3fe82a70f3a5b92389d41b250e1c4a4ebc01907a5274628a963e939f2b7c1688c76938b04ac0f587530d062412186c6ef0a1e05cc18649bf8d061d5ca3349bb86fe07dc1ba49af8d062b724d5c51b277e53fa3a1c7570e85265e30d828e916f052c3578343227522b60628d48905714d4a0247ff86e624023f2c519116d1e7e2ef86d28e873f0c0e287428ed714c48d14743825a4e020f4c33d03d11c460a486b12cc111b631786af2b6106fe1a7837e80a301440df860128710b6639386a4837f0144324874b05b206fc6ab844f01261dac23686910cb21b7a236d5672c8207ec60a813128b23cea0dfc2d90c92559c322864700a218fc3a5879f037e05242368c150d2219f43b590f30e861c4435995db06721e1c3f5884d06224fbc10b8cd68cfb1d2caa6446d8c9206fc0a481f308da1dacb20867d26fa0cc49868d4a8ed71dac669467d83e6590453d937d18220dcc6a5446d8c9206fc16c80510e9617fc236837f0dc207dc3478d4b18220cd4232446d80a217fc32481bf029207cc16c874b066204c40b1878b10da11b436f867d0d1e1d54639479f8c920b6432280510e960d249dd89ae8f270edc2b2948f27ed1dae56482cf18c51c4662e8af718cd19f6a828aa888db3d941318a8686171c9431e41bf999e317c1678ac4813f081c13a407184aa3d82028c09f00a206fc3238b7900e2242c48393730c8a192431f874b089e2dd48798b7d16de038cab394c315362dc20dfc05116f6191c5bc80711216241c9b98b83013e1d1c3b08331037e0dcc1b68b77170a35545b9851d0ea61bc438888ad115e22743ff94dd27f22df45bf852d08d906fe0288b47013e2dec5c18071027e04d434381bf1aee43620dfca77168e2dec2278b7507562ddc06b80bd2ddd014604f8051037e192467086471a56038c03889d513a64dcc322863f0e96113c68890f31a725ca454d94c319e906fe0288d330c92338404f8761066206fc1b9836d1a8e340434586f102620c2c67a94c32e510c2e0a4830305b60c2c3f241bf80a2301c04f86471a5615443248d33025a1d84198972915ae530c67a814901e634041b78d470a42530c67a81490ec20cc42ad89cf27cd014604f80510f6e027c9d2809f00a20dcc32386490c7e06fc67189d71a5a34d456c8d2118220e8ca61844f135506fe04f805106e6355432386490c7e1d4c33e94c30ed61e4c0df81f1229a2b123c9c76b0ea61e4c098879f120a2b123cfc131120a33ac667844f07465bea3c9cce9026224123b5c9bb19b2348c4df8acf19da0decb59467d86e635543508071013e0dcc3b08645089e5a64303882a850b354c66a4051813e07ec02888ab05090b6603886430c8a35cc32489970ed50a16028809f0ec20cc4038874b0c8e1914227828517f22ff449d893718124dcc3a9868321e63004a6e8ef52db90a1604f844f0ec20cc433e83470f2604ac0f586450c8e190c324807105b21d4cab486450c8e1d2c482828521e633ba3c9c12b0c8a)) (q (ReplayFast.packedGroup 6 0x371ab2bd6350b5e0bd47c690b1235158de5f1807916954c06b2b92b8a553006407282392571437e08990df082534ee7ca82ff05ea42c484e419b9a76344c6968b850336351a94cd1e923aa108c81452818ce619bc3a850838912123c84152499bd61a0c6f4523b8ec219240fd85532eaa48ec36e85b52a6222ac34f523b8aa61924baa8761272e1c9c2dc93290db21d448ecc6130c790206a02961d010241a28adc3c3255255c2040c2af23b202048ac87dd24d5451e2dd83aea2770ea408990df81ca0b1a838c49727b110d682e906f209a10d483047dd85464c0412b96be824f03941494081889e1f748ec87610c92154c32d844d2c6649240409163024e481c7e641278c920abc2d890b1054641c4af380d701aa0db40d980132ba244ec86f4081870a1d84157923b2a4e4a6c2db914720e249fc3b68055005e03d408990df24b6458c04d81ff04aa0a8c16987db0fc21d643b7812701011f768ec87610c920abc227844d0fba4a042d582a522b54a063b08625253244fc93f95272536044c8a392812006453c2119636a2b742c49039147ad963ea400583aea16300cc85847dd855e4764227844d2ea21d842a987dd228e456c7e056339ece173c63a80692571456e22792070ec1451e2d480352162400c2149636a1630954b6047dd8b520e4c32495e72c3a035c06a960106da06cc0078013005a3d9c3ee91472ba23e5412a8c6307ba42c28a3d15d1eb2451c21296328fbb1894157823d04de0b4c16287e30fba044ca84888f0f5e182493c915b0c615d460fd82a7054a400cb0e8568ae97174411c531b83d607b4540527f858a0b1c030826f0ba25d341a48238a3b34c6c9cb844d2ea215fc2db85b5239244648f88041280a5d2c29b852908f6103c8ec912901ae49faba8d31b272e1d8432481fb0aa6479436e97550d3e22ac351556b9616326c03c8ba8a637113c3b086490aa6196c2269751058a0b1c03081dd03c203941d4931b23ca1c9cba997550d3e272cab58238aeab19a43338750aea707ec2a98349063a1a7c334938ca63715f42ce85810b7216ec63a91ef23b2463488c91c923a20e1c307820300824c6c2e197572ea60e741b688031b3e570c3d482df235d5d4632d844d02265d442be859d0b7216ec8f791d92232472498d97552eaf106420e91eb2c3a40babaac0410c2e34141ce880525465d4c1b68293041a0064ab883d323a15d4e06b922d205d4c6e1f083db1f0a4c6c8e8575183f63cbc2b4574f9e5e0b12ba6c26f26e95d2e3b0939723ca1b746bb419783da02ec0cb57498df60daaba3c13702724e22a40c7550a261a2c37894810ab94ebe07193ae9d7f3afc0f357458c82085c44b57438d6e1ad42cd5741a7261ad434786e0a9271b14a49573f8d721b7aa54c5ff0dc917f60f894a88beb17d42fe573d8d2e1b7a206c40d088d17f62fe92dea23f0facb944ff19f9e0bdc7f850f9a23e43e2b9dc68f0dbd5ce625f806707a946de35c84ca972715f42c090ed172611dc00d83d2a2df3df48f083e12381093e8db916f04b6093c8715039879e40e4b98c5d70ea135666ac9730ae6f432c164865320715ccea90802b271201741645731997e1a2c6665175847e094c8ba572d802a00740474f0f896a3c3c25656fb8c8250b4b7d82b8ad335a648e049ad935226b401556cd8b1231d2999d333238647ac24790a6a36f46dcb66910aae53017c04751dda386477424290a6ae4b07b405d946aae4701341d6571f8c3a103ab8bc7470cb95c563a396f10cb95c4e2f885f925bd524e0ab9485259259dca4957078e8a1b7ab7fc5f70bde4b7ab7dc8370fb15bc62f985fb25bd03360668f02addf0954abc557580aa167c13185c307be55d2b75c37f03ae4ae2b73cb6b00f62afa8c4d02b053a4622b30c6252cc15b5e37c96d6adc30cf4b7353f78c824fdaabcc5ab2af11dae37e876a843b1be410e50138d8a404ab3bc5db2ced57fe30c95fe89a7153426944578aa2115a7ead5f31fa945be8b7824122295b4e22191fead9b09148b256c9a456418c20e9250a6c707cc9b156bb8c32103ab59d11123c209148b556b1a222479417f90a4a81b50342af56718b7654fa79cc05d1e7158fe28685191c19410e2439042a6674ccc8568489213d4cce246848b2391467eb1f919e992b05cc0b88c948bab175411a518b8c1e4ccc44847f38fe659c287bd18b21ed5a8e62f8c6f16aa495c63849d183de04b44e856a19f06097488b563fa31644041508ffaa33f467c833829d22ad45860f9963e9e8701fc0b34a7da7160ea23d2c0570f491fce3f98a7d1e853ee62d691609f3f09647ad4f418b5e47c279cc5d5046d3cde7cf8f371e72120c7a04f9f9f3e123c2428fb89f3f3ea42438f9ead3f461c14f91e2ad33479424790a4ad2b3e0412d8f46ad2709741228f5aad233d1c14f8f68ad1f120c894568d9efa45acb43c243222159ee8e591c107ba3df2b39d1cb1efa0f7c8f056719efa4784128916aa80307bca00566f9efa444412e91e0accf3e5c896824322e5462e14f918aa88342040ae912ca4bf48bc936848324bd4f3615493cca86f19dca2040c98c1a0a8404c9437019159862d49302acbf471c8e783dd1f0559668e591c107b647828f6d11523120a7c8f65647a3060a7c8865185a21e0a7c8c2564185064042a47d48f285937962818de4920b) (q (ReplayFast.packedGroup 6 0x11429e0c2492d0d3dbe2d2825d0aee50a47b74899866e0b6c35886f127822264b2d53c18fd61fd49e053238a124c8c9f288a8ad8307541bf546b8d721312427c85b109d1a6634c86910b353ca632887509e333c6479482f51e25061e0c3946aad7f1ae437256b38b1e1a92b35c18103ee06eab2bc6fd231613da4e2c343138958ce616812b175d578e37e859b081613daaeec1d706fd1d062f18740ab2319a433595dcab1f16d434e558d8b7a0eaa8c5c38f0b72462aa72c21d027d529e02683b2a8d7060c01553f5a4763bf274ec0111d3913360f084cca6f3077427c53658df213e29aec18927e91bf637e87010b351d0603f8740a57f01341d84741868a1d026f0c5ad1bc11d063a081c3039a1cd495f53078b9a1af42cd5099a1323a7a001c5510a9a000a293cd93031e208c4328526a4ef184c30a84f08807100c742523b891a399a8c5c6150b35447617f8e84a15f00ec6c992ed073910262a8854d0142183c204440385fe399a001c81325562084401840300060e726c9c5510a9a364a819c4891df9400624d935c9fcf126cac745258a9a152c2924de385fe394a6f0c483073e4de46ebc54d0a9e198422c4dd18a9a153c24186611ba22252292c70b0a4937469bc8458880315442a6860b08010ef62a8854f0779364e04d840298eb4de462a4c5b831e149a62ac54d0a9e042c22d486188064ab44304c4b822e00aa0bac055077d0276953809d051205d43ac4c458b6256422e0c0e10bda55c42f387570b82578ca824c4381c65bea5e3c20323152f1635d875096a71aa43a58311042a0b221d3c0b3074d2cee0349000965717dc2f7859a8e675c34151829720391bae009958c88af005401180d4833749dc11d408183f619243b0923b0102066c9cb844f089a31d41a3834d28fa4c1c22b836d2b4a0f4c37587330ad12c8e2c885830c790b5616a82ff05ea42ba399c53727b205e45c446eba6aa4b4c77482c488af4c1c324876118ea0d34a3e834703364e5c226913b089e189491d80810662035ca0294a71646115c3998683165634845e08c3f1bc601ec07086ea96571a0c27d8b2b16a6311460481f100f6038405f936529c92cae34184fb017a2cec8198bc70a5259ac5eb473389f62cac3998bdb18b62cee03d815e8e671a2c3994b2b977e347c61e8de1263601ec05d812b01c23f9a399c733179e41645e285292cd62f52399c4fb03e201ec0af8c071896310c05f852901c2315407d83f90efa20a4218415f83e204ac05e81990f321e6c3c5878102be072c07d445789f62e242948b2b1b2230bc5d88db31b7e375c6e88379029207b405e80e107f205cca35873308ad2cae3418c311766364c88e8db4964713ecb1984fb15162a945a18b23165607ac095868b166614a459d86ef07f205cc43993e5032958ce3418a8d154e2c9457c812b02924f9c0628ad8a94f0f4c800857d2e9d4eae8229365a09e0f6c8325051878216ec0bc4f23a0d641441ef83db1e46011c82343b9817e0ee2983c19b280e4e5a980cffd05ea40da63ac19b272e07ec63a872b0ad149fe33895c2a003176c1e94c758c92066c9cb844d0ec2113c91d80810662154cad28c75069208b404983d320020c5418e87510c2618f42dd927f02f2024c983930126ca1a0c68882d116294d9668982d1162d4c1e9b28683162e01e45d953019e8e0bd47b8527f889e10149cb86130c7a16ec22695a507a6024c0bc5001a72e192404992b9058a1fcc06e80e51dd25afc202836d200249fc3418bf1158201ec375527f957e2fbcb7386eaa0032dac3418b6c98eb066c9cb86492b4a11343b0844f03f6154c954900125720b1463a83c11dd216ec1b6940509f61d8419880930fe6024c0bc8c8716ba2f8c64d8ab1223b052409580bd27cd42c66c496b2a10f344c3418d10a00308e4b2180e903ce0b1c1b18ee89a831b042654d3b8722119c9c4419b8cb65014b0e928303351f8e1b294a6880b329c3418ca885ab41ec17b911c8337154c3248761210e5014227844d2c6648ec04082af03360b5429a872327461d442e59313080a049c137831d069d049e32492b9024e0b12202c57f0b1e1a14ba6823d04e60d1cb1686c7096e1014b1a90ef2df2450a342c5870afe181a16ac19b280a5874324876103f6113c226963324760204157855306ea1edc0d2852d036e4e8c98080e50d0a0b1416a82928d0b09bc15d90b085ab161c2bf861f26262e24303823d04e649ccb1a85af0fc5066e2a986490ec2421ca02961d089e113432d923b01020abc1b6836f03364ae416280dd02260d9498982d509f61a143438683260e34846048ad91a5a350480080bd07f2549c2db93ab1a763fe216ac4fb1a3e34446a38ad7180e1a2480095270b6e4eac7ca8d3b05a9066e1b785530c921d8484381fb089e113491d80810c66066c1b182bb03cd066e2e8826f2c660cc432482af058e49fc07485b70bee08e4a42920703361a0cb2b8d108337066c56c56bf98e61a0c6385087a10e0d741b082c5058e172c13780e92955421e33895d12b860b9401082c506320a4c30f8750911f19c417247e3ad8259ea202c5af1a750b5688882d50fc6223c8438ffb080a452216ac2d500fa0b4a858c5d1058e49fc074932504720c743a8500183da02f480082ff03321e6c3c080fb216203fa800d60b20012e265c4868b0d06) (ReplayFast.packedGroup 6 0x28daae2c0ed24f955deabb9167023a0512a6ec3490d760cac0ea92da911315f42c485ef2df506560b881ef0eae5714436886910d622743fa92e11112065417782f729b95dee2ff973eac17502cb9181baa27b582c89e57798e3e1d42ad8d5b10a8d5dde2dc9760aeeb10f41d45773a50211dabb8d66906ce4c9aa10d42127ed4d6667f889919e545d60f7850326fd0f8e2f183e2a1cf146c0f7935884c345d413090e6aedf1394383576d8e42569286dccad196e436c5f250bd8a2e144466042d585aa42f2bb5c7270c795da655e87fd151d184630886130ea15d9e0a4833d29bd357e6b68d5eaecb0b141b78d70a7ff16c49ff575f8d165d7abb1c66b0d4942ce86c908105ea42cabb0d33b0b36185c163575f8a2631323e7c7cf21015d6ea3b8d732eb555862bf9560aebb1f8c3a8575b82260b12bacd13722a2121484057418cd611dab8ac68f0d2a166a9ffc04127fe0e7ab75d47702255b9635c86c5069d5b1682f848320d142de1cc85c5216d5af62eb86b907ad5ace2a3854309c612c2a6dd4db0a8d565e8918542a97b129cb164d718c2e52f21e4c38d079235c2abac03b225f168c2e295f8a1cf45d4873824b225d45d612b9174a97b3ba414780ab05915296323912680130eb400483aaa8e71ae426454458c2e5422a18c6992e7d5096a129431155201fc53b543180fa01ec5aa542598c62b2403c8b74a0371b1480d51afa35e0bcc85650bda17a44fa9f4d1f1205e0a848c643b987722b225e6c49917994cde0179574a65b18742748414a5c710f459d52b18bee5d0a93fc0ad0882104281bc52d027d312e274971e97b708e49a48061058d2f66252972297ab565c21e83af001e0044aaa83d297a310f41e94bcf87da4e8a5e6c66b1797138c23b4bc984460b225e1c57f2d652e9e12e96c4974b106420f922e973f4cb434f428785620a1a029c2b100a52e76271952496f70ac4b5e4b518b1216043034b4f819a5d52491c557286110c65c18a8b05a22dac324843106e602045ec900f20b22d441b789230cba180c5d3817115162f645df84510a3241049d896e50e5e0a04a5e879492472e7c5d382db20b22d44324872b177e035c28c90371dfe223a490c51726b110c6545808117b207d45ed8b8305a22dac2188b5106da2e9c37893dd177d10c65ed818d11464b8c5ed8b8316a2146c82c900f0c924ddcb72819917aa2e9c3ba8135179e248421886c70be656949cb44318aaa146c32492810861248628d846308634d741fb8bbf1146576c21842eb8ce20baa423c4c102b1210625a95ed096120a625187fb8b7a0eca3ebc4c307ad070623e85b12849040e0228c4a81fb03f40e081028f2f0de40a487968f9f454c24691588c5f4e5424a884710d517069ca944509bd0d5620d884085572a141aa8b6316f6083416882ab266e2d3a219c20d1e8d0d565bd8355179e0d34a8181d70c020aac490892301ae2edc2198b91272e5bac9cf82272e820f042dc86e6886710cc5e682ab169e146454280bb06aa2f3c30080df059a52dc8148bd10e521cacb7e951e88670d545e781fb0866540c5b14433950a02045c8844f175a0aac5a7823d00fa0b3c0498b7b0176035c78b4355950a0aac5a78b7b017607b45db835501022e4416682cb0ef61f44417843316c6530c2268bc3285e4faca168bcb05020a0c1fb8ba50e0a4d740c493e888672a141558b4f16f602ec1aa808117220b3406b823d150a113c5d6809306b301f478b435585562a145a78b7b017607b45e6862f10de1e041aa82d10206541c03e8bc308962eb21aacbcd05562d3c54281ed0c5e21ac5b18b7b017621bc3c082cb1722403c5ce83370d6220a4436889d176e14643ab80d70da6177c9cb862508660d5422580ed175a4ac41f0903d04da3c821aacbb705562d3c5e68519150a2dec05d81ed0c5e21ac414886f0f020b2c5c8886d113a2d8c8078b9d0d620cdc3ab86d30bbe4e5c31284330d9e16845e1845101c20f64a3385c128b6227a165c2cd01be03fa15ac2f722310ace3909714855707dca528bcf2a062d8c5bd835906e62f44a528bcf03ee540c5b18b7b06fe0cc496d8b9d06da2e9416d82b3172208341558281056a52345e585550c920b1493f9108856b0aac14094a5179e0db45d281f725b62e7416d837f06621fe43f7947317920dcc5e8950316c62dec1598b910c920b1c16281e1251246da155c37317a252945e781f72a062d8c5bd92db173a0db45d282db0de208341aa87fb0f9e0aac3158bb685671bc4165821705060acc1aa873f0ff61f5c15a54fb8afa162435254a586e62f44a528b9d11320db45d254a5a61a2dec1b98bd10d061b24350834716c6083488c835985a22a12159c6f105060acc0e381cb06b253ec1884b97851a02ac5cb42b385061bc415987d50fa61fbc3fb94a50621459612082431ee53e7e7cf9164a4930d2435d86e4970f0cfc1a18cb4923b49243458b869237247448d802a822304440f357578b26161431e51f98412467c4d850bd85aa47e417990bca47f44dc7dcc5a31f71486e91f921aaea75214b3b9012aea319243a8574f8c020d2c372570d8d760caab7dd3730cb95be62d5931f2af12bde3208af6adcf30d46f5851b1bcd5b2e10180990eb11e9610087a4aaeb03d4aba4c4d8eaa313291fd247090648fab43c10b090e198422f53e58102)))) (q (q (ReplayFast.packedGroup 6 0x6dc25842a78a565e52067c2a7019e0c341c0443581a2467a186c3070b061924040830d086a25644998901282a256ca81951f03ae1cac1e0939e886b160c2c881f706e60db41bf8127273a1662186c01f0b22162c11e823910f2007c2c5823d04724ae40eb837f002e165401482e7061a24049ad834f027601e43f986dd1f290e0606782a70b0600942c88381086a24040dc836d052610dc4854561863a08e221ac7ff07030c341c0856111da4d6c45b88d9069210d246cc01700520dcc09d893300f20cfc79a8f4b05fe1ca47cd48b786e6256a2b0c381061a07c427d838d072210d4a71900f06e625444998343029601e40b3878b10da15840408958886b0dcc49f4381861a4fbc2ca8583086a1b2434f88ff0702403c49f89a10b0600942c881b906da0a4c21bc63d233d0e061a186c926b60e044d0896d069e01e41068f4a87031d4c1a181f109f60e341c894e3070201e44998989116e26fc4c38537131d0e06341859500520e341c78e331f6a3eb47ac81ff0702083449981b706da23621c0c381137226cc21b810691ff0d0c0f893ef071a0e4452789db13fe0384a71900f14ba26540a5807905a2059c477d3c70f1910d621a88eda01e24fc4fe88eb83ee540a21ac30d26b610d403c936711d624ca21ac43512662644475c96d11bb07dc96d4435867e10d41688432886b1654014893b134227541a48f4b036e0db479a82e905e63e1a067c2a7086a033a46cc2e91f2923160a4837927c65282067c30d03da4fbc2ca85830b22162c06789b913b6154407088c5201e268446c8fdb114621d446e8797121523761c7839102e605c44e4935d134923664ed818d0b2a160c2c8858b071e0e444e583751fe63fb49ae8add1391231618680cf09f6231405e89b4918b259c9f789b901c2276c0f685950b0616442c580811fb61d54a3380791215033e0c68025002e034418693ef0102033c46294bb131d23160c68025002e034427d88c529762612462c0bb03da160c2c8838b071e23141689025204652e4521863d083640b2462c38f07222654451886b25c24f149bb897126ba262a067c081061a02ec0c68025002e03440f684fb27de403c46c88c5019e293c48f8a1f0eaa01ec4d581c728cd231652488c513f523662c185910c064eca462c929118a038400f838b002e0e340468a2b00f63c6c07d8f1d07b61dfc792878b0c02059c19e8a6a819f07b406780e1017613ec1c783910eaa228ca33886b25c24f149bb8b23272e180c466807b11ab24949ae8916919b0e3c1c88a0326ba289a067d00f0102160c2c889ff14de24bc31e8649272e547c2ef8a710eae0cf40674435854e063421a48c9a70a4dda21ac0250b2210d41bf81d706de0a4c9cf44358b2223241b7872b086923260128591071e0e441b7872305265e649bc939e918b0e341c88149029627eca718a5a861b0c3404088f6861b0c340128591002e235406888c50526467c3958374918b2314435830d11920dbc45188fe918b0c3446488d507220e3c9ae88f302e64b8427d9141018a239a186c4fb061a231447d837306da47ac47f48c589f60c340fb85912a06166443cc36d024d0c360fb830d25b623ea186d00f119a0d041b988ff118a07cc4df42a78b2a160c153808111ee252447d830d201e233443c978506e623cc47f869f11aa1404341820d22b921e64a488fb061a231480788cd068a0e341c894e311de052c04088f70eae00a41c5801711923f0caf288ec861b2364186894911f61ac404088f70eae4fbc47585510b2a00a41c6838f06e65e5446488f30a0658a41b788dd05b621e48fe843724010c3647f894911f6020447b85950052160c1c7839123d64d741b688f32f1e2324173869f03de1a0c186915d05e648128f5c8d9113223724a4c649004a49bc4a4834d119a4d6c2cc92b9254a1fcc0f286db2eb92526937808111ee192400f80250b22162c1bf81d703ee4e7c95c88c90472547c8f5862521ce2524149526f8c921654014859106921aec96d81d303aa075c0ec94792e1a4e7c3a8962906ba1c1a8f5c38f07221ba427888f30de61bbc46e894986de23fa153c94906e649bc0fb950323d60a9a9cec63d086949be98697850b2a007c01285910b1619241b682930e0e049c1638239063a4e728f5c5950b060e2c1c8869f09550a9e153978503ee165400f80250b22162c1b9864906da0dfc1498707024e590c163823903ba0794bcb42a7af0a07dc1b99503054d10d69cb826f024d0a9e2ca85830d3a00942c8838b002e0e3c1c880d50c7a5e0408f8a39148628fc4da85070d0249bc21a82a723d52526012801701a62522837d30120dd46ae8d591eb05ea444a4a4c9492be62c8cbca872106de5e66014801f004a16442c581270526062c11c939f03ae07940f0837f2f2f0c749c65795871e0e443b457918de2439a4a4c38b071e047caf98949130226d4a5dc20d297557ce9f7979127de160c01285910c7a0dbc1498127273e075c1bf826f04da57cc9f2579383ae4e7abc8d3970c064f92bc7d78f0a1e146c530578f92b214044aa578daf1a148428d8a52af1b253c2898958af1714b4bc253ef8ca65e2a429c3b710a64fbabc5c38d071e03b4223578987160e44bc3d25d2456120c9345785830251e2bc1c51d0a0a299abc0c38b071e047c51b577faa0e4fec9f5577d89fe) (q (ReplayFast.packedGroup 6 0x4fe2492c53500520e2c00b83912792579248dc6470cb92406028865c832b140c0ca453b8a5e5e52108c9b306e657a410889b30052007c01280170a7614d429789011252246c4928757181a25c2108c9b30052005c108853b02761ca49b44211840a01ac1a1838b072212ac256867b04220494a448164936726cc4b849bfa0ea423c17a909a936b0db409d49b3936600942c880cf0522160c00b863d086926ce2ca85830d3e0e2c1c884b1036e12aa3c9c6410f2526b610a93ae91ab0e3c1c888d493570e341c889f729c629124d2c06b040926862c180250b22033c148863d127e25c2386c70d10d526761db93f6932b0fe4973498f8d761b8a4c3c605249125e63e59110927f2a4cb4f91108f971f2c80a82a3230d1f2e14b829d204d1b2e0ef87508423084409e86c90b2a160c394869e842304f436489710b2a00a42c180250b220e2c00b83910d3e1a8c256813b06e20a4c99481b3233d083eb629044827b26544b885950b060e2c1c686cb041e083410882f305ea1f2c49f813d0e5242ec85c90c112f21a7c36e90d507b64bfc99f493f8052005c4c790d88f971b2c17987cb07160e3c1c890bb095a432486790d309a211f44c347cb92e21b2c0148017072204ec0d9893f0f96417c15191da927f005c014813b036625c41c790570546474a3e5c017005204ec4b886cb03660e2c3e59045054647023e5c38b071e25c4365820f0422005c014813b036623b40a0847b0742200c41d87cb20c60a8c8ef46cb932a44b40148017127e1b2c8ac82f72102263e0db813a8d971b2c1c69143071644dc2ca8583027a1ca4840869f0dba45544c785a30b8617941dd493f8d960e448a8838f22923a1c1c591370b2a00948a9893f08321f2c4c3883f2b5612ac41091572a8a4ca488086d9297e1f8cba84995804a0e2c1c7839105e20bbc1769081226e45248a891590d9604f48a9893f08321f2c41f95ab1042455caa29101019e52fa09ec4a70279091e4ca8253048e43ba4cad111048245aa4c8c5ff01210ca635d8328931f450c1ed915488c3153c2a68460931706640f69464931316c4a15498794a25e54a3c978514ae074c2b4978c92e30814012960112e126160fa96f292f316542c1847b0d4a16624b8c9b50b0616441c5838f11da55ec184492f87160e3c497923092db113c49d4309a9aa0c2490f8423208924ee102801f002e0232476d6c91276487c210904491c305042cc48b78f6e1a92365c0290716005c1c8847b26ae5d640a181b722a504f6014801702790c2620d88ec840b22dc4708a1d06121b2c1c5838d02f2196c9178205054a44da102c38b071e0c2490f838d02f2196c917860b12da08f44708fa1226e00cc2d5820492db0e2c1848fa10d9625b412a913692db2604470c30907160e3c90f838d11c205e432d96ad084641145d290bf03720362470c0250052007c00b88b7135a0c241c588e101aa02fc8224309916e0c2406789e10d9600a400f8025002e26b416688e092cf160c2c8957b250524fe1c78391229213448a8493b8832109c82b48ed8852415a184c309071a0e2c0bc86cb2c6a24fc476807112760f747b087ff25261eb462282a50cb65ab249dc8ed071a45f41c7923d071658d42d8893f02f21b2c32d96ad054a182c20d931f188923b649f838b071a58d40bc86cb116e160c1c7839111da5d3436e865b2d5a0a9449d83dd247a486c894493b871e0e447db8faf2d1e3f02476c38b071a58d42d8893f0d960e3c49d83dd04aa48f490682f905f60bb4860924723f656e41ae835111da467249dc38b071a58d42d8893f0d960e3c7d78f9704a60be417d82ed1e763f047c695b906ba0d447b588ed852e4c6493c4309803e162c18388ed071a0e2c2ca830700520b9cb1a893b1f1a0e3c7d7893f02f21b2c2c1830905ea259c7e0493b871a0f742ca830700520b9c8fd838f247a00d41c581790d96160c49d830905ea491c4b3c6dd0d46196c23d96ad054a44a249dc30712750c261c6896707ba47ec906830922f9259e7c68f9706123d824acc4b10e5212b24a8c6bb2e9d24fe01a80411ea1239e20e90268d97444445b8f7d07160e34b3d88e707221b2c8d9827505f2429449d94e3144624fc4a4c2fb23c924fe1c791d30722476c2ca802905da46a41748351119a134422a91df094e288249dc01f0b1623b6067823a8d9722dc7be838b071a59ec473838f23a60e448ed85950b0623b449d91a905e642941a389f505b6233426891df094e1b2a49dc59500520d1c17348ed8722476c1c591c1002e479424182f505fe28848d490a5272212aa473c01f0b06162c4bc91112782097412c916b23c246cc9ba94ab0dba24ec8d448b787160e341fa88ed116e239a485c5a92c95239e32d88e71216478a49dc2f523c922de45b823d019e4e1c038d651047e01c2476c8b711da24ec16780cf13c524ee45b8f7d00f223b4014801f004a005c48d48ed916e0e341c583f511da242c32d91e291db0b4416788ec916f0e341c583f50c0622da499c5b124f124be834841d24a9245e27d851709fe29c4bca8a6292170e2c1c788ffa382106c8e948ed819e267246cc68323c922de1c6838b07ea259c01280170cb6035494148798e8a1b8a3ffc5c92a2116661c58391086f4e0c91890d9090a4982130c62521ed093e130824e87030e3c1c89364861b) (ReplayFast.packedGroup 6 0xa6a4c8c0a70fc526061f38bd492fb005c157829b271125c61a18c1c92db1d4c55049698ea6340a4b3c1ef26fd1c4619b871092bf13fc605495b83de3212453c755114d25561a18d8c926b031449a494f8c3635524a6c5110abd1c4e3aa8712928f1d549a3408387be020a4a1c51f2c7d24f612b969292770cf4416492da7625a2a48fc5970b0a21d636e869e8c5b16a43164797938621d480d8797133d245e01380150275243e05f894691f7243c28d88fa921f254c280895691f7143c52f48f78a1e5282479c6e90dde1bc4af08a0e91c3180c04648d5883a00eca9b43298416081c19448cd93a622644d1432986920ca245bc01d002a022a454c8df00f22462427c24d21dd10d60118209002a10d239fc07d00fe230a38bc5970b0a22da14dc29b0e2b081c10492a48e07213c45445f58fe609e44be45e98412467a2e4c2f303211666095832780f2059214dc99905362774487832713d60cf42e4859913be0b6c44c96e113de1fb41b987e7127a04ac1814327864e25a4103801e864f0a6c4ee859913be17a4193823d0be90c9e11e829b13ba16644ef834f0bd10a6e2e4859913be165c1058585040e082480d89e5064e0cc41a4834713d625a4357870313de1a7c37887532cb6226c43e870f13320834883829b22311c0e4cc890f0416081c80d89e5064e0d1c4b48331029616644ef8027041200541068373127a04ec095907520ee0a64b3643278416081cb6083268bd30b6c38145c98bd227bc34189eb0b920d342fa89988b931724986893c8e07082c199820d223517d64b4820d0b32277c105801d040e00541a489dd05b64394884824904963d244c891248bd317241b9893c8b93243c0c6867b0416009c1048015025604ec4df85c9133241dc14c93811f9d1726104820b0cf626fc17a8999052e42722ccc36d06de266410493812eae467a09ec1890279165638b872f0e290ede1db882f109a10ec39f962a8b230d34049458b8eae584a2c1c0170d2e1d142fa86de8a7706d405493048a73195cbaa45098b8a169412285e888ab16c42d1911487231adc2ee438f802e1bfc3818b2a871717243d243818a12148428a8e1c827b082c104870506d5034e0f78519017a519a067d025237a10a48eb409182ba3df2014c5ad073d009616a92092109007e1a6860104ed005e00b80cf0702034c3648595005204f4173834d23e5005e06780170122034c2ff801f0b1608e49ad87f2802f00941c58017071e25c406a898112ce23b2048c01f002e0242067c0d306920e04012859112e244b4067829126110816359845481230244102438d8c021b821c0c0cf01a624ec102935b0c0a0cc4069801f0b16492458c432d81760a0c80542a7a2ca3e7a108c6bb0659034e0698211146e08442ca80290b06005c35188e081b31ac449640d392b608444b6859912da034c4ad88f70a7608442ca858307160e3c1c880d90d3a0a9c29e854726ba2864340894f249e489c9b58485036a433206cc0d312b614ec10885950b060e2c1c786a301b21a1c91340d992b6034c2c1859504221a8c153838f07220e04927848f218e036482a84290e5649321c0c38b071e120c24290cd01b21cac49742a787160e3c1c892212496120c92c40d9836a0362069c025002e0e041c682a72f16034c466438d870211344ad853b042216542c1838b071a1a7429c868116465022466c5830b2218f4479453994ce0fe4527438d91ee0e041c5838d11aa14e448b88f311f60fe44aa89c9018a113c32d93ab1199245e29c80d891f7113429c894d07160e3447989b9018a113c32d93ab143d23ce1c5838f061123560128017276e034c48b438192b608441c0859989f62684bca88fa870323dc1c7839111aa4d74509859907220e3c9ae928b0702256c0b588f71366250a2ccc53b11ee0e441c788d526ba256c10885950b061a7450c86810b31235647b89a511e6247c1fc88d491e714ec4d289d512b6257c47983f92cfa26aa479c53b12e2033c4f3892511e5275653083f914912696225893a92bf14ec4d29256922f0e2c1c788ec91f723ec28e891712bd27068f4835523a926ceb52853a934314442828a60930b48cc82484212445256e108895b14ae23dc1b78a0a92b71c244d0494f871e2c8c92d492fac0a4dac913842320991666bc485470b3224ba496c33d293d16660da8598922f13ecbc2978291f723ec291851f14ad23ee5218521146d23de4d088f707224a2c06c88f72f2a259c4b848f792da14ec47b8a6112e228e43ab96db06e6255247bc8f70a7608443ab88fb122e14ec10885950052160c1c5801707220dcc29f86a30286498a492c1f528d202fc43787810595245e51b89c12db60dcc4a748fb89fa5df247bc21114a6033c4f4802506a2164414a8a3d0a0a16542c1838b0b16005c59e8a49089623dc51583951fb6035405f964088ab1154b8d453b91f625c429d8a6b147e084452a851103ea157c4378781017e0b2c4f0453b947e1134525821114aa0e2c1c7844f145e0e5429d978b2dea298a29dc21114aa113c517839511f600941c5801712b6034c6b44211936608444928211147e084447d89851496033c4f6892d03e226cc29d8a63122e548a4c2c21111f6033c4f680df125a28fc2258917145e275403d80bf130924964928a6a93c3033c4f649db82564c82494c5e30676))) (q (ReplayFast.packedGroup 6 0x4b840cb4023804606f400a80d1053604cc0fe820903ea04a449b8941059a04f41b7895312ba0984a70412983ea0a6c094832d01760b2c3bd877d0f0220bc970886f11460ffc5038a17141e50b41fb85c10a3228122e0c6f9228206640b5813509ee14bc50443ff827a0dbc532432d934604f44e3412983ea152c14d80df06f605cc281832d134626dc45f836f0c822764451875529c21bbca0d951710d217048ba860b0f561a24094432d83ea0a6c05d88c9059504ce0fe81bd06b20a6c1bd88c711d222f447a88db03de15440718641027a23c40b9850311a20dbc47e88a30eaa5384377941b2a2e21a42e091750c52189c3d581298cfe279c1ff81330252171c3d241fd837a0d6414d820b004e008c104801501a207f44cc832d118e23d4468871318f60a0c47e87270e6604ec87c82ff21290cb614d837b0416081c06f82cd126e26dc4e681ed02e2154400f89d3120e1d5cb2a932b0f2d07f60fe81bd06b20a6c46388e911ea23440f7817105064fac3ec87d310e21fdca0b872f0ac907f60de8359053607f452389cd12ae0a0c0f680bb27d64fec16541fd804606f400a80d103fa0a6c104894b065a26da0fec1fd0b9324dc01380150276241c09590a483fb0a6c141977f0176243a0dec359053617241b68373037a23f44ec8a17149a29b4141977f017e29020dec36d0b920d64011829b055e0074077837b041607f410381bd0bea291c46089cd1422190414193eb0fa61fdc57182db13f2406c1948a59124e041c53445f586e60db40fb829b0416081c2fa8a07134622dc506901b13e2233438b86b1142a007c4b78217041a438a466c2070416406c4f885570dde23cc5078a090302079c48a8147066a135a45bc36d06e617d45038597004e008c2c984b7116e1c5c37486ef141e104c9ea88670a624d3245bc6af0d66285419489f08e2f0a6c32087550a960dec3d588692a0917d60fa86f10bea26dc9ee8a328beb1bc43aa854b05360dec10582070c8217d43ec887727d60a0c38b89c32036267c22b894f003e258a38bc5970b0a164c2c686af0d663fb4194899e8beb1d549df41bd853623a447a88d111b61d54378828327d61f643e988710fee505c0de85648b930d6414d820703ee0db41b9899906fe007c198834708ae0b3447a88c311f2598c46b445793b223344cf435988ae17d41ac85850046164c00a80d1089e104c1d785c9061247e22e4c44f003a081c00a865b2a350d664cc829b0e2e037c45b820b0046082400a80d106b224c44c1896303da02ec07f877b0efa1f4497093eb050625bcba4816b1fde172480f4359840e08243f9844f0cb6467c8fc8937135202f41ac4717916e081c10488cb0fe6196c38b45f588ae17d238bd381233e23422fac44f0e2e00742c683d311be16142cb869f040e17d430088e3918a09e22fac5f5116e238c48f876091c700542c283af27020824465893112ea02f4829865b233e258a2fad381040e47e432d85f491bf081c2ef88df0beb23142fa48df802a16141d793810b26008c2099757227a177c1038209233e231449e827912c5231600e801501191c5e105801d0b0a008c2c9858d002a245c227841327020ebc1e982d520fa1c5c462908507b6237c50d8a31128a148c05e906e918b196c08f91f88e2f245c22787170a8a04f41ba4717841613ec00e858d07a641f400a8585075e0b5414d8597004e12c429484790e2e521406f808d1f2a0f74512894513e624642a6817303da231238bc29b11c6231c47488fd11e217a6596899488af164c011841308ae161400a83732eae1c5c2f489b113b224bc3db83b2925f24bc3db868b13790b662dc82d8964716d43524b1980ce431256ec50f2e492a8605e92d494e302cc310829094df08549a885d1019929ae2808ca28b8305cc0f785c094cf16d4250866b0dba1a8a531c4a12a65298626294850d7a0b9a52ed3c30b7618546084a5b8216117a52bc58d0b0a181a52ac65d14a71d2c3704a518a5215a40ea94b08eb7013408b849f02811c0e3ad87fe8bdb174410385b5258a5d542f5c61f061d15ae2f6856b0bd5174e2e99730840b1c0c1024017802e5d82527c0172eed292e00b97149113005c4444a49802e51ea159c0170565291600b92b09487005ca184103802e040a34cc0170d3128fe00b9656947b005caf146fd802e1bf251cc017260d28de00b96fa830f005c0c34a2f802e5cca515c0172e8d05f600b817c944f005cb784a23802e5bfa510c0172e85287e00b9712943b005c59543fb802e0fea327c0170c9d286600b95d89427005c99d4a0b802e5152501c017272527fe00b937293fb005c82d49fb802e4cf23f6c017262d1f9e00b92de8b37005c9464353802e4a3a015c01700550c3e00b859a860305c409581eb0d62052416d830f0fe21fb43ce87e70fee0644180829d06a527de7e882ff203927d67f8900293df19cc272847893db005c962861f0d3127ae385856c856b0ad488449e9840e42c248fc207123e42c24f3c20b040e0bfcb2749e58416081c845907293c70ccc19f891293c300ec7fe49df8bfe5afa4cac50b132924a6358892893bb107485749d58aae5d524e4c6f9244926e60208c44929f0b3cba2412f825e253a4a6c1f3129924ce02089328faf175c3eb49b38c922f224d5c5b11f7126962a9975093431ad4b9d4999abe2) (q (ReplayFast.packedGroup 6 0x3be426f82a906fe2ef4198970883c7014c05084d50b720a24281850f03c6163cbb541e38aa628ec0f183131b2d143e3a481df06e20f041b541e38b721d240f1874d06560cbc10a8a6f019a280c43a43138aa634746d385551be6155c6f786b3029a523416d87f91cee1fbc1069329062632cc10a801e8a071354393850e89bf39fc2688e8289ab0794144c0530142154c2aa8559226237cc2ab91450fb107967438ee11e15028627d8053051207fc28784df0aaa197c05081e51871092e1a3948683cb04ac0a5874903b215540f2872d06de196c6d2837f043e05c419896de83cb19ec34b86291be9028602982890142143c2aa865f09be140c5fd81f302961d3c0f281d90a920dfc1b7833118421bcc0bb84d50cba1c9c3898c0f273e0b247748011004204ec79f824a8e270ddc0718ae7282d135626f850f03fe014c27d87490aa6177c32d846d0e5a1a5c26a465fa86a2d32144c65f06e6014c2aa82890fa607940f181d903be3afc3d287130f2d1e961a687a48fb33b942688ef08fa7014c3ab81d90aaa1f4c1bf834706e64f4c2bd86af03e61f6443696548fb32274388965b1b351f4e3e980530aaa0dcc3cb47d38aaa014c1b987130511023e021957f011d1eaead282388f4b53dc6fe4797996e1404658473f8032023a38bd59b25e6467a389c20d1d0d197e0ec93b88c5307cc1a18e0e8a1f014c2a985550c4e37ec6f9850f1875189e2398c3f0a0230e22c9ce551cd915ee5e08501177511ce281851b1bed0b7e1798e868513346c2808d208497092c7378e4d05ea3962125c4731d720bcc74641ff80a6155431381ff0a2a37920ffcc3909fa30d2050c0530aa615542ac8ddd1bbe140c6194053814215642aa8053081e3b92050ce130142106420f874f1daa0fb432e40a18842391c32d8f032b160f6420c838704960fbc0218ea11cf658240ff85a504ae3a5c2f3860f01420a5c43f92a30af64a9c32f828906a20b7c37582e91d5d092e20c824b1dba0f9c766424b8cb6014c1da83f50b76589c31e4097801e55fa029c6290c2a3b942108e470c52185c74d8ead0c52092cae0857f2b3a515c1f3804b0cb63b742c78e2d0aaa155c37584791de2015406a80970aaa155c3758479070e13ec02992af1cd1014e1018f03024a00c408584af001a03343dd8052849710641c386290cb63c0c30b85870b1e155c2aa8e971d42080c0508e1304961bac007802d0092010c23c93151cd2388c73d8ec91d860154b0888008497106431486171d2e080c75081e5273e196c2c3858f0b26280c2a985570aaa0f6437580d508f2006476484d104963b5c06682b11b0a145c6c3424b870e3c0cac585870c12168433087a910fe179c11e8257049608dc87446298c521c4c38b873f1dda106476a473f884a107c76347178afe164c2c7929b146d1c4e3898e4908423bb2389c42b083e3902314c5550ab24bcc783842b1c8d189e2a985550c4e312461d850518a5189e2a98555101a250c6f344df989e210a1d6c3ad0756003c2be83d2885f05cc1fc842f104e20bc42c84390e76137a2fac75528211726359971a8b8f004497c45c18086514a2cbc1f30256146ca514457acee521204ac1ad012910d624f845c86b329840a884c6865b16d436e8efa854f1d749ae413d856e1ceca0b41298c56027e0fa8920804702eca5a401d8046112c00e972d013e04a439f88a88253232c4ba807b1205027e00e82a713320d6200ec023040e0074300844b11c5009e21591c6803b0cb42e385970046007410380150896023413c85df0b821ac421a802711864fe42268926804f008c22582a7004e005404f807b027a04ec0948944827b0db41b98a01113228c2094c29b027a0b344d4409f813e0a9c14d820b004e082400a812908ae04ec463812b137e0ac44f2445786da0dcc22b4435854e0a6c1058027041200547ca835902760dcc21a81b3059a1ccc34188fc8b83005400e808d054e0a6c1058027125623e42e08a2c813f007400a809e865b008c00e8015068e112c19645c7854e008c14d820b004e007400a88d71226112c04689f30b8301ec7ca835902760b3421a4597803a0054198809f813e2384875430182e623da094c331068e235c461812911fa0dbc1b988d111b60c044634129854e082c013801511321a0c46d911906da04a222bc8fd1132236a21ac37306da115a1ffcfef203e0bd48174359841607f2165d1bb22160bd48d242a78b2e16141ac82a726520ffc34f42a785960a9a1acc2a706b20b2e165899886b30a9c14d82cd06b2008c3238597040e4ca4225865d14ae231413a8347120e274ca0a899e86b3008c226829b0b2e16142c9858d11ea0b347ed42a78b2e0a9c16593290b0a0d6434f43ff86e610d4468435986e610d42e442cb80460b2c22588c4854f008c3238597054e4ca432e844b14ad0a9e15388cb0046191c00e8015065225ac0458903066a0d6432e8727089a112c4c9898d28a225d21acc44b0dba25d403d8f72854f008c00e8207002a27a42258a57011e0ca436e82a713c6442a165c20705950cb6046809e859709e436e827484c307d407f41fd9e8e52647b841bd82563f4a09ec20b025604ce856909d05ea41da094c13b235d03460a4814b0e05008e09981fd037a0d6414d8023139a28444ab80bb027a0dbc0f682cb14be29b43be817311f6) (ReplayFast.packedGroup 6 0x48c492391591f824364042926a8faf09fc13c82250446089c10a8649055e0a6c32e834d06fa27a422589f10fae0acc4c883650fc629341e08a57101a281c0088021264a2984298966494c305040dd84e513db10dc4f68a5f966a2ccc579889916011f5e4f482bb03ce1924157829b09be1f5c508c36f1422280a3ebca570fad27b646b89ed1f2929661fa844b26bd1dbe32482af053618ec3b74a578b760f02529c179161d2936390836506e9291e2e992f69483121424790609473046c9a64a339fb23fa42418fde9463123c246922a8d87174c1e946bf8d861afc18748058dfa19460c384f683bf227c0ef88048c9b0abc14d86510c9a1a64b0c4a2f8c3a137a516c74f0d4528969b19652942f1b6426f4a15898212aa508c923140d283e7a8915507c244da506c2d51f2a0f848424a0b9ae20b12504c617061d281e15d89e91dd2079c502c02102b1280689b91552aea43ba4fed03f054644ca4fcd10305323ffa3e5c7cb1ff60a6488049f3826205924f8cb4f265127b607a89f493d72d0c59f8465154927a61b180af1dd1130e39084de80cf019c26140838076254a018c03101051bd631e86f5061d1b8651086e093cf031405f8a9693cb4194584904493c75974a8f49d98c221fdc31e47d78fae0fd24e9ca532a3d15862ec8560939b00d44a949c7a122425c20c9092938719c419189bf8c220c3a4ded35f07e926de00d8a2e932709c44c941af8c92579c4c141a3835e068c0f349a987be4d2a185c5b90615268e2dc863d125718ec29c87191255267e2dd863c9333170c4a9499380ba3f5a3b7ca210aa9021602085a52ae2220c3b7880b2c4a02124c1c04b01a925be18c88e892d7012cb04495d8e9e0c3a4abc5c7297d254e2d195f892974b4ca5f494595620b3463b4943808658224a0c601266a254449ec593047524be3b980d49257164c18749278dca1b9c2dc8a20921f045401542b5921e0ad2490c5bd093a5d8a48fc91f026204d4539491f950a04ac54e49198fce1cb217ec2f905fa446248bc7210b95245617c82fd22b1244e8f2911105ea46a2487c2ff235d241e8c291ce91fb42d483c47c78f8e27aa47dc5750c12117c267841691f30d4c26348f7852e3f4247ac6b921d923ce154860b2df123c68d9912d047e45ca474c67105cd238e30e841691c31bf427b48df8df2062a1c7c38f09bd236e88890a505e646a246bd0b305fe0bcc90144c38986513246ac49d2b192346a4788a2919b053c09148cb8c024e5a1f1c75703ea01f41f148c994724012463c40b0e024de422348c58b76005a461c35d22cd230626f80532da522fe032806103cd19de09086772b4122f63ab96d1257a5d9a45cc57d0b0e164c390863c916f0c7418d87ed115302bc0f3488f8d765c3a43dc4130822187427a45eba9ba1d2433885ea90eb51047a848438d3a199e33386690cb2137a413c4a3179d014e0298b18903f014ca2945c180a617022f6c0530bd9174e02985d28a73014c29c480f80a627b2406c053111d20060298d5e8c23014c30847f980a65dca3fbc0532ef11fb6029975c8223014c08847d980a62e5a175c05305d51f4e0298f288f4b014cae8477380a635b23a8c05325011d3e02997548e9b014c81c419b80a6066a3a4c0531789172e02985ca8e2f014c963467180a619c20bfc05302fd046e029811a8e27014c50546f380a64c2a359c0532719197e029880e8c4f014c4fe459380a64d422acc0531171155e02993128aab014c3f6455380a64b122a4c05325991506029881e8a1f014c95b44df80a61d420f3c05303cd0996198826504be5a52196cfb11f3a109c78f42df80a64a04b0d419d80a6067495b42a580a62c641e9429fa9a6189a10fc7af03bf4a8cab841d980221042066c501036e1342029c2df1d6e0334734811500a63bfc0db81df1c5a3a1cade962d09a215cc23d84a51c8e3b3410f82a50a023b74749829f048607620efc2df00a63bfc0668eb71cd204540db8288819b033478582ff1d0d0336743832d1e06077c26f80cd1d9a0f8471640cd819a3b3226ac2a90852564a0efc1df09be3b320efc32d1e060e4c06683d92b7e077a066c32d019a3c0c12284d50a1e014c77f95b51de212140ecc1d927fd0cb60298eff0e5256f416f832d1d6d143e0298eff0a8239a2281c03b073d14061378fea880f1dcc46a42df85be101a26fc05310f63bfa26ac0531dfe1ca42a985550372150a203c4071cd113460079470880f014c77f85411d0e0bd47854313a55a20ec71442a58aae15642e783d6853f38b41ee8ecc8513011409d41ff862a0d3a0f2c50117d5078e5a08ccb05a235120efd12b1db9076670b8e46814321bc3c0826080a715542ab81d9228a078c2a98053014237cc68e855905124bcc77c84df054a3aa42688ea483b307942ab84fb03b2077c0ff829f2abe3f7437581ba853f078c2a9855500a602846f98d1d053e0a2614483132b36101c74582a11ce50c4e77c82a909bd0a7e0ff85530aaa014c0508df30ab24bcc26f829f09a23acc0d982f31cc90a7e75881b305e63982144ce491c76390c14f84d11c7907fe2a980a100a6078c68e85550ab207fc38b828883ff02840298553187607fc0f18d1d09423f74abe84d5062638ea26ac18f0b250c4e71f8e368513154c2aa8053014237cc61d81731a3a078c2ab8def03b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c13c8a47a71e08ea508d5a50c2618f413c819b06ce59a49924a0194220a5c151901093f30d9414749f593f20a5c151901892bf363c5d494151b65030682880c08c531a0c314450f8a1e04ec268895e93e30dfc0ea86ed09be0c8c1b549ebab8e24fa4dbc05307a926be6bf8c131b0238d46be495f804203ba4a3c00f2c7622fa496c8bf0465239603382792a9e05e244dc57f075d0b462c9819a85334b241eb40b78e46137a033c067016e4e7c07296010f95019e03380b727624f92060c95f05460a644fc8a0707be3d12033c0b72762019c168864901021974952939f0c4a226c10a822f03ae03941d492db06fe0c7418a89f10c22267c472873305363564060892c853708344fc82631e260a647a240c1855e0a6c6ac8a2b06ea1dd406048e58c9202dc95282d1273e075c1bf831d09be1ba496d865d042a27c418a80e51136020403395cb11ca3e54842826316da2da45af812914e92396324865d016e58749cf80e527620ea4168889b254a075c1bf831d0c22572c4cf92db042a27c418a83310102019c7ca908504c612d445bc9c71982356465f8cbd121232b244dc649055e0a6c3e6c6390c761c843d5c6bf09bd1bb63a2836106550b4605b806705a231ec32492a5273e1bb403087210f551bb616282c700c22932218c06104710b4603380b70c921974952939f00c2035c1b987aa837f075c0df42ad86da035a145c019136d02de05b939685030df445b421989be5af41fa41e3a5120fd205bc0670c2e02dc390836f1dd2006450040b98276235a05bc0672b4a02e405b40c181ae03045348a6d199227d45f740c18a86035c5f88cb703c62b0465d8cc7017614641fc930120b902e632489e903ee0db41bf8ee91ae2590c53740b780ce192430b863d0b7216042ce808114ae27a4312828106ea0d74145836509be1aa444d82d101721d2435c8431041a02dc5908aa31512148c0628adb252a0ab205bc2d10eaa02dc54c8a73153e2a5428b833f03e656bcb248c4d04c65c0205bc20d03de146c4a390e7114619fc376886d10d61fbc97087cd27e60ab406280c1016e2a0457888e504320cfca13443183c62a345928aa715f20cfc095851915fd02e61688067017226bc218833f13d502e60f18b43151a2c9405c8aa69137192426f80670102189444d87490d722b745708abd17da32cc5b48c8f0a460cd40a48adb02be1e64035807b0fde32945a98a4707e92b8606b973513ea2d145f28be117d2145c19a95af024a235a4fac0bb16fe251c09282ff13e92b765f88cb703c62db464880c50256146419a814927cd226e32484df00ce035c04095a50c4a2a945348add113627f42188cc917de3c9c65a49fd8d0627f41a18b692e422d1244dc6a906620c74bad889b086233242328bee91371a0c536965b09ee226c27d887d0b292b7632484df069e1b1c1bf84b703ae4ae42ac9289149a13447ca908520fa5c748ad4aa597e232dc0f18b6d01723332537c0e503cd29b63a98a6d17da2b746624a6dae4207d4a708bea94d32af45479721157d299620e89f494030abc14d86490c7628040934a4d8b2608e250ac1ef03da2af2500c4df0b261afc11c43598eba0d62033c06714021f2a508d70521f9281e7fb829921fd2806324865d00ce4a9410a939f03ae540c4f88223255e035c375836d05c6235a4e3c9c714020a5c5039199091a466a503c48b091e4682500ca012272123489f4a018916123c8ae49c7adb224744e38297210641ea47bc8f71f9d257e78a829713f259e4789442f8a1a10ba496c2af0536013c1fa84b11a7624b237fc74515c2184c042c6ff061d019e32482af0536019c04293970c2e18ec390872709be1afc1b78373101a3ba4010828911ad021603386490cba02144af92d31dd1257e04286490cba185c033835d0c9219744af863c936f003c4db495f8c9219742dc93e528ee0894046804511ad1f5e49186c1061d1f3e0e380d282074bfc2b540858c92197430b899f0102403c033823d055e0a6c1ec8087011202141f5844b2c7215f42c085b90226280495c801f1ae229240f080e506da0d741b291230fda565c36384c7020634ec3e7895f0fad280604286490cba16e42c0857d00ce185c1f58087201e0abc14d935506fe249c0ea81f706ea0d74145836509be1b1c263810311af42cc46b8fc522b11f3e46b87ce93db123c834495f92be235c7fd495f854602fc500484783e65d7a420c841096a1fe415584c702f2371c5c48dc50c52370a420c47b0ff210da3ebca9d165e2cc44af8b1a82834d04790408587824e5a033c649055e0a6c13c827f044e088c112865d06fa019c1598a1080cf192432e89e904f20aec13f837d03ce08541a689f10c2e1f5c1128223044e267c033836d26862034a228ee9140e0044010808527ca49f4b9c84b113d902161b686490cba267c13f837d03ce09e410a834d13e206dc0a08085142a137a042c64904f219744cf827f042a0d344f884ab0ea2118c38340678c92197430b899f13d209e415d827f06fa079c10a834d13e202043eb8331044a088c11e8a4d06ea137c1458067010a299425a88410962565c4234a658102192432e89e903ce137c0338617133e051c0928111098212ac27d817914ca30b46ea8db1115a374a532d161086235345d94a61952e2c5c53f90d71629021609f81791712) (ReplayFast.packedGroup 6 0x2986525961894bf007cb234a079a8208ea502cbc1174622645cd4a0184765db449e4979803e25e24fec01f27d127de01f907693e316ac7a04991868a0cf455640958b6618f200fc0950cb6007a2d0c04325f2168247bc8e911ad217e0f0863305910af60579630812b4a0c42f88f7012a24fc00f80a71322155c15e82bf1aad02564f8801f10be23dc1bf81d7003a17dc2f78649273e4ae42f58095001e5d2a4f5cabf00f6329a4a3ca611625217e028885f2bce572c00f929b128e17e437580d72c3a27aa4a3c85f00a2579cb10837d13e227dc4a385610fda24fa4fbc9f710bf014400f929b10be17e437580d72c3a06cc4f5c37306da2e7c3d288d690bf007c4f8868513d5168642f85a093f30d74172858f2a1127c64f8801f0c0627d413789f7a8ee4f924fad621250527c647b928293d312f426f48f781ae0db447b46238c460c3a4e7c0af0525119e23384c68493095412490f0938f0d7446b49b5ab5a150a4d7c0a7292e1fb24afc31911ad255e3798fd6922f16cc3428607122e18f24a8c95f1b61252e32d9282928b16b42d8966122c51a7e2da874f0d3d25062588437055523dea968a92910702a422348018e9e1d4425847fd9e4255cc82747cb8832494a3d4c74b0dc515ae26f80858a820212060d52d127d007e060856b003d0b3602182cc8e67288436f406784ee0174399401fa506007c060806712961f2a399c94104ed170602e893c8b3b187c4fc456b8086007c166d63b25a64bf442f86f283bf1c14ab640c3901a235a00fc051003e197205cc36d0519007e0ef801d07b2030403380b90d9256941f7844f003e4f7c92482cd124e0dfc127861703ee5cbc06b89f5140215aca2d80c2859b0304033801f06fa16844ab87ca82f716e429c86a4818727d42d1806707b203040bd8399073e00b4061803f0116134447b401f81720304ad28067010e254411d801e81731894060806700a2113cad282cd06fe0a8c0fb80b927be093c2ce40b980a20b341bf81f706ea074c15180c12b4a019c044808704ee08ec4f894bf0c2e1e9c01080b8859b0df41668067018201441a785a10f96185c53645a1808658ec2e042cd80a2113c151837d00ce03041f78089010e0d1c16687cb00a20a8c53889e9297e185c1478b8f004227e41b681e70276137c0ac84c127e226ba166d4c12c3a5a0495780d7096a0db44e38a5f059a36046ad8d831132353a175c6ed0e910a8e3a794ac852f0d3413f42198c861a6433e40c1920203040efc63906e6035c033836f051e1f2a060c0c10b72077c1e0863d0cae184c50b837f03ee035c3e5417b82f608041668bdf19022d5c05d8a8684032ab419a8a7482f705ec1668bdf19021ff45ab417baed229d2060c17b00ce08044e786572b4a077c10c80c1052e16ec1d7800f2e7e0f5214bc17b00ce08044e786570432077c44795a5046a1f2ca5f86170f4e35c40088021136a283210cd5c11289080610c806702f60f640ef888f2b4a08d436487f305d627d42b5887f1106202cb9787330b420f6433f868b1002267c1f386090b1e080414b82a305ea27dc353900c8403281c1c285c30f52080410190e0900328042d080290732227c96780c31e250bae0ef888f0cae035c375836d03660bac46b421983be019c2258657297e185c52b89f90032086214dc0191409077e45b806702f6077c1bf81f70ec220020efc1df00ce05ec02889fd053657043e5429b80ce05ec02889fd03be2ba414d894582f6019c06b86eb06da06cc3d28a0d210a3e54131894493fb0df430b8a6d069d077e0ef88b78a724ca20efc06702f6077c1bf81f7089e2006312825f0b3b035c57489fd1549077e028837d03be295c4cf87cb0c261854308961d01ae515c4c193d5036612bc051877309820b7a0efc17b00ce2ba440088b70b3a0f0431e8611063a0c643f98a6f255e077c4d582d48b3b22dc033817b10020df40288ae90b3a15fc53681df05370a6c537c7330d065cba0efc05108960f64b0e92af2aca035c375836d0f4a0b548428f9520fa098c0ef847b138d29b64f48b8f13f2294e0f38a11863e137a45bc06702f620041be83312b4a113c22596770fe622dc4f4805307ae185c3d3901a916f1f2cb0e92af2aca12d445b89c716c520060bd834e896706843b98801001e03520bdc01d00ce29b40bd87210c7618e402884df0d7e12cc1d7827911cb003c49e44b3803a05ec31c863b0e421c9c02884df0d7e0dcc3958a6d00ce09e4472954f0b2608ec50184d10ea212cc529417b84fe0d3413f817b05a314e4a56417bab4a29b4033834702f616ec1d78d6b04f105ee033837d068e28445368a6f02f60f0431e8615151a2a543db82d094a7019c21b8a53059a3592168c06704f20b440d088e517121cca54ac34706fa195cad28a6d00ce114422381dd1083066c13c417b94de0db432b806706fa0d1c5088a6d0afe0a3c13c954f05a2076cb3481a102f6067c0d288e50e6621043db8b88951b019c539c3472a9e09e24d7c4b1086e26ba537c0d700ce0df41a38a1104f20b444f487ca94db09fc00e8a6d00a20dbc390806706e61cac225837d04f218e431d84df0d7e164c1688a0304761d4400c801b07524baa536c27f2b4a019c1be834714da295c13c823b128e1f2a4d7ca6f059a31fc4d74a6f923e2cd45998a9d115a2c6a536c3472b4a)) (q (ReplayFast.packedGroup 6 0x1aca6eac13f2b51371e3a48a4c9b8b045c1444dc3822a57ba6c7c6bb1b1d369e4da84b09b4b1c742e54d9b98ca0cfc5bb4d898c3e186c50b4b2fa222564c8e04b2da1520bfc8f749c78d761842099c2b502651bfe8bb917b0842401a331c43d2aaa57ea2f2c1d7088d15662ac94332059156620d85588b8f35cc99684de8ab3108c8114385a382409c21491e282134ec49a195c481a7010406940998cc6042404c860d070912b6538919e872311f4930430b93de155a145d1e5238212248ef4037a04600dc84f40d380763fba045c5c72c1e034c045865d272e33aa0dfc47b165d022e06986170cae024cb0783eb0b8e0074a5f8ee90516022c00980450616249c92481bf07221bfc50b88f68617195c2e380d3297e0a2c045804500263ba430b80930896044c1f7801d095a0a8c2dc830b0a721bec35187d727963c3a256c0d30b8e3ba432b94bf0516022c02289c686d7168c2f2839e848f091c1b5913908423fd21b5c419083a3ff2123cff9226a109c8a540d381a6024c22583ef2c1e0f642e3801d048e4e5c444865d12024f7c6b9830912a5091e069809308960fbcb07844f0b8e00741d48d89124e1b9437393350b1e18e435d855906fe074c0fb836b0a8e23b4123436b86ea0dac3ae8b2d0f7a12b26c4c5c70126112c1d480d307de583c227806b066249240df90b112f231945aa8c6f1552317c47681f1029213eca064ae78db2184434c41bf803a017452685610c26268c36f40d381a606fc049960f089e01ac573824f12f25a8a573c34f01a706fc049844b2c1e113c0358ae7049e091c4bc8c7118de2aa4633837f0eae03840fb80d317b92b9e04983eb290a112c1f7960f089e0f642e3806b0662362457390b12222470481383a909aa478a6c4c01f1b1231c45aa8c6f29ae31aa573c95311cf474c47391c0917344dc2149156837f017445c81bf117522e602e8ae72c1e19746cd837f03ae0b1c45c82369b37583c573865d26da007418e83150c22268c46b4d8f86924c42462c7151189005e38a8016949f1c545274d03803e47b2608c5191a0529262eb92b28edf18e43b742198c8a08624f9c34313e511ce28c847293f7548452448c78e2a27ea16bc01f05ad0b4e00f82d28ceb19d4608464b8c96231a4dcc01f137136361f796709b0f138c24b857f082a00842c084769b0b0d742c0857f20da0a4a6c1c089010e007401542038c7618e400e830e813b080c04e49698d0625a207cc01f01f12f1e15496f8870f0e1c5e34c49803e5a7a4a9d1e1222247044a9916a850b007c142424792f2091c63249d393a6340c6244d7d81de079a6b6d10d238e0aa48114d6ba45648c424690ba9ad3427c88682f3234d188e00e86229abf0bfc8f24d5b896212d429884789ab3472488682ff213d355e8f191c1230e490c813473f80221cfa2cdccb50d0632da195c32b2966166a486c90d1f7910b621695db272935561298f7c9aa3006411b48a5914a49b26a6d1df204e10848e94d4189f2125c4704a05940a2efa0c2c021030a554a69dcdb31b3e36d444c8d8e9a07147c2918e14983330646174cc188420cb265dc1791b6130c637e8678983f18045304a9f8b1e187c54f84de974f49948a99241174e3eea311c9ff0c452986444865d0c86298260ccc1f1862226460c40af815e0a52124c2491efe45b4121911293a7156ca6589d293df27bc25a4c858a8e13942584a0382361fe24e9d6e70a26145461f470d8eaa1c349ca49238c76280c3f389228dc3180487589d30dc209da4e9d0eb2a3222244e9865f8cbe292a370c63b0c7224ac3704c8193fe137a63fd5a504692a4e1038a928faf1f5c26f4c7b967605e262bca230aad313e31d8c14856b049415a4c45a31e0b8a61ccb751a22339ca0a8d0e98432884b9e4933a85224ca60ec6490ba9305651087330e32137a608c36105c930360588410981722fc11b4beb979e46ca390c7210b2509261248f63047e3d4a5f4c0712d192f7e68f8d1d16ee15e468c4b41968234725eac26304ae3d42478c3610f49091e12388f0979f3e5c12a912c97931d3ca984bc58df2137a2eec66d13fd096635f85dc848309641208f60972f3bd45cb4ba58b2608d25cbd2b513fd2d3eaeb8b4e8a83161c2c786c70a812d3eb3b950b079d2d0e34c958c88af115c80d4b419aa25b3a59fd18307c23da259ac4ff0a322faa57cc51715f12cbe23a843685370a6c0f34b2dab2e0b9a595c5b9150e285a592c4b509620694273854296332c645f2851117cd2c6628a8c14961333142868bec84cb09947cc4b018e9e1a7257cc52317d92bc65af8cb5196654546574ae9803e46ca233c6c10bb905460a88466861b150c186853c88df11bc0a24ae78c923ce2570d119053a463256ec3c112f12b6e88691c905ea469a553c8b31ee9294e00f9023221a0a748c144fd89fa315a4a9c0410b8a09144a9438b8afa162434e4385870a0e2a508c61f09bd226e2de83ae8523226c14847d98dbe5cfc3a2874c8b3b1f642ce836314a51f6614787d90c3e2842552cb6d0686333252fc28f051a15fc96b49d78b3a174c4eb836305490b8617091a2920f007c483965f14be0f74b4849ef93de12c254fc5cd0d8d2a56954828e952708ac54649d7851e0a342c389d68107020c8134a8d8c7218ec3f387aa950f1c848ec4a6f8c761cca536d6c704f1) (q (ReplayFast.packedGroup 6 0x12fc2ee44718ea211c2552c74f2b1d2a766498be5196e158c65948ff91fe478a4fdc64913f52a2e2db92be8f8f16ac3e3927894d754ec93c4a45a416564c8964a398b761db2284c01b0a1127d65658d1917f6346c68b8cfb03da4c8a48bc5bd122e50124a4c949018a02fc54e4949986a02ec58d49258832475a488c7610401240e2c98c0a8983130451c41b5836a035a46cc11905cd229e1b78c6090f31dd41ba484fad961eb2048d1b3012242923d7c40b0a851ea607593da8e37172c18742418482599a36bc0c5017e2a3a2f3c5e716b91a4619c83451b21197e20d92508bcf321c19e8ca68bbb12c425a84bd2b6117662e88bda86772e6419d8bb08a93137c2e986c68a1300640c588be89773e0c7a382a91e2d09360b595508403080425d8df717d6080425d8df7225a3e5c12683d918e231bc5aa970b0a1248542bb85a50f5e4a8cab885e7241a1ab41f38c65241624449ff45098bbe0fa4a0a846d1f22317a25dc54904ca152425d801f040229d45b58b690a1224922a4c65b13e914266ea95f6897708041268ae9067e5c2c2258b870686007c6648abf197202fca83878110de157c6ae8519154a0dcc5f74201849a0f6436484bb2cba4cd41008e61242a3e5c89685771ede1ebc90692a30a1245cc92492888403093425d965d29521aec373867b266a152457482010bb2197c34b85dd06e62d8c5af813f01ae2d1405f81351fc1197e10081f50cbe2db45af862b0a2e313232fc3351922322431588a68bbb1ca464545d996d20cd4739455585da0bec901454984ca12ee2ff824c8483090442744b98dae15543a78b22849b0934646824d0cbe391c72c86bb0dc650947a882f9297a3cea126c24d097612e400f865f09f639a47368e6f16d62da453a87572a0a21bc3c088d9154a0dcc5a280bb2802071c13044bb8972093454589488973093425c865f15d235545b58b69066e2d6425d8dd516ad12ee00e868516a24ea42da89ff0e361eaa25cc24d0cbe09945a887292751093612685490dce1ea443c85dd15d2197c27d89150bb2240c5b484df0e921aa435c8b5916ca05345228a7503ea214c2af8b6110da21a443588510fea4b8425d84b9076a114c3258b67291a4c845ad836d168917662a48ae90bba093473687a910f201ec3a48200849b15242ee8ae90cbe083448a8e6d21020934b16849b094a43bc2ec96348a932ba42ee854904ca197c27d869116d249243728b590d722d9453a81f50abe21b442893ed076a05e44bac5bd122f128c1d546918e521a422ecc5d921951776574833324921aec2ee86e286673994199833f17311776574865f0cf616d448b897516ba329419a81f3190e17bc2ee871b14d5245e574865f003a19ec27d8333067e2e645d78a7f03ea1774374871b29062eca32fc65f122e32366fb8e46922f245c32f8c8d15d209946ea8d5516d62d5c5b44dd58c92197439382a296af29d4492cb57124a2d7a6aac01f1cde3df22ecd2c92512131426385d92209323632f8b51122e4ea42da8da50c0d197e646865f1c8d3236574865f922e197c64694251aaa3d42646c54904c9197e48b867b003a197c5588b5d194a07d419a8c87249216d42f785dd144629ae5358ca88bbb16d42a985dd29b929ae37486fd14d6520a32fc9170cbe597499a8e61191a2da453a86e50e921ae45ac8b651baa2db434b8373168a02ec06b958d13c9375653a81f50eaa1594436885127da0ed40bc85bd25860ebc5af800f0a2e02fc7914c8da66a597419a8e7319161a4692486e504021ae403d8c8d05f23d4232fc9170d2250947a88f7d05f20bb4028865e8d23152448b465f8aa61d3c79d8f8d06c2201a2a4c6d7003a1a442f7865f003e16d435286690cda152446d880fa55e4a0a348c5b5003a1a444ff8691003a154c2f78a1d101e184c49f4c8b866a1d2434b8c8b06e637545f04e73a492323a48bc9171cd125260038f9926ea599a48bc9491ce62a2c6fb801f1cda39bc5b589172bed39ce4a48e7315170cfc1a08e6d176201f45454e73929237dc7368e6f14ea2dac5b4946910d64b8446c8aa50e5a0dcc37c8b4516ce02ec9bb48d9803e2362737c34313d539b67e082fb1ea137de6fb833f06822e0a4a4c9491cd33e5c574942492931ea443c8e61003e25248884e6596ba0cd46434c8d866a01ec6488c8f191a1d540a58a2485e30bc48844e618e92396672c833f06662dc272ccb55066a317a427c84f1ea1395608c82e89c9b10ac7df4e4991d21d7408a84ae9c8f50947cb44fd8702144c27e4e438eaa1a32720d03105ea413271fd139246e0bd48fb4e3d826a04c45a6435f862e0d7c0f34e3b8e321eaa26dc17309b506c60d881a503cd38de0c384f89c6b06b40d081e68b4315f49cc408b8b42022a719cb8716bd38b63ae88d69c53362434c4e23a0fe453c17b91209c2f007c12b93fe9c2b18642074e13833e1bca707d5ed0b1e2f2a596d0a1165a474208ec66d11b5046608e811903cd37f68b384aa9b33186420a4559a096366217ec2fd2365009e2ac9023004e470a2acc559084a109c8164559a3d210a481440cf8ab2033a6fbcc7106862d52613cbad0256309a6fac343236528be47481328c33186451748e391c653e43a44de58256059201bc037007e00ec7e942fd85fa41dc17d90ac965b0bfc88747d3965a4452359c7d32c86) (ReplayFast.packedGroup 6 0x29a406b86eb06da0ba43b8801f122529a6ae4865b0cae112c0458625065a235c781808b21b629a45f38c1105290cb6ad283f50fe64bd49c7823722760cb2466d5a52b920df4b0e85471e5a0db402988cd29260f5a25fcb2500a60f5c36284bf28be184426f836d0e0d152625f84b50a9212c2580c5b916011dc63b888b0850b0a1463248b191623192196c32d003e083487a8ea8865b2be41968b4095f3095464a8edd159522c65aa8c6f18e222c46394a41a1ea007c57c8aa89417077c18c877483cb4f2c0f2829f003e2902466c375141606940db9643117e570c02781b1047215844be84df0ce62332075c0eb088d32567a98fc705ea3e3a62ccfc11f1a0bd47a84c53a0d240d417a8ffa9863143c25a4ba7852a2e9a5f8c54b0a9e15447014b338e960b1a3e7c7cf208129a65348ac095f3091c87a93ff1c8203d470e4aeb8c06296413c4a79853e477a0f2c08b053e07946a08ec31cee3252239caf915d62fc214fc473053e30ec62c850b18a522566d3854684ab39ec12a8a78853722548e0425584aa098c07a8ffe852b30c48ef40af852a02bc055829a95e72ccc5798a849a8343d473f4c319f7603d483145498a8613942a44aeb8a32332a4dac543136a30c21a9c353098d24ae00f8d6c8cc718e44954023803e008a239c47315d511be1f586628307060c23746738c2619ca444c4a71aed16362c68888857f186c15f490f8416243a504c2091411321637c8c8480cf180403349a3840e268a623c1ed27c12a7e37e8d40947f186c54f492b840e24aa4e1c20b1385210e2da8842833b074c0ce48f18b7228fa283c74711e113f662384fd0a0d134e35884d2937b26f413e4cf799ee2e12193c345064d2d6e5ad8b4486a7076c0f083529e4b02ec8104c95992a411a67bcd4719ee50546a24f238a1a301278fc0bd159d3c761558d3119da5b8c6994b8fadd629c215fc2bf171d3c5645f823897af13fc5eb4bad975a274a33cc49b0cf1046608c82e29e1f36341f6827895d73d945754f0b86321842783cf3105fe3d1a119d2892b8a08ca781d6af03753bfe79890a907be4282243d0d324d2121c92e4ef984e6022a012c8e90049384e0d48e129de3134497d4eed80265ada4d5c9ab247d3ba657395869dcb0c641b084de92e304ac4b895b69dc31ac40a496c29d53247488c4e8d84da022a5f0c5d32a8d2d3e5f0902281db03b4aa743d1a0362d3a076d3b11d1903a6b9b80e901da0f42746ce8d167615f4b444e41a7fe390270ecfa905ea3e22121d11922e2090c7c24cc19d52454a575cdfb0a1a38720f2ca7515822af45478abb2e1604ac0f2875515d50a9e15382e488330a2cb169698865b3b741968cc108323c6a76ed0f504aa091a76bd3a709693b56b7595589d9b1fcc18a877097cf2fbc5f38fab16893116aad880d058231120f1c1e30fe521061a388408ee31dc40994c8b991629d2761ce7f1d863e8cac98f529d4b2abc55b8ac129022af2598cea5214d2bce57996e316613b267469676814302842ae4ec79eda03d480b4ec381ea3afe7fe906b1c2e411a0cac195157d3ae61a39580832b2aec55c8a8f032a2aba75bc7570d9d3ace8f288e7123919e63a886789d630bcc7b84eafa7fe4222756c26304ae3d32754d0d305fe49a2752cf3d01ea3f8a519cf3701ea28ca750d1dd1d37476c23e91c0847744348e2825d1ee903ae075823a9d2f47049ff91109d27432c964954e9d1b4ec459d88c72d9a0b0a745c22304f139fe73d8e7e9d0f569c3ae84b09d0725f41634e7fa226564c8e14e7ba226479c12e8f7e8bab370c1974369862e0c641b486cb03cd08ceb3b82330baa01842234b09966a2c2273bd3ff048d29f653e9130992754746494e659cd2132272ad151090645624f4c0112a6919ce38f86732edd19e680084e513d239921a9c0b506a5139e273867886d3079c1b48e54935726ac2d785a5247139ce00d94aa9ccb1d449a74bad975a148428f8cb6975b2fc428e8be487235e1c1c884891cc90e461c89230961f2eb464f8079161d39be0c084f28a0f31642838c5293a7274cb734e6d817a03f2281c9ab0a0539a63a2874b0fad399623f922893db27b420e90c9091e495246fc5d3061d187630e92dc8c63069c497439d873a18c237dc2350b261bec11a8233125a164c00c801b11bd0cde19b8335068633d2730cd1f06862dda520c6d7205113e637e84f884f709ec4884a3394662904821904c9c8f00646b94e3395aa02f46024b21964202ec61d402383ea008a6ead1b92362442c26a90208057014c0f382a501ce00aa6c8d6450ad922a605588a89aab04543d243b9877248b21e7c3cf07a2161caca49e7a5ca40f21dcc9e7077132e6513872c992b03d47d142018ec20802649c44103cd3246b5e801907511b5e36b8be501762aca646c01d071e1e92645cac1157a11945474c4d992a0642605c61925392fae0fa941c97c340ac1f08f169107028c441433796e20cdc5c14bdb93da03d479d848f1f8127b64f68fe0912b3e8407a9044840309d4100462d8c5a22525cccb7506863442499c9332ae12e1e55e8a8f15825e445574a11942254225b6c60312212d964d3865c873b4c3c1ce4b5b97de0cf45f04341970e38cc1a08bbe96af1d5c3464a8983da2a22316d30f0c59079628d81e496471cac9e745dd8d261a6c18744bf8962)))) (q (q (ReplayFast.packedGroup 6 0x343223cc4250f95115e2758c0c86171b74185432facde2f5448642e19f263d5c17a8fcc8317062c7a742d59a7a3c8c68e41ffaa1e4d0c149870109e107967aa8fca83173e2c17a8fac829f07ac54440b780c607941b789c9029e0dcc74e84d106fa02dc6e194871aaa062c18b86470c9235f205bc1e500c60074287814f255e1cb41b98e9d05aa20ac4e481250662112c20881ff0c060fcc32c83e9069e02dca42831d061212fa0ffc49b003a115c32e41e5829e0cbc6e1806305aa11e41be850726620a240f2834f03fe0c6418b84df0c86191c3248d530f4e0b841ba41e58c06079223cc1b706da37f2197c063029e0f64197823d0c060d1c32e9397255e19140288a4708f2009c8e0916b204e55d48f04479803a126c22bc5bf14310cbe225837d089e018c16a814f003a0d3c957808b065e17c42fc865907d2521422b84ab1dae114c3a884790dfa137c18f831d0ad604e49ea89fb095a2f7c2818c530536109c938456b9d3a1344b34856b09ed115e1a7801d093606dc2a18e9d09a21bf426f831f063a115c27c856b83ce5d6c0774457acd2150a197c3f50cba0cbc18d8af8865f0cbc9cb84568a1f287cb8b41e5868e19741be93971a921914420414f829e0dbc0f2414f80c6007425a844f029e150c1b681e488cf524c1a741e58962459c46b414f896211a425a853108c60b541ba84670be217e432c81e50ad60c740a744678b7e28da197d51914b20cba16ac5ff05a911565628ad70d620d661ac8a7686d71d542b2435995aa56cc56b42d5aa3255320f2c6590bf217c422784b509622004b598543061e07942318a3e847f2a9c4598f4d047e3d7a0f2c5f10bf222542a18c850c45055e7568fa482a33e9c7ce84231e35036622a910d0b4a4712061d1892229018e0a8801d018603641f5865700c609b4139846702ae022449182a303ca0ac409989e92a5223e2158d48506b1079615180c3290a15e44894157aef61ae42dc89d5137d054600f806301b209b432b827301860fac2339485089e08f431283d9003a0d344918cf7054626ac0a881570d16491c9189159126649aa0a8c06301b2113c06183eb290a007c1a682470cae0074136827308ce248c151844b011208f40a8857913f60df40f242479a3e34745bb941519d1079623d801f07b2079428792af036e0db42558d7108c644c412393ff1c82261437f8e3f08421f74158919483cb11ec1ec84b509620b54842961d08c6385c89881e48187018c1a6806301b209cc13683eb06d617540614259a222479448982ff28924292061c01d0cae18ec12c80c30a721a8a061c373027e0dbc06145d586d60364031808904da112c45b85d484b318ec31c82591519175631c837306de049c395837d18610dae031834d089e572406c83eb00c609cc11e83d90cae5694a5685d5068e1b1c26f867511ae4abcb16934f07220daa2eac23d068e17520a7c95f029d175623d94ad2b4a1b1c2bc84df0baa4abc1b5c91318a6007c67b8eaf228644dc8ac91550b8600ec341836a8bab12d425889ef0ce60db4a6d414f89be27bc0a785d48af3370c4744549a6b2350a06cc0630c06007406c85490cae15e4318c639189d15e630195c915d6561cb9f45498c06152431c863b1841152630195a515d62b9cb9f40d980c6180c00e80d90c7218ec32b827907ea573c3eb8a58854f0a9c5bb450395a22b5c53b857915a90a665628ad7053229da1ebc0d7009218c2153cd1f19d25b8c68e4299adc62b5206cd5c900c6180ca56844b01b2113c32b83f505320a9c09f89e903665dd475942a7ab9252b41a39699055609e4539821522762bcc09995c32b420a9c1b686eb0a7a274c4b88b308533180c1fa844b2b9252b41a38aeb07ae0a6425584bd08c6184426f870706da29e21ebc549096a12c41b684bd0ce6137a06cc0632b9252b41a38625003e113c67b83d701b2055c345851d246249a429e962d2c3a10dc27189ec87af018c30183f500a2113c22595c9295a0d1c11e83d914e62bac15782d30fc2202c1eb86a70a0612f414c84aa8a0711ec02895c90c22137c14c84ab08c61c1c1b680d7053e3afc2818e3e87af11ec74382d51f2a227c84241e390f613ca0abca6506da1dc2031c1570bfe022c0ab806303c6268438c86d90b7200741fa82df8c22237a0f1d5c900c616e4352815700c60074ad28ae680c7055c00e8a6f0116112c32b844f02ae5dec1ec95a52b920fd4aa6888f03c632441eb800f0036018c04b82e706fa014cb348be705be2c9421b830d148232b25f3c19f027529be31c8a6e96834e7c21882c495f31d2c80d832f02a65292578c7ab069d29a600f8bf3059e2f72532cced1a6634d444c8cfc81b32ddc68e8d2119d2347c06c8d16919b037c0718acc91632fa44bc963c8ee334cc5ff8d312e4234d225fcbe915e1055e45b8156865b31846398c5f113231c214cd5c9036e19e41ba854326ba061630a8113081e0ea4382818483cb29947114157889e0d3c045837d0c4a0f6400e844b0cae196c1fa87cd2b4a12fc957829903ca0db40cf8d5500a60f5c0ab94932036079c5159285065a25e445841e5ab4a0a64957808b0c4a0dd42688e9d027e0f5cbba847b1dae1b14a2f81e509be0a7c73d8507003e2be214cc1b70cf2134414c44bf8116196c1fa86570896113c1a7837d0c4a5724ad284bf119a) (q (ReplayFast.packedGroup 6 0x12b226dc8ef0bf913661a686e689a7052c7a144cb86925d4a24ac0931ef912462488c070d72132c24a94048997027426f4495889a24dc04e844f0d721254876857d0b1217bc4ec8a36892b1ba427d844d17fa2fec22984e518060fe426c885d106a50bc24a4491892212de2278bf889232a442488081089a2fcc5348bfd17f6530c5fa893b07461e1c5ff882f2d0650bc6014491892202045f98641095912465488491095b11345fe449581022fca248c1f100f60384968877f0ef61e2c417893b08765ba45fa409d80a202745fc8491180e191c3248a9117fa2fcc5a3807b03e24b443bf877b0f162144417893b2dba4fdc5fa96e918010ede07092d1076e1dea248c09d17f2014431f874b126e191c321864515222ff40708b4700f607c4968877b105e10e41fb86570cb2035c36f8bfb1686033a04ecb47089e0272203c13f214902766028491180e02745ff89370c8e08642034491980a0144323864917fa12445f944078ab6114204ec55b00a202745fc8a9100f6191c2568bfd1c86302204ec3d908f607cc2ad854b00a218fc49c86470c9212b45488bfd17e6302427780e106f61d545f5941b01421a34a48886900aa00bc03c87d117ba225c9f5849501a2183c33d87652c2a0274203862e895b30140f98051126e191c32186490c8a2a445fe8bf301c212446038a4b092a2f7403c81010f0221bc4a68bfa892b1804b7e449195221d5ca34868d10d201ac03d80790fa22fe45ee93af0c06124ca1f42b386865954436889d092a124c0f48bf500a21d5c49b849118120acc3e684df0cba1aa43cf4495892637d45a34493868e2d1ca0a8bf48923145c56f8b4689071d5c3aa8d4686e3477c00f8ba6854b0fa47b34195867e537a0a1d27102862e54917412da52203f2071c093122100c601882a5157d00c632e812d157a29d4b2a8869105e5c2c1b88ab7032a546431f86470c922ad455593f706f6038ca1683b50eae2ae4265948529a2051c556803109a62aea1b8c12d157a1d5c0ca8ab914ea594c436878b10922274b428687282a27cc09886d10d9e2ab435692c908a61244249851107c22732018c7570aba21b444e8aad1322495c2c5803115fd0a960968195157200742c6865d0c86290cb5f8a6106623a941b68c8a825b065455c9519003a113c226865d15622acc3228643025a2afc521973f156e23d45a183950cd628dc53a8b930262555c8c8412d8cba190c322863f2a325c5c4d28aab1566113455a844f032a2ae41b88ac1054a04b455d42a58ea60dec2a883f90a1650bc3778831106e21dc42d86b127a2265426c8aad02d62a3c22994e303f22302096cab31562294455b83950a3a04b4547818103f253b429682a52bfe104cb0591c30e7e12b2096c6810ea629d4096893515510dc64d28aab15662ad400e83fb156e0dc4a16942f07ee2aecb6b94ed090629d40b58a8f109607ac096851f26f50dc6559801d07f62adc32289a515562ad441988311092216c2418abb0a0a0fe459e8aaf06e22a3c26d845321d9120e558801d07f62adc1ca852b0e5a19ec53a8131092a124c28f845325162a3a0cac483032a2b02241c4b70e12120c32e44b7ae2e007432e93970c8e2aac55a867d158219e43338abd0eaa14045588219156642f42ae886d10d22144417942d285e0fdc55d886708a6172425b45018c8e140455a44b7896e2ab233cc6790cfb00745304679951e19743238ab5272e2aacb8b801d1582199c55e8a150eaa228c3c988d110d62ac41fb92e104322acc2a383f9157613dc9e5816b170e108ca7f46678cba191c55a93971556113c5588501896e2bdc55644b786920e72241cac1157e1abc24188a1073a0cc4b2d4483957e191c55a863f10e2215441b8cef1562113c55e8d5d1565065653a83732e2e19741ce83310c8e12dc00e814b0116065422783fb15621d34028813f123e3bfa0caca8f0c861914323801d157a274455b85dd06de2724228867d03290e7604589108287109c2129066819b173c1f48bd081674b242648b332a9d0236059890d008a3a348588b2f07b2596402f808c81673be48e0911101662624597847b2cf603348f2828b0906476c32c8678819b1b74333953081673df45f480b30286033448941439226140418a8677022a352400788bf095606a40a140b3a222470402085b10b6a1b7453395bb2e9a476c8d483d900c6043c44991e310060e7441d860b0c1a22248e9918723be02cc23e844b11f52436197916f165d23e608d8bcc91bf14a42318a510ad21d14b7b48b789be0c6440648b3807249e244ac657124521061dc9026905724eca4d96e08fef3f84864841d21751f86a12962f1eed1f7611a976d17491f2e5ed829a8ee32d1c6028bf52dc6301a383cb47180a2fd4603807b24ad1bfe18e82348d970a6c10a89e522de05e407a92e31f5e107415346a59fde3c5c12e902a832707b405e81928ce722fc2b043d1acee0f42311c4df063a24f22eac5b7075d107e20f921e8ba7125c1d945bf8a320b522b5cd1319ce226467c452194421fda28ac35d0231143e72a913687ab16ac9e695788477174c1ea41519f6605420abc157047512b67d1921d208e48cc99b92348163111c05884ad0d9513be27785150a263022281c945260513be6a28521180912fe2de92be895b13bc20a420599f234246738d0b040a) (ReplayFast.packedGroup 6 0x5e44639817112c641043ab8c1518e1023e028801f0cba319406b862515520dcc1b68c7318c21bc4047844f013e31ba047c0d703ee0dfcae08c63011e035c375837306da06cc3d28a0d0af32cac151455f9b3200843fc455d887a0fd2288c65f24cd1406a37965489cb1a3c51b44e180f62aca26ec5ab14d5136e78186eb05d10f5e2c3857f288e24621d4c54f0a9a37b21b4c27701150afe3f182bf09bd0c8611e808b04c90c3678f8d1684b30dbc084424f851213620dfc5230a32351209dc159037e04ec986813e827705643b08159261a16cc0ac84d9037e011431d85bb0b7216141ba813b09a23a746e28ed71dda0c342258705075238da0dfc5b302b2136403585b90dce18ec2dd8625037e12d417e801f049e2b5c68f8d470ec2350c3aa81f529c234fc29887cf0139093e0ac87610b7216ec0df84b11c5a16e40ac85bb037e12d4258863b049e517c977854306da459a127c5b90b7606fc2588581049e356c09088d6849f16cc2dc815905fa007c2dd81bf096212d431d86570c4a02742a184e509be093c19188d6849f093c13b8c732e4231ba0dfc5b302b216e431d86570b76160446b86e705fa007c0df82591a6506fe21b81bf0eba459ca11943684b30bf400f84d904b2113c1f582b1037e11d469a8d2f1a6218a44a0425989b20da4049827706460c8426f86ed137505660ac85bb00c6195c2c2857f04b24bec00c801b00b2017caae84d10566111c93d81f70e25096612c85b911ad09660ac85bb00c6160412c83699dda0b9a12cc1590b76018c1a38092849b0da446c4159849a16ec03186570b7216cc0ac801f284a31642c082590fe60f5c17384059dca1e921ebc01f155204540908dc30dd628cc63442598b0215f473995a082b316ec32b85b90b661604202973f111e056448986a70af2013c12c41598dd6025c173815907ae04ca202c24d0b6616ec031863b0b7245bc197840523c909362d985bb049a45bc2c085b900c6136c1a68279110a13744a884e10d4e5ac2270c13307fe2b6c1dc8427036e46aa26ec57d03f60204a02819b034a2102126c57d0b6616ec031834d04f2085400f888509ba2dd461c8ac91a22339c0f8844d03f60204a7581491a0e066c669824d0fe113762d985bb00c609e426d834d110a007c26e844d18f5137610a86cb0531136e2c085b304f21bacad080d70b7206cc46b44d984fe2442269c725160112462da87190c7219543a7871a87cb1d74a87949486970fac86542f784de1582159c7b708a1071610a9476813b02745a34195894e5012093c4df0e2e1f9c1138126828f1aeca30409d8922301417b8c090eaa027449b8a91038a301c0ca8c0105660d2c5ee807907ca2fe42fa9649028e2fd43a48349095b1bb41ba43e58bfe5dec4ef865d13aa0f26ad28ee8871b072c9fe434b838a301c159819518021ae454882f718121244602809d126e547c1a58bf5029217d45fc95c92b4a5dec2dc89be8697547c35c834b2026271c4d1838c85670714603819518021ae419884d90c021b920cac4911522301417b8c090eaa07cc0a5856510da1e2c1598bdd00f20652159c491180a0bdc6048755038a301c54882b32bfa01ac06b834d13cd0d6e1b08374856707146038601013a0cd45fa86bb111e363ca8f8611134507162488a91180a0bdc60481c51802052c1598079068a29ea0e2c491180a2a440e282b385662f720e2c491180a0bdc604875503e61594434885910da1e2c03c83452e320c9c53d8bf5038a5854964846308a6300ca7384dc85ef124460281f3013a124c5ee83c917f201fc54884ad180e1c1c3ab834507c6178c28096172caa503ca1d83b518021aa439c86ad0d5621b4434886f03960714a718bc50e2e206c44e87f510b21e04080845318062fdc1f286d1059e138417b85ad070e0d6a256c4ad013a24dc34b84d318021ae4b9f8a2309bd134e49b809d092230141e4849317ba12b434b850517ea136c5fc81f309a61e1c3f5836f19ca2fda282c7491446223a26dc49309b30cfc5ee43c98922301426c8c070eae07cc2b2886f0f0212b42808c0109b61bdc2498bdd068a24dc50f8a9100f25c64a078bf5039652141e481010c762402280c49317ba0d142488c050eae57f403c8a9089b7124c04584db09b2124c4888215092202743b8831d09bd136e2498bdd0a02136c3f945018bbe124c5ee84d9180e0d142488c050eae07cc04e856510da227436986a909bd136e249808a89b3124c5ee84ad0922301404e89370d2e160c3a48bf509be052419c86a90d72300426c87f1062208542ff849321622f7226cc14903e621c442a878f0b92058c2298125095e13ec2af44938926136c6034493892612b434b84d889b712441598c048927124c25b8c068927177c2488c0503e6027449b8493282a0d0c5fa846d18024bbc80986c5144e17ec3388626895b124460284ad17ba12dc60382b385662fea25bc34d0dc112b62488c0517fe07cc11e84ad180e136c5fc850117ea12dc58145018692038a25bc78b10da12dc2af44db895a301c2ff8491180a2ffc924961517ea0cfc57f84b78a222fea256c345152201e42488c050eae5854a1d449195224e9425b808117e6037c0f884ad092230040a5807b09b512b60408d4b03f60dfc1a68c07095a12da277c08b1ef912b6548807b03e2124460093a50f8a))) (q (ReplayFast.packedGroup 6 0x22a43f686db063a19cc1b189cf2dca28fa0f4c36d0139051e3f987f081b7095410a81e9028e036c142801f01020d34153425583d2014406d8285003e0b240eb80812a06091a0f4c147068e036a0a3c05101b60a140f4814703d2036c30082550ab6085413b455b83d2036c30086e10dca1aa400f8b77159607c46908ce9029234743aa856510da1fbc19a831083d3007c68f801f16ee036c142900f0ec233a40f48d1c858b04ec31e428181d2114206dc55b073a0a1432480db0d921c54140939721620d3c1178a8d02ad0a062ef833101160954142864901b6007c14082c50bb20c545658b771a3a01e43ab943b0a02049479542818bbe0cc412a82850c92036c00f8acb16ee34740fa80790eae22f49608ce91a321b1414082bfa572039415f4493803e2f3c522425581020a1206dc255003e34842cb849301b60a1400f85f70bde02042f583d918ca2ddca128d1d19d20ce454145eb8c924b6c2f597928b2f124c06d801f0bfe341212ac49301b60a1438a86490bfe315c07140db81b609522adc01f18c90956142801f15963194690939716ee01e412a809d03ee02541bf4255803e2ddc14280811a3a228c436886b0f164b846cd859681b70a1438a801f00a2197431c863b1596319468f8a2113b202041b98bc50116035c06d82548927007c68f4285850a156c00e801f10662b2c0288d21096e0dcc2498d1f1cc204ac41a865d0bbe289c26f86a927f23474a61836f19d23ccc67d48359a3e093c31d8d17027e1a1c51690d89067007c5bb455b803e2ddc41a82851066156c00f809d261a23ac1a38246906b007c4198afd159520ce142801f15962ddc68e81f11396530c2278d1f1cc233a468287530d061ac40a4807b2d850a1600f82849063505460d47f396ee347c86b917f1a3a5a0c68d47f1831a04fc3ef891d28fd1f7e0c6812b1c7a2eda3eac5b707da181a1e7c43d079d1e96045832e8f3f122486c4797aace10fc2958450809b0134998430d92920c3404e458b84f21fcc63242ab8b160aac09a8b448f2706e42a347718c064e8a39fc23d0e7d1d3624e8d788e7f55ac39dc07d00fe2a02390c6590d3d1c6e21e92dc8e3302dc228425187c20944897448d890e123424092608e2735ac518848b24d11c1eb1b8a968dff168c85b455f89c6559c2af431b863624b237bd6d50fa91bd66c38497076600440098e0e8de7196c49344c183aa1302206c74b12dd039e073840c829f07bc0a746ed803a320225cc5b509711b7e539827e8bd708242f54599867e1662260c1e109811b4e2dc8e3a8da31a5c39646cf8df250f221cc1c72081064e070817307f2064c3ca882f10b210e439d88728d975c5c00e872d0d2628da353c28f0526217c4544667809a127c9d045d78dae0274b4e8aa885b3286c682801f0bae36d4ae495a50cce326c3538375041a07dc1bf82d922321a0c6d985912ad63d1a16cc2d915ce4ca2353c66719363414585836d1846035ca5d46678bae5724682801f0cb61b2c6cf836d01ae0ee433384d125f6221413c827f0d4e28041a683ff0c920a8a365c35106ea4c3447583471a75175e682801f16160dcc61180d70bae199c127813e8baf3414a5d8c9a87a7132426385d707a51ad62dd95848d5b04049fd894e88ef075ca81411baa92138c2c7927f08ee577c08d46aba43228f233ec0410b4a007c12b92a128524a1a33cc557122113365838867088e1d1426640ebab4a572431e8a090c2a03b49d880ea85ab4bf4a62805900b6068a127c24f05aa12ae31d953f0cb609e432b8a93075e003c50080e927c90b5639583730cb6093c16a863b0e4e2c8c2558dc504f1199e1dc8ba9037a308a16ac657049e18ec31c89a30e42080c3a884aa849f0b5403186390cb60074333824f0e3217742c98368849f1cac12746678896018c32d801d07ea08044de86570bb6248a127c2d500c64c3416a8ed7096a018c32d824e85ab0b54ad1844f0cb610d4254962707ce195c2258d8d1e1e29f454987691c920dc4489801f06e6036a257d1ef205e474488c8f8515c2087a16acf0f0c72195c4d1872104061d4439584ae81b7027416a85bf01b5197e0ee81d70375195697789c3202518beaa78a068c531094492456b8ad634422bdc57b0a2e2f5a313ce9b23bd11be054846e897f12a425f45fd80ba0da22e4d0a50916477a2d9c04b2d01142e36f86b70d6a54640ac8a0889ff13fc665850b196513fe27f8796849b19c4126458b82562c1212cc7450b261bfa093c349131d03a631c863b003a195c0938e6901d209622c2c1b70a8d160e45b8132895712ac3b684ae8b0339a426245778c261bd216bc7b10fbe0b5a1e4c3d92b190976138808a843f169412e857707be087a15dd03b14ed069e27183a6833b134402c800f033a069c379418ba5a6572a04ac08b02ae01440c5834f0aae184c04a422d99a60b3c56441e5917e5d2a0c5c157069e01440c581e5045a161c30b8b40845b007409d873283cb055c1a78051003a1d3c1e4418b82ae31fc3f9415780a2007c1a4808b054608b432d87f3062a0c74b3b8611133e018c0ab942503ca062c12b83db210e3d62116c08b045a0144038828185760a02116c051045a4ec416285610c22267c2bec06327c9027e1b7801f06e6027404f940718dd027e028862518c25e44639865b0c7218ec5548c650c4a) (q (ReplayFast.packedGroup 6 0x149c71346f7843a1b3c19285510a9e11346ed8e050c5634921e1c5510a9a153c2a583c31c32113470043c393020f0c7778dd7108a1ed426384c503aa1b042b48bd9223a392c72e82fb2af21dcc72d823d2c86393a31bc8150ec621946eb86870dee3bcc17f8bd91cc50f0ea71854d0a96373c6ce946b1c362f4c3a08edb0786206440a87b50ec655e46eb8e8087870cf40e181cd0e6a153c3b9863729d60f0ca4e466798a202f459b45659bd6118c6f84525891e379a244c1171e120c94211802909121592247c54d0a9e152c6f784631be5122624784230aa23c4441188650a4a1d8c6eb8ef31d12154478888250ef2108c01c82a905fe550c735818d0ccd045e0148f0908f6122408b903327ea5c8c7674117864a00a478487cf022e1f7e765848f97b2100a08bc47b091e399c08b87df0b4e1544345929f1dc6138cab387f88fbf0aa474247cf8f9e3b2c01d8eef085237423e7c47b00123bba3e1c01f1d3d1efe06d8ea68f3f153c2a58dee8ee715442a794388a4f0f0c76c44899e1200a4244847b24765c8c765409b813615442a6842110c2149a370c49f257d00a610e80291e090c9610e8f04805300a41f383ed07de0c92343c42b0a490c9676d86e11e0100a6765802907d23b6c1ec803b064a200c955802907e6015471540299e020f64765803b00521a1a37bce7d1d121bd474046e19c564cdc75546879db6123419245ad8aa215342a78ddb1bba118c6ec40298d0e0f6478485ad13ba00a410e8f090aa215348198f051dc6138c214843d1bb900a678485ad13ba00ec10e85510a9a00a44048f051dc621942148525087a3bf42718ddc8d0f0f64784803b1bc23bba28ac3d9077a015477b83f31c4d087610e8e450a2a1a062a8854b0802112c2278ddf017e2ca2330ce9508123b122b2c0db1d3d145628a8ecb043a159472285fd883a165e06d8eaa8acb1594771455f8abe3a7a293c54d0a96108462d45159472399c784821d0aca4f6423d854d0a96165c28a82ff1cfa3a2421085268b2f159483885bb1e123bbc2cb85af85fe39f22cbc54d2d0e20fc41082ff08123cbc73845659d56185409d855f80a2007c2a8854f0a9618f400e855b0df21f5c692844d1a6d156e2a8854d0a96349c2268d3c8a2b0bfc71c4511883a364c976959e89fb10747714493884e3bf2248c5af04a7094c459448da63a0ef2243c3db0779087610e8f0901ae06cc72982ff1ce9087632d84870a9a152c00f84012b82087422893b11a7a2b5406b80970dd6343c66f8181059e0db404792fd2c3a4abc96586df2119087600f844d2aca196c78485510a9a153c06b8d271a4a08743db973f1a5a348c3408d2a890f3c2424396091cea01246f14487803e185ca2282090aa2153406b848d089a55942438d26891b014400f854d0a9e152c69b8d3d0e0a04ec3eb44878e0a53b223ccc4b0d8510062a8854b089e112c69443c58ec63152192c5a92b3101562a8854f00aa0f741df42458836100202bc5c30aa2153c122805724f24cbc1e2431f864a0c7c100441f88f2107c917447f8a2248aa218c1430abe0c220b0c07b028e500c0b0438b8dee225a1c3cdd522be124a1c0c38b108626dc0bc43638a6e4f2435042c982f61cca161c3312619059e03d81f110da21bc3c5878102ce072c0a342c18c723052134c269172109ae93a83f484d30b0c1358d8115ca113c6bf836310da1e2c164807918fa0b0413491b286c73604135844f2caa35fa164c26b089e35fc1618d8115ca1d5ca6f81cb04d24ff2161cd8106862e42160c347282a353a135c2c11b0235945c88ae500f60b0c6ba80e104d2051c3bf878b0f82227449d8d4f298631f42f18345064e372413542c3889a0b066bf8ae51b021d5ca82886d0f1635bc6c08d7f0eae359457282c118fa2e4403d893b1a9e0d1c98687cf18250b066b28d811afe2b941f183b51252353c2f1807d03ea1d5c5c88345258252146bd42a78fbe30d2142c42901b509a600f8cd884ab22fc52642498bfa4bea121c48d090e436423f90ce847f22a43f1421b953230f46198b57187507f627e94ef0702384428d8e0c8383122c3cf41838042511c3518183082d05966848d0b21a234320a3c1f1282504562dd806304fd02163a28084809b01341a3834d19d2347c08a8d21113233ec1b6814701390456026834d1a3e2ddc1a38ce906de33ec30182db159620ac682404d82ca0134632806b17d1013604580db1e8e013463289b102ca2ddc072870906e6124439480d7013a3e0c1248f17025615b4798888d14ce4a5c4058f7b038208fa072c6dd0e410136632816506fa036c0458f5b009a0394674821719aa095416140e598ca059406d8f5b04860134674821704363354072975b1ef2036c7a385af03fa0bfc3ae8f311ef6521c330835d070e3da2026cc6501b605941218f471b1e347c0fe82ff0d061a1c7988d211a2e04541b99629009a02dc5a8425581b614540fe416584de095463282150bbe0cc406d8acb01162ddc03c8f4704d21f0c3c782a7050a0592153c5df01b60cc4137825518ca08545bb8acb00f209a43df87eb0ba25d2c67493490862307400c814916822d4c3f6428581b60c5475842558c6609bc1be80db04aa1dccae5828525b60c5406b809706e638d49ed82c10d3e04ca142d74b102e079212ac65b0c6609bc1be919f025e) (ReplayFast.packedGroup 6 0x114004854f0a96129c250815309e213cc3a281db296237ba0c7c0e7008a00242a6854b031e129c0cac1531be5063e0c7854d0a96039c2a8844b1c0d063e2a6854b01ce383402b8dcf072a37ca0b0c09b1d09039e004819501cd054e02b8e45083a109c77340e7889e011402b8e4509fa15340a980e71b5d054e092815301cf40dc073415381b615340e181cd039e2eec0b08b1e808b01140c7815301cf4edc09f404582a6078c06585510a96377c0a981e3019610f4022879f0a9652146cb4045887a10fc0a981e301961e7c0928057072600242a5825b2a4a13b40738a3b04ba1ae42a99005008a157465d425d8a9637e4004867b03861cd44828bbc84b710f40a981e301961e7c09280090cf615340e187350a961314a3584c70e8a076c27a8e1b120a2f4a0c7c15303c6032c09280090a9a152c250825b04ba063c21e84c5098e1d140ed84f51be5063e0a981e301960024250812504b6063c12ec5510a9a097421e88df1bb90976a7884c684b715442a7879f1bb611246d68b1d0a9e036c0e181cd039e05845dc41e382a6391400485b90c2a078c2508681003a096c732858103aa10f42b4845084b7015c722854f0a96096c2498dee84b739142a8854f089a4edc12d41e380121c9c0bd800882a7078c22681e30012129c02b854f0a96054c1c0844b1b99054e0f1843d087e054c0048b9d094e049402b8e450cf6070c39a854b28d6134c7828429177a365c4828df883c700242538b9d04ba078ca35888884bb014c722868108a1014e22b8c4b0ace014c22786c282a700245ce84a702a64b240f1c0571c8a15442a6854f1c022fc46ff8ddb0a5a0e5412e8db882a700245ce84a700ae0e4c2a6854f087a538c0f1838102a60ea41ca8e088703153c2a58def072a382a0a9c3d9173a10f4a7184e9081613ac21f84a70ace14ac649874902a64bec1c041e38012129c22581e2855310a478241e380122e742a8854f03c64b246dc41e380122e742a6854f0a9610f4a718dcb206e37320c7c5510a96377a065c0571c8a10a42138f0c81373b8c1548f0480af032c76580571c8a00242de83d90756128c23d953f097e399c7158efd1e02026c1ef8ee313023b6a065c00900ae0f6476580cb0cb616f42a8854f075623542ea84a3001e00440c78621233e156c20581e31a4a076c1e9418f80123b2c2de80cb00ae0f6432d83ab11aa54fc25185d500221054209950f089a063c20986471daa17443a79360831f152c8cf8ad5170201ec71540cb9d96015c1ec8e4507763a8c065865b1dd5032e00484bf1cbe25d4773818f003e10aca938e2501ea032c3bb87b32dde39f21ddc00907b212fc1de8e5312ea0eec73543bd87b200242a88975077a11ec24e809b1de6315441f88211e22196c78643bd879200221ddc42101b50e862da85530b96181a192c43d00be11e2154c5511e224ab444385ab05524ba212ec5510a9e112412dcc411bb602f459340579d96015c00485510a9a153c2a585bd04b6097427d83a107760c946e78dbd1b9a28a4ac88181147a193c0dd83cb0bc90c9627d95d500120f9c19243bba76e096a1d0c25b09f65754004854d0a9e26041d081f903764bc40c084491b96235426343a184b6260427d95d500120c962de8325098e46dc3a6432589f615342a7854b2cd6386212ec05704b600242de8efd094625d441483e700220054192825d06e60eec1d084490a5a10421ddc58128d6560a1d0c44b17e109760048729001215442a6854f07421a74ac186690b0228d4433825c874315442a6854f28d60e8412e853c874300240c094fb09f10c9600488290026128cba08533124105d60ba8815078a3bba12dce4504b61a04722425d8892380212dc0090b7a25d41d5825b1cce063c77e425b8a9a153c2a58c2d1852237c61540579c8a0974004805704b615442a587c31a1e1134683425d8012391402b825b0f86100212dc3e7097d015e0048057252e3b0202bc32500ae097440c87b504b6196c769425d8ee605d4747825d1c41096e192825b1c420fcc9038ebb1cf216ac74f8253803e094a12dc3251d3e5bbc73c4057864a3b442e183bd255621fc12d8ed300ae4264710425b864a3b441de80090b720e8412d8ec4874300242dc88131042364c20484211d2a3cbc767425b8c2a157a02bced1077a20643da859f1cf200e4154805711663a3c12d8e8d1d750c9694b800885eb0ef40ba8e30843b1994087846083570f6c24683ba8013002472292af08063c220bac5510a9e05d208bcefd1d56109406d403f8152029c3304029806a00fc70f40099e120c94004803b085237443df8f09064a045c004803b0b4e10a41d0880910ca1a1c77e8f09064a045c00485a70852144401480db1d4500a62a6854b09c616b42268df2801300247658117064a00a478487df093e08747258e6b0d0e219444581ab05ea39444618e56843b3c242448ecb005200243ef849f07863bf408b8325043a3c242a7854b0e1610ac343886511160bfc0d58e71074e15943678524893f127cb9140099d96122408b832500523c240048edf1bae20fc43186871dce2f641e1c5af1cbd00267658489022e0c940148f090a9e152c4c086370786002429386f71bde10ac77e854f0a9614c433346f7898e131488e81db0e8a13d45ec8e668a4f237c37b40098a9e4e8ca2780091dee))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c394814586de4e6a090c727039a589c1b981210cda5abc39481cf0afe1a6c23a814503c60ba401095f5023e0a4c8cf89f483c70d74028835108ea477c74d8d56839f1c9c0e696270e5219b4351847b00a24e6c1a8835d1aad048633692c9024258a20c1c7290cda0ba4abb8182839b19b41b782e9002616f438e820b13fe22dc1d7865d07e22db20e4c6052a61070e2c982368307008420b88e30afe060a0e0c32304ed06ae00e89fe834709dc2e0827e833b46b488b82f32155000600094ae832b00043d040f3800203ca0c7c0010f4505ee000876482eb1c7426f41638c0611420b0c36904f5054e0a989f72219054e020803d213d046e487832a822f2c3c7be41059222181426c40e79ad61c4c0e090d280cf1b5c03340cb9d7209fa04dc5b92ed5019e05e809c80af29dc0f98149067a015c436806715b20dcc04e812b02c61e1c3f5836f2d6a5b82033c8a3013a0db444c8ac680af1d5c0f9871080ab107c23f405380521a5400e84e4807f1b6430886dd0b72007434789ff182900a601f86571656014c045803f0402198c32d86570b72025c31e86130051014e01f80531b1a0112029c6eb012e195c01f80450086250c741806700c64bf2022c65b0cae09e413f89a30c26285a01fc65701ae196c04b86eb2e0e223c47488eb1b8e42c404781b3026500a613f8dc70401002618a8ba4800b068c2a140038b6a2572000c0290006000402280051e0a165c20d8ee3012e0332002c65b0007001402a8045005200247808ebd1d0a0be473380531dde3af417c8e6707c211f400140099d0a001475e804500120be41768e671d6a012425080ca800b00a402a80451e023a140028eef00ae399c01f847d00a500fe77780571cce0f840014005808a0024002803f1ccd00161f08009013611ec2458efd02360014a978f048137227c40182f325263ad43ae8677060e4d1474840558052026c7158001008a010c88f826d1d223aac742805525b226e2000c0011db5026e75e809b1c55032e0d995cc813700040228edb1d0a0fac17c818b1ccd015602280011db611bc02a8ee28053002476585bd0051015e2428c75113d00a600080451db63b2c1f392c2800b242c97682448007168c01a839f100620ec022854d0a9e385c753845b020a1d9a000c0051dde002433580030136015c1da817902a6032c08b802909f6562408d80011e0900a604d81530052000c02b83b502f20bd4955880302c2168c1cf80e71ccd05860018f00822f026c0a980290006015c1da817905ea4aac401847b073e168c78040cb801200fc022409b81360114021800500123bbca958e668137054c0018005008a3bbc78084870356204c23d848b1042046c02ac40912863a6201fc0492a55000e06580051dde000c02283f3007e531400483f300aa3bb4ab7405587e64b4c00e8045008600242da83b5200a23241b986b92b0500fe001804507e6264c0048499022e011402b8e8f0ee6204c410803f2c01000e02b81611d9611ec00180050b520154212809b0732200c9558515091e11242d6405588f6000c002800902ea00a41cf88032556015471384991c5d05d600484a709423bca0b0c1531c56000c00085a900aa4aac4018893084a0014777811b808a3bf408d8ee282a7015c765409b8aa2152c6d8844d1b51000e02b8ecb07ba38aa000c5510a9e16a420d824500064ab41df88030001015e00485bd000a011493a849d1ddd0016022800908a60014aa085bd1dfa4a5c9618e672b3a0f6424081751c5500167658045000a121423e8e6700a706d477e4005800a200c9558052800b15342a7805718aa087422d8459000a15bc1cf83d907ba01147338e2b1d6a0124969819d121d015e41e881100a701543b98487008a38ac7488f0107e6264a022ce4500ae01140298edb0136399c2428c5503561d8c78088090706032e32d8f048137002406581530136159c0b08eee80a7026c065843d00a6054a0b0c4e324fe23e20a9d4050135039e2458efc81973b8c72285fd00ad026e065809b1c8a152c5908d1c8197032c04d8e450a96031471940cb8136152c5518e450a96026c61d80bf1c65026e022854d0a96026c07380cb2cd637ca073c09b001215342a585b90e4e18f4543861527aa065204dc54d0a96026c6f9854b0a9a391459c80bf1a79026e004809b0a621c940bd409b808a152c04d853101ce379c5de81311ccd039e02b82a91c89026e02b8e450a9a152c1548df2808b015c7228009008a039c0e6809b083a10a40a98eeb0e4a161204dc00902c219ac0e6934f031e039c02285510a96377c0f1809b277a076c0ee81c3088e12f45e241c38cd64d3c3a594f28137039c2a581cd1bce0494004867b0e7a07240e187351bf6073c00481610cd607340f180e70a9615446ef934f031e01149ea87470136096c223409b8012058433581cd269e039c2a8854b1bbe28ec0c7818103c6011402b83931c8a0f2c1e683c711c223c46d892fb0b6a026c50741e3839a039c0f1858484b7078422291b70d41078e0c781cd008a53920b0c1cd031e039c02281251c8a00242a58de703c6096c392816084b7049402280e7031e152c0e68de703c628ec2a88ddf0f3e39140048a350a8e19a438084cd07960c3c2dc816083c7152c004867b0e7a07240e187350ed239bc6fd81cf95da30ea0e6c18f01ce) (ReplayFast.packedGroup 6 0x1144066802b0172050c073826f04e60cc402a84fb0c02180c32d85df28ee0c242ea8771092e128c0b18a5f26ba0dbc2a1402b819a050c073826f04e60cc402a84fb0c02180c2ef8b8f254a0574226802b0baa1dc424b84a302c505760ae80550c06060c29484508307033430193a30055057606685fb0c06104400883af0055033605c814301ce09bc30180cd02ba196c22686030172050c02a801f013a2b241dc8d07061203841c98771085e14a4686415d8c06039c00f8601068e30e2066c01f07722e3c9b792a519a502e60ae80cd0286039c13782730662015427d86010c06177c01585d50ee2125c00884a308a251dc05c8163803e058c0c1937d16de01ec005418395ae115435792c915a1058e00f8359003e4df467093f919bd00ae0a180e704de09cc02a86030cb617cc11e801d005503360ae814301ce09bc13980550c06196c2f9823d003a14dc9d1802b843a2e3c01580cc82bb0dcc0a1810b01ce09cc02a860100a2007c30185df1592344c0ae85372746342455287ca82bb34441988d0f16ea056e34185008287587402a410b80aa06d430185fb0eda039c137827300aa196c2f9823d003a042c5c792a50056007c0668ac926fa334a066d6352d5a0a543fe402b879e033421e800f0036055422884570ace00aa085c65b0c0617ec3b6830881cf015402885fb0c06196c11e80e70ea2042c37081b51fce0872085c05101ce1d4402a86030cb608f408593a32c3a097410e843104ea069c5e5956309821b140b193b1003618ba085c0e700aa196c24b84992c3a457c48a86d481cf050c00f85fb0c06196c11e818301ce042c18488a52a4e17543b6820f001603d453b887505fe094a073c5fb0c064b0c07384b08217060c23d814300aa1804028801f0c06196c11e85df0392097425892730baa004499684df0d52083c00580f511a629dc56b8ac910ea01cc129815d02b64844b0b810b049a2b52129c01f21b242e416b84908217057408592172326213cabc420fa0d23fec17f8fe08393015400f85fb0c06196c11e81c10eda08045c7850322be0c940e490451ff640249b7904f27fe0e5c3dc41c983921eb412988b883934a9c94981c9230223f492241c98852465c14391788307050c02a86030cb608f49d1961d043a060c0e08b8f0392083c92f850f052b55e421487ad232e2dec8bc41c9a54a007c66c930d061a4dba0c1c23d0cb6180c9d1821d003e097421b8275159e0724684414380aa1804028865b0be608f400e88270006050c421837301ae08741b98603052a114421e8182852b180c226852b02c6104496982008287180402a81430a6a1c820a1c6010286035c0c5c3730e41050e30184510be60074028800300aa209c32d823d261a1ca43d7821c81cf180c0e0818b0401015602a86030bf61db407387712bd6007c32d85f3003a50140a1930d06fe114404e81d30d5616fc86982f922a5050e90b9213085640f2073c60300aa175400985fb0eda57aca9386010cb65014028801f068e23a40738ad7158a015c56a40e7852a039c0a180f51fc20bcc81a4143a2ae10ac7fd40e79c9a3c8202ac0e7055218042fd865b2c4e2e7c9d4956128b2564494e805481cf196c0738142849b113408940e7a55e501425a80e70cb60b9c02a801d197201443018451088233044e988d7035a0932173c60305ce0704100818b05510b9e17384b501ce0074a02865b19724c344e98cc085cf0aa42fd860101ae0dcc5cf42a98cb6050a142c4cf14b509ee20288e884e3016471a425d8c02014412e952704e617ec32d85f3003a1b548af814304e22004187891509322564ab0427184ba196ca93827322be1b5448a860100a22f2212ec27101b6444417c825c84e3036c852425d84e6096e06d91b2848b015406d41cd8ec211420b1c6030c0217ecba6876102c5070612281cd038218042fd86032e9a09c432d823d0eda0e1a122c245039a18043018b98848b07044a5420b803e12ea0e6c1c10cb64a0c0e6860315160704138865b047a082c10ec30901b6409c88891e311e6474a105c20b25c659ecb5696350ffa0b5cabc420b85364b8cb3d96ad050a1ff20e6c1c10c0217ec301974d04e2196c11e847b039a082c10e81c9a5c6072210eca7715ae2b2c1a1915e841708f41848acb053626240f1c0db2221073630185fb0ed90726b56963505361ff421489888383070498280210ae6070630085fb0c065d34986418388a2192c29f416582a635a4316819c82c318043504145871a5322097c1470f0a1e0a090c319064609d2082c1050e521c9c0e68144820b19b4082820b0e521c9c1eb953102ca04840e0812f2c4e0584028802707b2060c190808b2e221e9c8cf8b2e83070d1c045412f8cda0414a9884d903821d2c0b2812107ea110c0e48161062e01441ec836f06fa060cb13812f1161072618a867726be580c26441c18cda0414a98871d038213641b788b68383022c0ba866d020a54c40b08319038104163938695041619b40908a370cda072436e808b0209059639381cc824319b438e81210d2a059410589ff0e91073e6c5840682cb048434a83730e521c7439386d10cda1ef4b01953905ce1d741f2947306ba004c00d823b0762589c776919f013a362c95d8164824304840b0c36f2a710486090817506320c8c0e785b502c1073e39381cd0cda)) (q (ReplayFast.packedGroup 6 0x2b1c10b82db1eb9000600f82cf01ee03c46688b6f199e33741bb814902ee00020e4c01f0459071615f92a4826304c409a8b4a812b08f404581c5012a196c12f4095847a196c32b801d00c602542dd82c0838b08f422881fb25b6196c04087dd21610706809822b0ca906d63f18678827b05c4141813c834f052c0f8807b076d063e0f583432e05060e015824f0cba3bd43654163853e569440240f98f121e34970878101f10586a25818e822b045406d8a99169a058c5f28079092904565a681151532058c5f280790d92036c227816082c7058c5a694c3089e069c60d4163822a1b245a68163186e052c0da80db1876060c611802b0896086c0359415110a306a0dac11506862d320b1ca9903820cc40b187611875058e0b1811503820cc40da8c1b1846036c3ab81f52a0a0dfc5a6886f03ae01ec1a2878102022f9406f89b3181d07060b18c23022a036c0e08c3b0eae54140b38b4c8383058c6118b4d00f6058c0da8c1b01b6530c24a41b582c62d340d3cc23022a2a6449d878d0f020cf40a481831876036c0408c0f01be051a0c1c1150eae504454c4163822a113c61d87571532058c5a6844b1866541443487d11062036c1a3900f202626b46074163889e2a6408a86c901b62f945a6807902c3112c10d415d85b646a208acb4d022a30cc225816102ba2f940d3809301b60cfc7b9415d822a30cc0ae8a9903ea30f406d84b7187e112c5a6875506d6308c437807b0f02040406f8c0f201e517460d411582c22a6461e80db02c601ac0d38be5096e0dfc015818304fa2d340eb8869042a01ec3e893af1846303c465939f022a0f020d3ca9900f22d320b1cc3d02c22a640ae81f501b64b443bd87d10f0221bc0c18be502c6306c1bf80db03aa075c108970d042a4ebc607939f045e36142f5418382ba2a640fa8c3d096e0dac61f416381b608f40458b4d06723dca0b0cc3d0692306c5a6814915320d345f28079066205740fa80db29be1e1c3c6878b0fd61e044368161184654140a392d10e62037c6198311038a303a0b0ca99187a0d345f28b4d00f20d2460d814906620574a6f878d0f0207d406d92d1089630ca0aecc3d187611346198a99089e308c5a6807b03e2036c968877f103605742ef93b5186e00ac5f2877b0fa2020460784cb129e306a0aeca99089e308c2268c33169a01ec0f880db25a21dec41787d1010249246078c1b133a253c61b8be5069a5afa096c215216104868e38355237903560158278818f04b4a3440858a2e3312024c085018e001401488cb005616340244085800a00ac014801d0b1a547c60f86432c321a6406a92fd010a113c3c940d5a98e016c13840858052001401580c7003a547cb0c858d0c861a64a668647169209b497e83d90109031e002802b0052278a042c245018d012604b8a6c800b0014014801d012e1bacb26816302c217bc2fb929b0bfe178433c86fd0fce11444888745010a302c441815d0dba111c06a81e1009246dc185853d024105860b08163ac9a001400e86430c8a1964b0c89a70d32022c1fa85bd04d5057622395c50f51021600e8745010a2842090c02b08e20e445f48c9f120e31a202ac06104620154223411d8b924702063c8ff12a5014e06b83e700a6112c1f483eb000a025c03180c7224e1972063d39706da1b7c233405387d60fa426c4005800a51640d9800580a600a400e800507d2086432e40058052163402980050f6e11349dd400580521634029801d134e11445b2951f088a17dc94d8121018e1b7462b8557096a12c437e97390009031e10080c700d21d146e340538dd6007404b80530bde0fa432c84b90216323446b4053812e057401481631202112cb5e811d2a9a014cb8b961d2d565d04b064163812e5b4c0b0c0290cb905761f3940a828747fc7b3865c8243010cb94411d8c321c6a085c7450d7208ea066ca950525031e2fb802b04021b8c2f68ec880af0164223403d80ae2b12015c03d0056036c066403d8056036c06390a50cb6478c01585fb0c0608f4888803d2586409c9418bc72af215d4305860d0f5a474c8c3883b021647943e391df0dea0eac1d391db08f60a12085c02b0cb6478c11e86030be617ec06392c32222409c00e8bc70c12047418740c7a14a196c8f191c12222031c0859282818f16c4015823d2d5226243d8847b2d32220406381608217444432d8c4911b6180c16680a706ba27e4146812104460afa066c0cd038209d401586030cb608f48f19111101e3df40468033151612fc25291e50f8e477a066c5fb0c0209cc88891b305f60bb48f291a90173041477d405589be1bf46cc402b8056180c32d805523c6477c212842b238257ac813405580aa02e429480cd00aa00ac301865b23c60e142269027084617540ec91d2819b015401585fb0c06196c96188ff089a4bca05cc05500561804301865b274623fc1c2844d25e614ec29588432d61015601585fb0c02180c32d85f3047a007402a92c30cb223fc8e091e3222211440208425087a477c16a853b2cf65ac43a7800326c2182449f84dd1d2e1c2423d884280ab00ac2fd86030cb6478c8139111070a10ac3b6877123be42942518d5e8057180c015844d27ca00ac02a810b028602e40c185350a521804226801f013a014406680bd0d3e083a073c0e1085d033656c8ac315a617a4566402b8c06) (q (ReplayFast.packedGroup 6 0x5094005414f8cb60fb42db83ab2c46269a091c1c32161021627f8cb1010a331a084d0bd1996147465e40fb8056181a064d527122101be30685ab007218d41ea80c9110e01bcb6540f78056583c079c02b122102c63248017003a02c42ab85ef005603cc5a0861f0db60e3c06640f3869202c600b85ff0056038a00bc649272e005c3249397003a03cc92480f702b20d3405840f781e64e5c32486e706fe1d3c0eb8a4e81e74e5c00e864900aa569200bc0f30b0e15fc2c78617138e005c23b8b4081e7007402a86f302b20b2204fc4c9098a0554152408fa5b600145ac407180560e82033c13f21b1000604f8001003e31cc000801f00ce317c038844f18c61d841988b55155220b43c68781284a020462e80df029207c406d80fb05ba5a5c2eb40718002007c028801d00e22aa404f8c7318de2d540338c5f02920e7419885f518c6135c63485ff0cba569409d80b118ba018c047808b1656553452b825926f9027e00f8373013a00045aa812b00ce396462f814915520dbc0798c6080e3000400f8b5500ce317c5548c7100e231cc1b9809d1e66229a038c001003e31bc384801f000231c40338b55065a435c0f44067803e00045aa8067013a0dcc0fb82c318e64b6c638868300e203dc6374071803e0004033809d03ee4b6c6388b55155202042268c5d18ce036c3db844f18d20e8c6314067803e00045aa8aa903e20074028818d00e231cc095839d06620dbc04f8c610cba03cc0a58c6b0d8a2f1426f8a1f18c654043c492e1189a019c06d40718e120634028807101e34b6c3a4834903aa12b2038c01f00022d540958709031a2aa40f8805118e237dc3a9868322fe55a46368c6b0d8a21e2000c07101160004078834f122103c61b7808b00a203c432e815704c903c6078808b12220004028836f0d3e007c1b6809d1dca04241f680db016e06fc09f8d8b0223151c86941098116007ca128c5881e30db4045800100a2007c3b0844d069e3b941b781570cba1c8422780db01ae50943428f952a963a74209815080e3007c00e80f1013a01449868001069e0dcc0ab865d0e42177c045801f00e202042278123284a5c9c1b9801f02122b643418fc082130dcc00f82cf19c61d4c4aa87b704d101c6028930d00020d3c1b981570cba177c161801f00e22e0c53b8123170251f40fa846d02122df4152948480e301449868001069e0dcc0ab865d0e42022c16181f7003e01c456b8d011a86351c16780792902120cafe8ce11a6634e442f96e509be071411f8315058e28ac7ca407180a24c34000834f06e6055c32e85df0586007c0388ad902b62b52038c051261a00041a7837302ae1974390808b00f201c418a8c5881ef242406d40f1831a035c000801f01ee03c45c18a7716e62e040b887572082036a084c01f0212112c1da83e316e903c607b80f10896007ca12808b02224eb406d41118002007c56b8ad5068a053a078c01f01ee03c41a2811115aa053e3ab812b28da146406d411181ee01e4228808b00020cbc32d85f10faa0a6c06d8f2108523efa078c14f01160004028801f15ae34046a18d2b00f20384488817106ee0cc40788149029633d469c86c508ca37946a38789178a4b844ed8d3e81ef000400f8081089a048c08880f715ad048e00f972a822307ac3b083310102007c07b8ac3158e2b341bd88cd02e2113ca1281c901e2178c3e2942102925ae207bc1eb0ec20cc4040801f059e01e466b8cd101c20ddc0b880f10292052c667949319b503c60bd8838816319745a086170d321cca04ac13b01d501563188a60800b001411e808b17d1013e8cf804c800b08f40458911047a00041be805506da02c402781dd000a0252027c23d06fa01541b7836d011600040f282550e0a5c1c02794bd01ed02c633a8d4904a9013e11e837d00aa0dbc078836d0116000436e80b104aa22fc3a383650e0a08e416394fb01ee0d8402740f79cf615a414f404f83c21264251812312fa035c02740b18db21b741b7836d06fa08f4045800106ce062426f864d0a8a39ec2b481fc80ab0df40008c4500aa0256099823d0dba1e9202ac23d00020df402a83732512081c0cf8255117e19cc4968239264e0254a7d94d11456044204ac23d06fa000402a819f04aa0794b834055988a081c1ba86fb00aa04cc268813f2e961584b9e40558db205d43478695142500162688e9d149a1f8c45d4001847a022c000800521620154132928900a20df404a8109046a24b412c858703ba02c204ac23306de02549d880f1846a24b4bb88ba4812b188415e836504a9015602880050d76223c1a494dd0e9205d4986835a800b17fc04a837d012a07ec2f785f7134e0074000823d011603c40028201269208dc35d801900a900162f785f7000208f404585eb000a4ec2078c5ef0bee08f40458241251217acb3b4095a5b60dfc06d823d0116007c02894250cf2196c33a86dd0db600742fb804918ae0e3c1ba8f9505c23c643b681b7085210ac71f4001800202540788349047a17fc2c69397046a42c201dc03b006a010478940f1800208f404585ff04bd000604a890100020732002d2a90369000600e80950b1a08f41a486db000230742ab85d9071e187c06640018dba1b6c1a483310bee007404a858d047a022c00f8051000a509433c838f0dfa20340e28f951e3204940008ac51586) (ReplayFast.packedGroup 6 0x363432b801d002e00ec48880150f9a0d3a00ac055001600546c6803b1222005c32b83e70b76036c1e082a3008a12bc858859a80ab002c6c6803b1222005c00e85bb0c4a589c06b8a5d009649d404b95a5008a05f48588a9f0b3606fa01dcd8d0076195c0058d8d0b76036c13c8045049e198c549845d0766004c5174045802e57244cf95a50c26184418e86c7008a025c0d7893c808b00541f382b1002e195c15185bb07821ad400e800b1b1a036c257891d074a0d4c21a8132802f005400e844b0cae0f9c1ec800b1b1a16ec06d86c90052005c02a83c1133e18243098611138e1aa435c84d906621b64257834d01b62e94858858b12f625fc65b8cab18f232245598caf018619fc3448641029a518c2e2838a802b07142dd83ab1b1a00544d3824f008a0a8a00ac1c5134e1c9c00a82a2838302445af40159b1a002c06d81c1001616ec1d7800f038a235400b89750e4e14e433d80150c4a2604749810b05be42c43748ab3196632dc0df81f50e1a146c7378114838b16ec3b680db2d610706b3982d8837f2acc6598cb7010a32c40fa86ef0e1901c632c8070835344347a383e1222905a630d861f0aad04f6165855505e2446201dc02b04fd00be01d92cf1e9a00bc7fa40418082411c01c9138808301044f040f18c9219143238d511ae501de3e887f5027901ce3248647133500f60398465013a00f40da80f10eaa01cc232809d007a05a4554930d06922b5c34185e30a0100f603980f10eaa05a401e8ac515ae01cc1ec8a83284a0d340034073866a0cfc0398c5f066e0aec03d895b11d60272039c33100e64c3404e40738eaa594c43592e110d21f441a1833f035206fc19a81f301e204ac1808b7f0a36256c2b1896727e601dc03981c702de2b5c46788d315862b4c56386bb001a1dd43dd87c90c7e0ae415b82210ae24ce20dfd00f155106a619f875501e201eca82895b10d221bc04e87f50f02051c0e381cb01be2894177836d2a1a31848078cd082d3059ca8240f1803e03c40b48683068607cc3a98001035200f4a8281d110d600ac480873910fa189438741a986860d1c003416981e20d0c3418753003e06fc0008ad503e201ec7708cf302d206d404e4169803e06fc56a807b01e20d0c3418753025637940b490fb0bbe189448040f181e206a20dfc0f10002007c3848761280a0d1c0df868303821edc294809d22fe271467841c18d4258b486c8fab1b160db453241bf8ec200041a38331280a03c400f870919ea2b5c416878925c206fc350805f1a6658b43af41bf8f6e14a404e83011a7d03c600088eb00a200041a6950303aa1c241ba82eb01e2007c04e81bf15fa33cc19a800681e306fc00f809d00a21c2456a846501e20aea0dfc9cb000106a600f8ad700f606a404e812b037e113406d8d2b01e6148c070898a837f007c57e8d428353007c56b80010e1206a46a1848328ba33d40dac347261906a600f800102b65724168930d068e0db467a82e51a020b6c3db805f2405019e0338001003e4c341a3836d0ad5019e00f8ac9013a07b46888d130ea6421c0008b751732435c095917f1a1e55a4686815b1a160b4446f8066831b007c0c68ad7000200ac1988347120206a469c81b50306572416295a50d8e18420dacb8319ea05246a18c392822214c24180e91a5506a6000802b1202014438a81590352185c54387d683530004015818d003e350c19889010c4a2b5c0fa8b830e2a4ec495281a9044e351c23294e1108e027469f8d330dfa57820d4c18308a10636000802b0662007c1a389010c4a063401e875703525414436886b113a21f44b6828119ed06a60c6801f00020d1c01e81f50eae0abc11e82d30fb64a9c01589010c4a0cc40c195c900c633dc09d82c501b656941e0839307ce23141f781af0c22145c952842d03c21aa436382151122131c8618f1d092e3b1a0c6c001005624041a383310e2a007c56a818d1872060cae4806319ee04ec16295a507820f9c46285490aee15041588af4831b007c67986b1170224ec415878f05b6228467f965b06de33da0c4d3711d6d060e0bb80512eca018c2dd818900021c540288215044e1f9c26f872b0406018c0008347069a19bc000801f030611741218f1c83131c9c0bbc00102b700ac480405fac0e587a02bc05f00ad04c604291de81e702f405f809c808704c46134007800e03cc7cb959d2416001c0798f97031244b410380430cb6195c8d99215000219f490683eb0bb60d2c59d889503820252021c043047a05da0aacd050bc6347a021d217241644b40ad80f31f2e010cb408155241d056e90b920b031240f40ad84d5178e0f64305920f25c603dc8fa4189a3660004015827682ef00048d9415b81e63e5c003959d22bd055620d825a81e7055490a806b01e5055e02983f482ab177c03584d882a300ac04586331221053e0cf81a903cd03eeab5873f09c22d7a04cc5870afe03ea016c5cb01f5002e005801187da16dca9f80f28017053c00587210b6e0fb40a780fb0b960ebc00985070056173cba6865b005a0044a9f876d253600043f1919f284a3d1c7c18f311e2e3e147ad8f771ee23da44f88098829f0fb42db83af002654fc3b686dd0056196400086790a0e04ca005c3ed0b6e002c36e8da501f5002e01583ed0b6e0ebc00880150cb6053c62b929b01f6173426f87e3233e)))) (q (q (ReplayFast.packedGroup 6 0x29c40248093280a0534b398917297a59fc8518c9a807f00fc05c814d013616e41e040b9807e196c0588169143a17dc36e86db00921964005802d0ce22a74aac8197023d026e024808b0b1a19740189619022a0aac09f8bad0a8e2cc201fc349007e05a42f7836f019900fe4d0814d0d2a1b646c4803f03564e5c38b828e80530db405c802901625062014c37306da026c00081f7005200f463085ff249201bc0ae8c5e805300a405c402f805e294c06180d90206030c5a781a9053a2cfa014c02912f102e604d801d017203941b6837301f201248cf40f998de2d546348c7329163182072c04901720dcc07285ff233e00f2072c65d0c8e086422840b986da07dc98692db0b1a03342bf858f02d228da01ecc6f16aa31cc01e8c62813750143b08349089e1edc9e481f706da58b40dc806f0126000405c9425026653ec5e1809b019a467a05cc0011e623dc41798f4680df01bc406407380f2166409580f880df0b8c0398118805b007436d838e8007049c07287090b6a1b7439480b9004e00b409b80030c120592001c71d0b96007432c8002805b478c77c802f0dba298c39486270b6a1c7401683d90b96009c05c83730e120074037892b0c5a18242ee813e80df00bc31380270ada221c446883b10160e6c8e1910d2046469c8df8f7507121994087831308be01bc8de84cf074e460a09bc47b2a663a82093c65b23c1042677692fb1c260a2206ec14f09a1023ea3a94c8810b14240e1403b81ba0dcc01d96a7021100ee27d940501ba049c28b84fb010a06043b581f700760db40dd800118de023c3158133033a04d601482d080771dac55e801d026e4abc0c0836d25960004637862b017e0ffc01d902c824f03743db8ac109f603740428c73017e1dac093800103ee06cc1b6808f11b5049e00081f703021dac1b681bb011e04e41ff881f094212a427a8911004e1c040ac863c81bb0374b53847281bb049c06e96a709f62c2428f8cbd157a02f45b486f9026a13d40a580c5068605ac0958a1503221e643f486f909ea076ca878c970ed24e2c4c68c6f01ae07fc0b9867b2aee1a4c181919f191e49dc8c586d301e2542a0b9c0010df213d4a8789c907fe195cae9414b83a61a5c06b800107fe4b6c6a4413588d211ac09a869701ae58a400083fe826b2da42318cc30296031409a88570f22063a09ac45308c653f4661412781ba5a9c5f640dd89f6146459a8b190df22d1406e86d1018a24c43968b970cf605d435483430312595206ec6f9126218e431d80010bae035c32d865718421eac1a78b5b204101ae06e809d18de07bc00084fb1552049c29786f918ca175c634813502e639b407f950700d6071c06f8c670fca31743298757178a031435b86790ede19720b9c1ef283d049e554809d18de00046398c650eaa10e4a5b40dd955214fc2a1809d18da31bc0f784fb18ca175c0f1872f0e6e1d5c062869701ba4d4c43940dd82e600041fb83f918ce191c0938c5f046603740ca814916a9037606e80df257231720f1cc6f18ca31b40b9904083bb5a8413182571ead07662068132825f19cc09741d187be43ca01ac03504a107260ed831a838b568c85241c1866a008a0dfc08b0fc1065e2c489b4832706b4259417d9d9a09920a6c50b0dcd02ce05984c6825f1acc48141298a1a064a061c01f0185049e1948504822b082471440c994ea02f45a240c598e203245f78cb5018a049c06b8001022a2daa064ccb5024e329c6388001019233249e48b6b199a18ac0408abf190602fc06f812f0f6e32fa093c0c9089e332208ac09313d63c5a064cabf196a31c408a8bef0a3202ec00081ef024e03fc3be92e101920662093c11517de071ca004115996a31c41b68373193233343788129157d042e3aa8a9a81932dac0958bee81431d54a82404587b245bc1d696728047008c1b9811515022ddc05d80d706de036c7f7820d16be00ac25b8bbf008a1c9c8cf865d272e265a022cfef07fe40bc36682ff2042092c7e9402397822a0406d8023177a02040fd8b8d01be011405080c92a062d7c04980fb02161a2c5db87b7089a049c08a8bb517364c6c356410b81b63e12064c0a1008a008c5de8bc11502036c5df86830192045408594c3140a0ab45bb80bb205d042e06d809301f63e12064cbc1177e1a0c050804500462ef41b68b77140a530c5af809301f608347ac40a18046113c5de404580462ef42278023177a07ec06d8ba9122e0dfc22680e522de59642c885a12bf5008e5e0802303ee0db45bb8ba3008a13ec289857b176e028416d8b9b036a2ddc5af820d03c502860fb836d0ed6023c06d91a8811f201c26d4055a5b60012022c6f1150207d4a418683177e540c02282db011d011654081f50eaa4e5443487f529ea1bc406d835715c6071c15080a080472f0408a94cf16ee228c43592e11502065c0e38022802b0054031403bab4a23c2008c011008a0154124803a808b015406d803b2a7e16f417e403b8076036c064804480ab0fbc01d80db00aa032694b95f704fe099465a405587de011606d827f04ca070201dc03b07de0114373929701b60244022827f06422d7a022c03b0c0a032201dc00b01b61b9c2de953f075e003c92486e50216001c14b96730665005e00a87610b76005422783af0026003c3b6800b1b1a036c16c89172ce65b4c13d8132802b) (q (ReplayFast.packedGroup 6 0x106020806480cf0f64031405980262444015805880cb479c8e689992385018e00981cc80c3037c0708d6280bf004c986405b8166080202cc01304fd011e32d801300b2011c02d827d21960f9c52c405b87d6551cbb68be080b3011c32b809f0026196cb5f801d0d821b1435e84bd14922254162861700b209f4aee80b280b31b0400e8895058a185c009865b0d8a0fac0768276808f022c023401f8002016447589cb096e007c5648b751a1e027457e8d1280b300ac00e8051120201643e6806680b300ac48080130ec2007c61c405795de2c5457d8899162d011e0098910807f07747e4402fa7ee1c0c9d7402585fa084c09e4003804a035c2ef800b0056000400140258dba062a00dc37301ae03dc1ec801b0016196c015870900020e148e0928323c6023406996991b21006e38e8070802f03245a28b6701ce2d8200ac33101c5004e0098373002a05641e0401580260dccae495a5007e007400a80470b7615dc0d580172b82025c3118f0e802f25e400983732b92569401780470b7606ac00e85770c7a005c35a803f002a00ac6c6861101aa085418e954f0c46003c00d802500ca0184ad0844f00ae0d341b6829919ee053c0d8907d0a9242147ca821f0a2e03d47fe405781aa0c7400e834d0d8e0d4c2e98d4c808f018c00983732b92569401f8015068e07dc1b6802f00de235c084819f0336035201fc047007e15f2023d3b10c2e004c1b982c4807f005401f844f016216ec324801306e600ac1a382a307825694ae4959d0c7a0f9c16381af0c2206340f086c7095e131c3ad865f092e25e402f403f8c9202c4a3e801306e6005401580471d16020401f4025804a015c00c8015001e035411294bf045201a4032806100260dccad2802b0cae451c22881f9033605fc0c08179056615a450184fb016625e41024057802a009406a822900260dcc323815901d5009602c805b002600940d893b6804b004c1b982c50c2a0092017c01d1dd252b2012c65700ae1142009c013004a1c9c01740258026005432b834d068e0a8c0128ef11dda23da012c01501aa004c1a380250cae0254228403f8cae00542dd8d8d01aa03ac2284025802a0d1c009801d0102569401285bb1b1a451c2bb88e501a9009600a8657010211341a68013007e019c012802b0dbe05e2012c0152b4a0d34151834700563bc477695fb004900fe00a95c9068e11341ba818501ae004c01f88e705b100fe32b801500560d34151801322de0d1c7788eed145d004e00a844f068e0d34009806301ae16ec01583e72b92267c1f783c12b4a184436382b106ea077c14f854306e1004e00a80630b76093c1d9808901aa18e4009800f294e0d1c2278657134623a45008183026500bea038015069a00bc32d834706e6035c127813f08a200f400f80db1872362cb76843d0fed00f606b9699061a409a017c4ab002b00f401780150cb60004040801d0cae1134858809b069e1f34a02961d02760b141e089d91e1625e4b7283d1037d00f600a808104b200ce308865700f500be2278015805e000432b865b011600f403183e7002a00fc01d91e722263dfc8e680330b4a26a410f80bf2052589c09a92af00f900fe85880a1000900f601e803f000b00141a7403f807e195c050c31d013f184403dc4c3058900fe32d90b1007b022c017800123be3df401d80fa805f000432b865b066213ec01781252b46018c049807b007a42c48b7813b16ba32a465289d92b5e5b94650403d80f6195c01795a300c6114409d8095063a2762017c08b00f6196cb0e802f216200f42a190b12b4a0df405c966902fa3c5201ec1f7034a19cc30882c4805f01ec017803f00c600f40ac8adc807f0004151834f038a267c78582b4805f022c03d95a50002196c00e86c90052027c2a1806b007e11ec01785bb0d6a59a454f407b8e3e18ec31c801d0cae01ec578407d82660bf432b86eb04f501ee31d86390a41015603d8dab00aa01f422781b51bce008c47580a080fb01f406b830d00f636ac02a80db089e379c0119021069a0d1c050cde9282a365203ec07d1bd202840e08d94814301ec6d5898700a901f61a1802280f72c6c01181f100f6015406d807d1bce1d84a61844d066236546ec882d28064b4203ecb1b004601ec06d807d10de059c3c080fd05860c3203ecb1b00aa51a40508de9096e37aa02ac07d195a015404580f901ca37ac1b980db01b1039658d8de701f2039406d875508961a346ec40f9995a008c03c8b1a81cb32b46d5873b01b613ba03ec0db195a03946d58b1b00fa13ba072ccad1636039403c802281cb37a406d844f1bce1d5c2258dd90d1a2c6a02ac1fb00a90366153813f1e61033605792dd004d01fe58780cd00fe01f454240cd956e01ec5b140c382aa319205cc7270af102be4e086290241027e04f80290555027e014809b175a044204dc049280a113400e80290136113c049808106920cc404f85d70092113422789e50282245c3ec409f89f62ac45ae8be32cfe25cc4bb8c87193a31dc64d81eb017a0de40a480e1025219040af819902c2328c03680750f2a1e6c3ce816f02da14a4295882f0f0222bc3ac813f193e32a421d80ff10fe3f9434581d10b29026e32c8c57005a0dd201fc349007e02040fd809b0db605a42268a1d0cb21d44016809f015d026e01f844d03f6020422789d70002) (ReplayFast.packedGroup 6 0x12401e8043059a45ba021c00d00ae0d3a020c0d7036600f40018013008200ac0dc9333034206b425a93b700aa11440578441087a255c71a967b02a22fa464f40418056035c0d9803d0372000c99981a1035a004c2ff80b70bf2015405780a92bfe0fcc225861d10f6044c3a8812f09be0d3c463831f032500f6005804107de00f2020c04101ae06b4025892f29b209e406b81ad125e004c32e864921b9010601e80132e2e035c227804b06e606e40d6896b130616cc497805901464e7c0e490b1026100f6009964d16c9007600e8a42806f00741fd401ba9d213da00ac0330cb9002600a800906fe04140ea839d006600ac13f80412a32207200ac0150066002400193972c4e19748cf836f132d005601980090006240400e83730cba191432185dd039d002601980092e2e19743968647002a0df400d962d094a00f200dc03300120dbc9cb865d132e2404b13801b233e00dc1f783e7095e3c1c3e98b2d043e444201bc0090066006c32e864712021144b118043003f5334022401b806600241b793970cba265cb8b872d1202589c384803700361e5c0679699003d00f64558718803f00cc8e091e323a6461c307862c80370054019800912020dcc05b803c802b00cc004865d0c8e5c5c39689012a320dccb138a550ec2017c00a808b07de021c04495f705fa3a7408d85c7019e15640034015801200cc3b0805f06fe075c0ea836f272e19744cb97170e5a0054b1680dd094a126c02d8fd4802b0024019890106e6589c0198a552bee024482c9026801303dc01580010116006c00494050a6a002cb16844f003d002600d802b003a00cc004872d143e288c00a834e80130024391802b06e6589c01986490162137ca3e82f725060182004c72306fa00ac1b9836f008e01942fc8085001204bc12c84e70dd901961be802b06e6589c01980470bfe0d3c030919f051a265c055859c80c3022c5f4806a808f00ac000801b06e6589c420402f80665c5c091401fad32045a006c01f00ae005422680810ec207ec1988349001a2c3464e8dbf175601840f8807902021dfc3c593d713e636e46db87b71156517c6128dc122fe36ea006c0150ec20cc40408057003e003401180fb161635840f892d10efe1dec3c5882f27ae4fdcb748dac801b00543b08349001a00bc226808114fe01845c5805716ba007c0199425041a011c5d9862b222d011e53f801f27921c1c0f680470ef601dc1b78ba0805f29fc02b8b5d0ec20cc4049844d003e01cc5ba80bf041a03f43bf87c1025a099a006c01500ae024c226800d005e2ac400f8433159100be02b8ab1003e00cca12820d005e4f240329116805f015c3b081fb06922c54a128081003e00cc00e80d707721c1c0958fd3115a3a74268813f162e03bc8cf83fb0b39003600a876106920cc4040844d00ae007c183806103e201ec4bb8973018a31dc017806d00ea01a43bd882f27ee50b41fe800c80d3015c03480bf284900361bd87d1109a4ebc38187ff01a253f43dd817b021a0032017c1f102021dfc3bd878b0fa220bc9eb802e80f707c400a844d010201843b083490662015c049801f00f204043bf877b0f161f4403990b1042a2cec9d793d7290a359a039c033001602647c18f750852106c78b92dd1ef100560398057002901ce03d807300ae01f498681f700660db403f93970c920264353893e80ff0304941407d80fa343a03dc8dd00e701cc03f8ac900f6027203fc34915d101ee03983490092015c00f807b1e4a509203dc0730692015c049801f1ee501ce02b8073194a2c4c6e98baf00f201ec3bf878b2c660c9a039c05700e630bc54b81f5003e1c1c5a5965510de1e04047407380ae00cc03e8073156229fc58a965510da21ac3c587e925c237944a3820d02561d0c4ed830500fe2c4433d89c880e7015c03e80bb003e01cc0468bb10eae51a4437878104c2071c8208022811b015c00f8079018a59543ab886f0f0209840e5967f2a2501ce05d801f018e03140398bb080fb007c5648b751a2250943ab814480f7007c6168e6d1b61011e00f8047175601e464e4069803e018407f405780d201f402b82ad00f501965858ac90c562c5a02bc07d00de501427d8761066200aca6180330cba191c9cb8065003e015c69d8c19017a2a8445088af00c2311c0b88da3182e368203ec06f280a00aca6180330cba191c9cb806506da0acc1b181b9132e15ac5c489fc80f7007c420407182a601c437f899922d101c66ac914d1ad101be015805e80d300ac019865d16ca010e1b9801d0066007c1fd813f0772035c0218fd280cf00cca8c4065805600cca8181fb16c9018e2f386910675017e0198b6480bb341468a8acb034e3462020c033008200acb8b81a280b3007432893d5298d011e05e9442808300ac9cb40338082112c023865b003a004c31c863b01c603a401987450d7e068a023c0130082191c02380592bba111a02cc61505890106020961d00820164009839d00be073409d8013073a196c1b4872b0782195c4ec874500ba0074044844f000e0b0cacb85431b06061caee80b48083016404580591b1a019402f804111da036a02fc65b002609dc32b861521be44c416286f91526068a020c0590026196c13b806300ca113c044805d047a04ec6c68067008e007487a805f0082058c127866305160152032c0132c41))) (q (ReplayFast.packedGroup 5 0x4b3d83851a090016007839d002e003c019800525e20dcc0fb8019002a010c31f80f11ae642c4056803118ba25944b08c6716aa00a40628c7303ce0dec1a781072d35006632c800f0066044c0038001000a0104001836d0016009c62581b70b05001600c800f0226005c00d80f11ae602b474e80212162007c0024021813a003c00080070bae06f45aa401f8012003c000800302660dd41be835e80370024007801506ea00b4505834e8033003c000840f2e3e1044b5d80211d3a002470a806d03b100460098010802f001c0199282800f001c009c00f0115001e009804901ee001a008c00f1221001e008800f02ae016c8b7800d00c6001a008c00f00024c3400794c72cea029c051939f253600bc00c929b009e59d405293c30022012c1c9800f0066031401895f700364a5c44d80910896005a00cc00f00b60064025953d0ff6011a00cd30d0402016cb13800f298e516400c8547089a113c07b80911676010c0bc802f16b90066986805b0066516400c801f015e57fcb138015154a009200fc00f068100668d891b9217246d4245803c801f003c00c930c801f035c00740198026003e007802b0085003e019805323c600640078053047a474c21188f3222100660299026801f003c0158053003e2604b3980570896006200fc00f00561b7c0304019802a391c065400f80320fbc007401980d208f4019800f07b20fac02991cb0b8647041c28082801f01bc015844f00ae0054322844d00b6017c02d8033001e467c01c801f15b200645c2401f8056113c02b844d002a00dc00f4039889e00cc007919f0ec2016c0288a77069a0d1c48b8ad7158a1a0c44c89c5231a44648f8902f007222d2028c44f0ec200cc007919f00b60d341a389170032008c5c18b710d0622648178b7306da03ca00cc02b089e1d841a3844d003200cc007919f119a0cc402d8057002a051c3bf877b0f161f44028821501aa20b4813944f19d21edc079401980b6113c02b844d006600640078761233e335c5618b6f01c2051c3bf878b069a0d1c670893b199d006602d802b089e015c00a8645089a017a007c02b089e113402d8057002a00cc675800f25a6050cb39400f801e0064148406d942e5582034c02b00a64782032cb7918862dba030c3f502f2015a02fd6592bf645ba028c63f00a20ae202dc05300010166019891a80a700cc0ad4037806600da027c0332e2d011eafb82650189010e01993968083004c027403d884a0152009c03d002605da01ec0d7037206cc009803d00820124a8c804307b2113c029844b272e19744d786430dd6033408e815701163a3411e834700e2340c12340438082) (q (ReplayFast.packedGroup 3 0x1c019803b00124a64639806b021600a44b480c4801b003c00080070066008c5aa90b1007e1a9410a842300c9002e00380332506000c033804f09be191c3218645001e00040028007006650947c18f791e2e3e04211800d0046030c022801d00b9000e0058033001e00040028007019e000c00a91e123823df401a916a802b000c00780330002001400380cf22de00341fa80432ced00360078c9b001a42c460e8014800700cc0078001000a001c06780030022001c0078033009a03ec10540038022003c00180330002001400380cf016e106402a40058032016400240198016001421e844b0026005c003800f0066) (ReplayFast.packedGroup 1 0x26000c0278067001e137c02186470016113c00b800d065e3194007970b18de00040088331000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37286 : (runProg 6 (evenMask 217) (s37286,get4 s37286 0) p37286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h44 h72 h76 h82 h86 h88 h90 h94 h96 h102 h104 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s37286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z6915 u82 82),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4474,Z7608,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1892,(R Z5082 u86 86),Z1892,Z1892⟩,⟨(R u120 Z2691 120),Z5823,(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z162,Z3794,(R (R (R Z7048 u44 44) u82 82) u108 108),Z162⟩,⟨Z1023,(R (R (R Z4742 u72 72) u76 76) u102 102),Z1023,Z1023⟩,⟨Z2143,Z5218,Z2143,Z2143⟩,⟨Z2977,(R Z6211 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R Z378 u40 40),(R Z4052 u76 76),(R (R (R Z7197 u44 44) u82 82) u108 108),(R Z378 u40 40)⟩,⟨(R (R u26 Z1309 26) u30 30),(R Z4842 u72 72),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨Z2351,(R Z5361 u86 86),Z2351,Z2351⟩,⟨(R u127 Z3164 127),(R (R Z6679 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4220 u102 102),(R (R Z7390 u44 44) u108 108),(R u79 Z648 79)⟩,⟨Z1659,(R (R Z4948 u76 76) u86 86),Z1659,Z1659⟩,⟨(R u113 Z2527 113),Z5492,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R Z6803 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,(R Z6947 u88 88),(R u65 Z28 65)⟩,⟨Z941,Z4564,Z7744,Z941⟩,⟨Z1933,(R Z5129 u102 102),Z1933,Z1933⟩,⟨(R u113 Z2745 113),Z5991,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3863,(R Z7086 u88 88),(R u1 Z213 1)⟩,⟨Z1086,(R Z4763 u72 72),Z1086,Z1086⟩,⟨Z2172,Z5271,Z2172,Z2172⟩,⟨(R Z3014 u90 90),(R Z6364 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4094 u76 76),(R Z7219 u82 82),(R u65 Z452 65)⟩,⟨Z1381,(R (R Z4872 u72 72) u102 102),Z1381,Z1381⟩,⟨Z2367,(R (R Z5389 u86 86) u102 102),Z2367,Z2367⟩,⟨(R u94 Z3212 94),(R (R Z6726 u44 44) u108 108),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4264 u86 86),Z7485,(R u94 Z705 94)⟩,⟨Z1737,(R Z4992 u76 76),Z1737,Z1737⟩,⟨(R u49 Z2543 49),Z5670,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R (R Z6843 u44 44) u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,Z6993,(R u1 Z45 1)⟩,⟨Z972,(R Z4618 u102 102),(R (R Z7787 u44 44) u108 108),Z972⟩,⟨(R u104 Z2007 104),Z5166,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2826 63),Z6072,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z264,Z3959,(R (R Z7140 u44 44) u108 108),Z264⟩,⟨Z1174,(R Z4783 u72 72),Z1174,Z1174⟩,⟨Z2231,Z5297,Z2231,Z2231⟩,⟨(R u127 Z3061 127),Z6535,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4142,(R Z7257 u82 82),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1409 26),(R Z4900 u72 72),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2397,(R Z5411 u86 86),Z2397,Z2397⟩,⟨(R u63 Z3242 63),Z6747,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4288 u86 86),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u15 Z728 15)⟩,⟨Z1788,(R (R Z5028 u76 76) u102 102),Z1788,Z1788⟩,⟨(R u49 Z2595 49),Z5767,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3510,(R (R Z6877 u44 44) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,Z7026,(R u65 Z126 65)⟩,⟨Z988,Z4696,(R (R Z7836 u44 44) u108 108),Z988⟩,⟨Z2109,(R Z5196 u86 86),Z2109,Z2109⟩,⟨(R u49 Z2920 49),Z6140,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4012 u72 72),(R Z7173 u82 82),(R u15 Z309 15)⟩,⟨Z1274,(R (R Z4804 u72 72) u102 102),Z1274,Z1274⟩,⟨Z2321,(R Z5325 u86 86),Z2321,Z2321⟩,⟨(R Z3119 u128 128),Z6608,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4189 u86 86),(R Z7291 u82 82),(R Z587 u44 44)⟩,⟨(R u94 Z1480 94),(R Z4929 u76 76),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2477 u44 44),(R Z5464 u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3322,(R (R Z6774 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z751 79),Z4332,(R (R (R Z7558 u44 44) u88 88) u108 108),(R u79 Z751 79)⟩,⟨Z1834,Z5060,Z1834,Z1834⟩,⟨Z2655,(R Z5794 u102 102),Z2655,Z2655⟩,⟨Z3550,(R (R Z6896 u44 44) u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R (R Z6927 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4486,Z7632,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,(R Z5087 u86 86),Z1897,Z1897⟩,⟨Z2700,Z5838,Z2700,Z2700⟩⟩,⟨⟨Z183,Z3813,(R Z7052 u82 82),Z183⟩,⟨Z1048,(R (R Z4747 u72 72) u76 76),Z1048,Z1048⟩,⟨Z2153,(R Z5238 u102 102),Z2153,Z2153⟩,⟨(R u26 Z2983 26),(R Z6219 u82 82),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4059 u76 76) u86 86),(R (R Z7202 u82 82) u88 88),(R u1 Z414 1)⟩,⟨Z1343,(R Z4848 u72 72),Z1343,Z1343⟩,⟨Z2355,(R Z5375 u86 86),Z2355,Z2355⟩,⟨Z3177,(R (R Z6687 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z660 79),Z4232,(R Z7408 u88 88),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4954 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z5504,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3433,Z6808,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R Z6955 u88 88),(R u65 Z32 65)⟩,⟨Z951,Z4574,(R (R Z7754 u44 44) u108 108),Z951⟩,⟨Z1943,Z5151,Z1943,Z1943⟩,⟨Z2771,Z6008,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R Z7092 u88 88),(R u65 Z227 65)⟩,⟨Z1095,(R (R Z4768 u72 72) u86 86),Z1095,Z1095⟩,⟨Z2182,Z5276,Z2182,Z2182⟩,⟨Z3018,(R Z6380 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u26 Z465 26),(R Z4108 u76 76),(R Z7229 u82 82),(R u26 Z465 26)⟩,⟨(R Z1389 u95 95),(R Z4879 u72 72),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2375,(R Z5393 u86 86),Z2375,Z2375⟩,⟨(R u94 Z3222 94),Z6730,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4274 u86 86),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u94 Z709 94)⟩,⟨Z1758,(R (R Z5012 u76 76) u102 102),Z1758,Z1758⟩,⟨(R u49 Z2547 49),(R Z5753 u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,Z6847,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,Z6998,(R u65 Z66 65)⟩,⟨Z976,Z4636,Z7796,Z976⟩,⟨(R u104 Z2061 104),Z5174,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6096,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨Z270,(R Z3980 u72 72),(R (R Z7147 u44 44) u108 108),Z270⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z4789 u72 72) u86 86),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R Z2238 u108 108),Z5308,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,Z6548,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z518 15),(R Z4156 u102 102),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u15 Z518 15)⟩,⟨(R u96 Z1427 96),(R Z4906 u76 76),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2401,Z5431,Z2401,Z2401⟩,⟨(R u127 Z3255 127),(R Z6751 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4296 u86 86),(R Z7530 u88 88),(R u15 Z734 15)⟩,⟨Z1799,(R Z5036 u76 76),Z1799,Z1799⟩,⟨(R u49 Z2610 49),Z5773,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,Z6881,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R (R Z7030 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z995,Z4714,(R (R Z7845 u44 44) u108 108),Z995⟩,⟨Z2115,(R Z5201 u86 86),Z2115,Z2115⟩,⟨(R u113 Z2943 113),(R (R Z6152 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4018 u72 72),(R Z7178 u82 82),(R u79 Z343 79)⟩,⟨(R Z1286 u90 90),(R Z4811 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2329,(R (R Z5343 u86 86) u102 102),Z2329,Z2329⟩,⟨Z3124,Z6616,Z3124,Z3124⟩⟩,⟨⟨(R Z591 u44 44),Z4194,(R Z7311 u88 88),(R Z591 u44 44)⟩,⟨Z1492,(R Z4933 u76 76),Z1492,Z1492⟩,⟨(R (R Z2503 u108 108) u128 128),Z5471,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3328,(R Z6779 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z758,Z4356,(R Z7562 u88 88),Z758⟩,⟨(R u104 Z1850 104),Z5067,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2671,(R Z5800 u102 102),Z2671,Z2671⟩,⟨Z3566,Z6900,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,Z6936,(R u65 Z20 65)⟩,⟨(R u26 Z882 26),Z4498,(R (R Z7673 u44 44) u108 108),(R u26 Z882 26)⟩,⟨(R Z1919 u102 102),Z5094,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2727 113),Z5846,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3823,Z7072,(R Z191 u76 76)⟩,⟨(R Z1072 u86 86),(R (R Z4752 u72 72) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2159 u44 44),Z5246,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2994,(R (R Z6275 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z434 65),(R Z4063 u76 76),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u65 Z434 65)⟩,⟨Z1366,(R Z4863 u72 72),Z1366,Z1366⟩,⟨Z2359,(R Z5380 u86 86),Z2359,Z2359⟩,⟨(R Z3200 u30 30),Z6713,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z692 u30 30),Z4248,Z7421,(R Z692 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4959 u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),Z5615,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3439,Z6815,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3682,Z6961,(R u1 Z37 1)⟩,⟨Z963,Z4586,(R (R Z7762 u44 44) u108 108),Z963⟩,⟨(R Z1948 u40 40),Z5156,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2776 u56 56),Z6019,(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨(R u65 Z238 65),Z3879,Z7098,(R u65 Z238 65)⟩,⟨Z1130,(R Z4774 u72 72),Z1130,Z1130⟩,⟨(R Z2186 u108 108),(R Z5280 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3025 63),Z6420,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u26 Z475 26),Z4122,(R Z7236 u82 82),(R u26 Z475 26)⟩,⟨Z1394,(R Z4885 u72 72),Z1394,Z1394⟩,⟨Z2381,(R Z5399 u86 86),Z2381,Z2381⟩,⟨(R u63 Z3233 63),(R Z6734 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z4278 u86 86) u102 102),(R Z7502 u88 88),(R u94 Z713 94)⟩,⟨Z1762,(R Z5019 u76 76),Z1762,Z1762⟩,⟨(R u49 Z2551 49),(R Z5757 u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,Z6859,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z7005,Z88⟩,⟨Z980,Z4656,(R (R Z7808 u44 44) u108 108),Z980⟩,⟨(R u104 (R (R Z2078 u72 72) u102 102) 104),Z5179,(R u104 (R (R Z2078 u72 72) u102 102) 104),(R u104 (R (R Z2078 u72 72) u102 102) 104)⟩,⟨(R u127 Z2850 127),Z6111,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z3986 u72 72) u86 86),Z7159,(R (R Z294 u72 72) u86 86)⟩,⟨Z1194,(R (R Z4793 u72 72) u86 86),Z1194,Z1194⟩,⟨Z2300,(R Z5315 u86 86),Z2300,Z2300⟩,⟨(R Z3095 u44 44),Z6559,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4168,(R (R (R Z7278 u44 44) u82 82) u108 108),(R u79 Z551 79)⟩,⟨Z1447,(R Z4919 u76 76),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5439,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R (R Z6759 u44 44) u82 82) u108 108),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4300 u86 86),(R Z7538 u88 88),(R u15 Z741 15)⟩,⟨Z1813,(R Z5041 u76 76),Z1813,Z1813⟩,⟨(R u113 Z2624 113),Z5781,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,Z6886,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z148,Z3762,Z7036,Z148⟩,⟨Z1006,Z4732,Z1006,Z1006⟩,⟨Z2130,(R Z5206 u86 86),Z2130,Z2130⟩,⟨(R u113 Z2953 113),(R Z6175 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z356,(R Z4030 u72 72),(R Z7184 u82 82),Z356⟩,⟨(R u26 Z1292 26),(R (R Z4829 u72 72) u102 102),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2342,(R Z5347 u86 86),Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R (R Z6656 u44 44) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4208,(R Z7319 u88 88),(R u15 Z621 15)⟩,⟨(R u94 Z1536 94),(R (R Z4939 u76 76) u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2514 49),(R Z5477 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,(R Z6793 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z763 15),Z4422,(R Z7566 u88 88),(R u15 Z763 15)⟩,⟨Z1860,Z5072,Z1860,Z1860⟩,⟨(R u120 Z2679 120),(R Z5806 u102 102),(R u120 Z2679 120),(R u120 Z2679 120)⟩,⟨Z3578,(R Z6904 u82 82),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,Z6943,(R u65 Z24 65)⟩,⟨Z925,Z4512,(R (R Z7681 u44 44) u108 108),Z925⟩,⟨Z1929,Z5117,Z1929,Z1929⟩,⟨(R u113 Z2738 113),Z5853,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3858,Z7080,(R u1 Z200 1)⟩,⟨Z1079,(R (R Z4759 u72 72) u102 102),Z1079,Z1079⟩,⟨Z2168,Z5256,Z2168,Z2168⟩,⟨Z3005,(R (R Z6331 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z446 65),(R Z4082 u76 76),(R (R Z7214 u82 82) u88 88),(R u65 Z446 65)⟩,⟨Z1371,(R (R Z4868 u72 72) u102 102),Z1371,Z1371⟩,⟨Z2363,(R (R Z5384 u86 86) u102 102),Z2363,Z2363⟩,⟨Z3208,Z6718,Z3208,Z3208⟩⟩,⟨⟨(R Z696 u30 30),(R Z4254 u86 86),Z7449,(R Z696 u30 30)⟩,⟨Z1733,(R Z4981 u76 76),Z1733,Z1733⟩,⟨(R u113 Z2539 113),(R Z5623 u102 102),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3454,Z6826,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,Z6968,(R u1 Z41 1)⟩,⟨Z967,(R Z4604 u102 102),Z7767,Z967⟩,⟨(R Z2001 u40 40),(R Z5160 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u120 Z2781 120),(R Z6035 u82 82),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z256,Z3885,(R (R Z7113 u44 44) u108 108),Z256⟩,⟨Z1154,(R Z4778 u72 72),Z1154,Z1154⟩,⟨(R Z2212 u44 44),Z5290,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3050 127),Z6448,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z503,(R Z4127 u86 86),(R Z7253 u82 82),Z503⟩,⟨Z1402,(R Z4894 u72 72),Z1402,Z1402⟩,⟨Z2390,(R Z5406 u86 86),Z2390,Z2390⟩,⟨(R u63 Z3237 63),Z6742,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4284 u86 86),(R Z7510 u88 88),(R u94 Z717 94)⟩,⟨Z1771,(R (R Z5023 u76 76) u102 102),Z1771,Z1771⟩,⟨(R u113 Z2572 113),Z5762,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3500,Z6873,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,Z7012,(R u65 Z115 65)⟩,⟨Z984,Z4678,Z7814,Z984⟩,⟨Z2104,Z5189,Z2104,Z2104⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6120,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4000 u72 72),(R (R Z7166 u44 44) u108 108),(R (R Z298 u86 86) u102 102)⟩,⟨Z1235,(R (R Z4798 u72 72) u86 86),Z1235,Z1235⟩,⟨Z2316,(R Z5320 u86 86),Z2316,Z2316⟩,⟨Z3101,Z6579,Z3101,Z3101⟩⟩,⟨⟨(R Z562 u76 76),Z4176,(R (R (R Z7286 u44 44) u82 82) u108 108),(R Z562 u76 76)⟩,⟨(R Z1471 u30 30),(R Z4924 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5445 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R Z6763 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z746 79),(R Z4310 u86 86),(R Z7545 u88 88),(R u79 Z746 79)⟩,⟨Z1818,(R Z5052 u76 76),Z1818,Z1818⟩,⟨(R u113 Z2635 113),(R Z5789 u102 102),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,Z6891,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z158,Z3767,(R Z7040 u82 82),Z158⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4736 u72 72) u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2135,(R Z5213 u102 102),Z2135,Z2135⟩,⟨Z2961,(R Z6195 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z374,(R Z4042 u72 72),(R Z7189 u82 82),Z374⟩,⟨(R u26 Z1302 26),(R Z4837 u72 72),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2347,(R Z5353 u86 86),Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z6668,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z643,Z4216,(R (R Z7357 u44 44) u108 108),Z643⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4944 u76 76) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2522 49),Z5487,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3380,(R Z6798 u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z788 79),Z4454,Z7596,(R u79 Z788 79)⟩,⟨Z1873,(R Z5078 u86 86),Z1873,Z1873⟩,⟨(R u120 Z2685 120),(R Z5812 u102 102),(R u120 Z2685 120),(R u120 Z2685 120)⟩,⟨Z3593,(R Z6909 u82 82),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R Z6916 u82 82),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4476,(R (R Z7626 u44 44) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1893,(R Z5083 u86 86),Z1893,Z1893⟩,⟨(R u120 Z2692 120),Z5824,(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z164,Z3799,(R Z7049 u82 82),Z164⟩,⟨Z1025,(R (R Z4743 u72 72) u76 76),Z1025,Z1025⟩,⟨Z2144,Z5220,Z2144,Z2144⟩,⟨(R u26 Z2978 26),(R Z6212 u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4054 u76 76),(R Z7199 u82 82),(R Z379 u40 40)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z4844 u72 72),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2352,(R Z5362 u86 86),Z2352,Z2352⟩,⟨(R u127 Z3165 127),(R (R Z6680 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4222,(R Z7401 u88 88),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4950 u76 76) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),Z5493,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R Z6804 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3666,(R Z6949 u88 88),(R u65 Z29 65)⟩,⟨Z948,Z4568,Z7745,Z948⟩,⟨Z1934,(R Z5148 u102 102),Z1934,Z1934⟩,⟨Z2750,Z5992,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R Z7087 u88 88),(R u65 Z221 65)⟩,⟨Z1088,(R Z4764 u72 72),Z1088,Z1088⟩,⟨Z2179,Z5272,Z2179,Z2179⟩,⟨(R Z3015 u90 90),(R Z6371 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z455,(R Z4096 u76 76),(R (R (R Z7222 u44 44) u82 82) u108 108),Z455⟩,⟨Z1382,(R (R Z4874 u72 72) u102 102),Z1382,Z1382⟩,⟨Z2368,(R Z5390 u86 86),Z2368,Z2368⟩,⟨(R u94 Z3213 94),Z6727,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z706,(R Z4266 u86 86),Z7486,Z706⟩,⟨Z1752,(R (R Z4993 u76 76) u102 102),Z1752,Z1752⟩,⟨(R u49 Z2544 49),Z5671,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3462,Z6844,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,Z6995,(R u65 Z62 65)⟩,⟨Z973,(R Z4620 u102 102),(R (R Z7788 u44 44) u108 108),Z973⟩,⟨(R u104 Z2009 104),Z5170,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6080,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨Z266,(R (R Z3974 u72 72) u76 76),Z7143,Z266⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z4784 u72 72) u86 86),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2235,Z5299,Z2235,Z2235⟩,⟨(R u127 Z3062 127),Z6536,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4144,(R (R (R Z7260 u44 44) u82 82) u108 108),(R Z510 u90 90)⟩,⟨(R u26 Z1410 26),(R Z4903 u72 72),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2398 u102 102),(R Z5413 u86 86),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3247 63),(R Z6748 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4290 u86 86),(R Z7527 u88 88),(R u15 Z730 15)⟩,⟨Z1789,(R Z5029 u76 76),Z1789,Z1789⟩,⟨(R u49 Z2597 49),Z5768,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3514,Z6878,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R (R Z7027 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z989,Z4704,Z7839,Z989⟩,⟨Z2110,(R Z5198 u86 86),Z2110,Z2110⟩,⟨(R u49 Z2921 49),Z6147,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4014 u72 72) u102 102),(R (R Z7174 u82 82) u88 88),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R Z4805 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2326,(R Z5326 u86 86),Z2326,Z2326⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z6611 u44 44) u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4190 u86 86),(R Z7292 u82 82),(R Z588 u44 44)⟩,⟨(R u94 Z1481 94),(R Z4930 u76 76),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2478 u40 40),Z5465,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3324,Z6775,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z753 79),(R Z4336 u102 102),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u79 Z753 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5063,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2667,(R Z5795 u102 102),Z2667,Z2667⟩,⟨Z3551,Z6897,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z6932 u88 88),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4488,(R (R Z7647 u44 44) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,Z5089,Z1911,Z1911⟩,⟨(R u49 Z2706 49),Z5839,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3814,Z7055,(R (R Z188 u72 72) u76 76)⟩,⟨Z1063,(R (R Z4749 u72 72) u76 76),Z1063,Z1063⟩,⟨Z2154,Z5240,Z2154,Z2154⟩,⟨(R u26 Z2984 26),(R Z6228 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4060 u76 76) u86 86),(R (R Z7203 u82 82) u88 88),(R u1 Z415 1)⟩,⟨Z1362,(R (R Z4859 u72 72) u102 102),Z1362,Z1362⟩,⟨Z2356,(R Z5376 u86 86),Z2356,Z2356⟩,⟨Z3194,(R (R Z6688 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z669,Z4236,(R Z7409 u88 88),Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4956 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z5505,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3434,Z6809,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R Z6956 u88 88),(R u65 Z34 65)⟩,⟨Z952,Z4576,(R (R Z7759 u44 44) u108 108),Z952⟩,⟨Z1944,Z5152,Z1944,Z1944⟩,⟨Z2773,(R (R Z6011 u44 44) u108 108),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R Z7093 u88 88),(R u65 Z232 65)⟩,⟨(R Z1098 u30 30),(R Z4769 u72 72),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2183 u108 108),(R Z5277 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3019 63),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u26 Z471 26),(R Z4114 u76 76),(R Z7230 u82 82),(R u26 Z471 26)⟩,⟨(R Z1390 u95 95),(R Z4881 u72 72),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2377,(R Z5395 u86 86),Z2377,Z2377⟩,⟨(R u94 Z3223 94),(R Z6731 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z710,(R Z4275 u86 86),(R Z7497 u88 88),Z710⟩,⟨(R Z1759 u102 102),(R Z5013 u76 76),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2548 49),(R Z5754 u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,(R (R Z6851 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,Z6999,(R u65 Z68 65)⟩,⟨Z977,Z4644,Z7804,Z977⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5176,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u127 Z2846 127),(R Z6103 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z271,(R Z3982 u72 72),Z7150,Z271⟩,⟨Z1183,(R (R (R Z4790 u72 72) u86 86) u102 102),Z1183,Z1183⟩,⟨(R Z2240 u108 108),Z5309,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3082,(R (R Z6551 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z519 15),Z4158,(R Z7268 u82 82),(R u15 Z519 15)⟩,⟨Z1429,(R Z4911 u76 76),Z1429,Z1429⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5433,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6752 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4297 u86 86),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u15 Z735 15)⟩,⟨Z1808,(R Z5037 u76 76),Z1808,Z1808⟩,⟨(R u113 Z2621 113),Z5774,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3525,Z6882,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z7031,Z141⟩,⟨Z996,Z4716,(R (R Z7847 u44 44) u108 108),Z996⟩,⟨Z2116,(R Z5202 u86 86),Z2116,Z2116⟩,⟨(R u113 Z2946 113),Z6155,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4020 u72 72),(R Z7179 u82 82),(R u79 Z344 79)⟩,⟨Z1287,(R Z4812 u72 72),Z1287,Z1287⟩,⟨Z2330,(R Z5344 u86 86),Z2330,Z2330⟩,⟨(R u63 Z3125 63),Z6623,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z618,Z4202,(R (R (R Z7315 u44 44) u88 88) u108 108),Z618⟩,⟨(R Z1499 u95 95),(R Z4935 u76 76),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2509 49),Z5472,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3351,(R (R Z6788 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z759 15),Z4362,(R Z7563 u88 88),(R u15 Z759 15)⟩,⟨(R u104 Z1851 104),Z5068,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2672 u56 56),(R Z5801 u102 102),(R Z2672 u56 56),(R Z2672 u56 56)⟩,⟨Z3572,(R Z6901 u82 82),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,Z6937,(R u65 Z21 65)⟩,⟨Z887,Z4500,(R (R Z7678 u44 44) u108 108),Z887⟩,⟨(R Z1920 u102 102),Z5095,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2731 113),Z5848,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3830,Z7074,(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1074 u86 86),(R Z4753 u72 72),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2160 u44 44),(R Z5249 u102 102),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2997,(R (R Z6276 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z437 65),(R Z4070 u76 76),(R (R Z7211 u82 82) u88 88),(R u65 Z437 65)⟩,⟨Z1367,(R Z4864 u72 72),Z1367,Z1367⟩,⟨Z2360,(R Z5381 u86 86),Z2360,Z2360⟩,⟨(R Z3201 u30 30),(R Z6714 u82 82),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z693,Z4250,(R (R Z7429 u44 44) u108 108),Z693⟩,⟨Z1712,(R Z4962 u76 76),Z1712,Z1712⟩,⟨(R u113 Z2536 113),Z5616,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3445,Z6816,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3683,Z6962,(R u1 Z38 1)⟩,⟨Z964,(R Z4590 u102 102),Z7763,Z964⟩,⟨(R Z1950 u40 40),(R Z5157 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2777 u56 56),Z6025,(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3880,(R (R Z7102 u44 44) u108 108),(R u65 Z239 65)⟩,⟨Z1150,(R (R Z4775 u72 72) u102 102),Z1150,Z1150⟩,⟨Z2187,(R Z5281 u102 102),Z2187,Z2187⟩,⟨(R u63 Z3037 63),Z6428,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u26 Z476 26),Z4124,(R Z7237 u82 82),(R u26 Z476 26)⟩,⟨(R u26 Z1396 26),(R Z4887 u72 72),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2384,(R Z5401 u86 86),Z2384,Z2384⟩,⟨(R u63 Z3234 63),Z6735,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z714 94),(R (R Z4279 u86 86) u102 102),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u94 Z714 94)⟩,⟨(R Z1763 u102 102),(R Z5020 u76 76),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2568 113),(R Z5759 u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3495,Z6861,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,Z7006,(R u1 Z91 1)⟩,⟨Z981,Z4660,(R (R Z7810 u44 44) u108 108),Z981⟩,⟨Z2083,Z5183,Z2083,Z2083⟩,⟨(R u127 Z2852 127),(R Z6115 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R (R Z3987 u72 72) u86 86),(R (R Z7163 u44 44) u108 108),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z1204 u32 32) u56 56),(R (R Z4794 u72 72) u86 86),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2303,(R Z5317 u86 86),Z2303,Z2303⟩,⟨(R Z3096 u44 44),Z6563,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4170,(R (R (R Z7283 u44 44) u82 82) u108 108),(R u79 Z555 79)⟩,⟨(R Z1468 u30 30),(R Z4920 u76 76),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5441,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R Z6760 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4306 u86 86),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u79 Z742 79)⟩,⟨Z1814,(R Z5047 u76 76),Z1814,Z1814⟩,⟨(R u113 Z2632 113),Z5784,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3538,(R Z6887 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z150,Z3763,(R Z7037 u82 82),Z150⟩,⟨Z1016,(R (R Z4733 u72 72) u76 76),Z1016,Z1016⟩,⟨Z2131,(R Z5207 u86 86),Z2131,Z2131⟩,⟨(R u113 Z2955 113),(R Z6176 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z359,(R Z4032 u72 72),(R Z7185 u82 82),Z359⟩,⟨(R u26 Z1296 26),(R Z4831 u72 72),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2343,(R Z5348 u86 86),Z2343,Z2343⟩,⟨(R u63 Z3140 63),Z6659,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4213,(R (R Z7338 u44 44) u108 108),(R u15 Z622 15)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R (R Z4940 u76 76) u86 86),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2515 49),(R Z5479 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,(R Z6794 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z765 15),Z4430,(R (R Z7573 u44 44) u108 108),(R u15 Z765 15)⟩,⟨(R u104 Z1863 104),(R Z5073 u86 86),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2680 120),(R Z5807 u102 102),(R u120 Z2680 120),(R u120 Z2680 120)⟩,⟨Z3579,(R Z6905 u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,Z6944,(R u65 Z25 65)⟩,⟨Z926,(R Z4554 u102 102),(R (R Z7736 u44 44) u108 108),Z926⟩,⟨Z1930,(R Z5118 u102 102),Z1930,Z1930⟩,⟨(R u113 Z2739 113),Z5864,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3859,Z7081,(R u1 Z201 1)⟩,⟨Z1080,(R Z4760 u72 72),Z1080,Z1080⟩,⟨Z2169,(R Z5268 u102 102),Z2169,Z2169⟩,⟨Z3008,(R (R Z6332 u44 44) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4086 u76 76) u102 102),(R Z7215 u82 82),(R u65 Z447 65)⟩,⟨Z1375,(R (R Z4869 u72 72) u102 102),Z1375,Z1375⟩,⟨Z2364,(R (R Z5385 u86 86) u102 102),Z2364,Z2364⟩,⟨Z3209,Z6721,Z3209,Z3209⟩⟩,⟨⟨(R Z697 u30 30),(R Z4255 u86 86),Z7452,(R Z697 u30 30)⟩,⟨Z1734,(R (R Z4982 u76 76) u102 102),Z1734,Z1734⟩,⟨(R u113 Z2540 113),(R Z5624 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3455,Z6828,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,Z6969,(R u1 Z42 1)⟩,⟨Z969,(R Z4606 u102 102),Z7768,Z969⟩,⟨(R Z2002 u40 40),(R Z5161 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u120 Z2790 120),(R Z6036 u82 82),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z261,Z3886,(R (R Z7132 u44 44) u108 108),Z261⟩,⟨Z1167,(R Z4779 u72 72),Z1167,Z1167⟩,⟨(R Z2214 u44 44),Z5291,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3051 127),Z6455,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4128 u86 86),(R Z7254 u82 82),(R (R Z506 u76 76) u90 90)⟩,⟨Z1403,(R Z4896 u72 72),Z1403,Z1403⟩,⟨Z2393,(R Z5407 u86 86),Z2393,Z2393⟩,⟨(R u63 Z3238 63),(R (R Z6743 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z719,(R Z4285 u86 86),(R Z7511 u88 88),Z719⟩,⟨Z1783,(R (R Z5024 u76 76) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2573 113),Z5763,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3505,(R (R Z6874 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,Z7014,(R u65 Z116 65)⟩,⟨Z985,Z4680,Z7817,Z985⟩,⟨Z2105,Z5192,Z2105,Z2105⟩,⟨(R u120 (R u104 Z2897 104) 120),Z6123,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4002 u72 72),Z7169,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u26 Z1236 26),(R Z4800 u72 72),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2317,(R Z5321 u86 86),Z2317,Z2317⟩,⟨Z3106,(R (R Z6583 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨Z576,Z4184,(R Z7288 u82 82),Z576⟩,⟨Z1473,(R Z4925 u76 76),Z1473,Z1473⟩,⟨Z2454,Z5447,Z2454,Z2454⟩,⟨Z3318,(R Z6765 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),(R Z4312 u86 86),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u79 Z747 79)⟩,⟨Z1821,(R Z5056 u76 76),Z1821,Z1821⟩,⟨(R u113 Z2636 113),(R Z5790 u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3545,Z6892,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z159,Z3773,(R Z7043 u82 82),Z159⟩,⟨(R Z1020 u82 82),(R (R Z4738 u72 72) u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2136,Z5214,Z2136,Z2136⟩,⟨Z2965,(R Z6196 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R Z375 u40 40),(R Z4044 u72 72),(R Z7190 u82 82),(R Z375 u40 40)⟩,⟨(R u26 Z1303 26),(R Z4839 u72 72),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2348,(R (R Z5354 u86 86) u102 102),Z2348,Z2348⟩,⟨(R u127 Z3154 127),Z6672,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4217 u102 102),Z7358,(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z4945 u76 76) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),Z5488,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R Z6800 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4456,(R (R Z7600 u44 44) u108 108),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1874,(R (R Z5079 u86 86) u102 102),Z1874,Z1874⟩,⟨(R u120 Z2686 120),(R Z5813 u102 102),(R u120 Z2686 120),(R u120 Z2686 120)⟩,⟨Z3594,(R (R (R Z6912 u44 44) u82 82) u108 108),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,Z6919,(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4478 u102 102),Z7629,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1894,(R Z5084 u86 86),Z1894,Z1894⟩,⟨Z2693,Z5827,Z2693,Z2693⟩⟩,⟨⟨Z165,Z3800,(R Z7050 u82 82),Z165⟩,⟨Z1038,(R (R Z4744 u72 72) u76 76),Z1038,Z1038⟩,⟨Z2145,Z5221,Z2145,Z2145⟩,⟨(R u26 Z2980 26),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z406,(R (R Z4057 u76 76) u86 86),(R Z7200 u82 82),Z406⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z4845 u72 72),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2353,(R (R Z5373 u86 86) u102 102),Z2353,Z2353⟩,⟨(R u127 Z3166 127),(R (R Z6683 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4224,(R Z7402 u88 88),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4951 u76 76) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),Z5499,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R Z6805 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3670,(R Z6951 u88 88),(R u65 Z30 65)⟩,⟨Z949,Z4570,Z7746,Z949⟩,⟨Z1941,Z5149,Z1941,Z1941⟩,⟨Z2753,Z5999,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z225 65),Z3868,(R (R (R Z7090 u44 44) u88 88) u108 108),(R u65 Z225 65)⟩,⟨Z1089,(R Z4766 u72 72),Z1089,Z1089⟩,⟨Z2180,Z5273,Z2180,Z2180⟩,⟨(R Z3016 u90 90),(R Z6372 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z459,(R Z4104 u76 76),(R Z7224 u82 82),Z459⟩,⟨Z1387,(R (R Z4875 u72 72) u102 102),Z1387,Z1387⟩,⟨Z2369,(R Z5391 u86 86),Z2369,Z2369⟩,⟨Z3220,Z6728,Z3220,Z3220⟩⟩,⟨⟨(R u94 Z707 94),(R Z4268 u86 86),(R Z7489 u88 88),(R u94 Z707 94)⟩,⟨Z1753,(R Z4995 u76 76),Z1753,Z1753⟩,⟨(R u49 Z2545 49),(R Z5675 u102 102),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3463,Z6845,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R (R Z6996 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z974,Z4628,(R (R Z7789 u44 44) u108 108),Z974⟩,⟨(R u104 Z2010 104),Z5171,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R (R Z6083 u44 44) u108 108),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨Z267,(R (R Z3976 u72 72) u76 76),Z7144,Z267⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z4786 u72 72) u86 86),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2236 u108 108),Z5303,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),Z6539,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4150,(R Z7263 u82 82),(R (R Z511 u76 76) u90 90)⟩,⟨Z1414,(R Z4904 u76 76),Z1414,Z1414⟩,⟨(R Z2399 u102 102),(R Z5414 u86 86),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3253 127),(R Z6749 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4292 u86 86),(R Z7528 u88 88),(R u15 Z731 15)⟩,⟨Z1791,(R Z5034 u76 76),Z1791,Z1791⟩,⟨(R u49 Z2598 49),Z5770,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,Z6879,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,(R (R Z7028 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z990,Z4706,(R (R Z7843 u44 44) u108 108),Z990⟩,⟨Z2112,(R (R Z5199 u86 86) u102 102),Z2112,Z2112⟩,⟨(R u49 Z2932 49),Z6148,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4015 u72 72) u102 102),(R Z7175 u82 82),(R u79 Z340 79)⟩,⟨(R Z1283 u90 90),(R Z4806 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2327,(R Z5340 u86 86),Z2327,Z2327⟩,⟨(R (R Z3122 u108 108) u128 128),(R (R Z6612 u44 44) u108 108),(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4191 u86 86),(R Z7308 u88 88),(R Z589 u44 44)⟩,⟨(R u94 Z1482 94),(R Z4931 u76 76),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5466,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3325,Z6776,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z755 79),Z4346,(R (R (R Z7560 u44 44) u88 88) u108 108),(R u79 Z755 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5064 u102 102),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2668 u56 56),(R Z5797 u102 102),(R Z2668 u56 56),(R Z2668 u56 56)⟩,⟨Z3563,Z6898,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z6933,(R u1 Z18 1)⟩,⟨(R u26 Z875 26),Z4490,(R (R Z7655 u44 44) u108 108),(R u26 Z875 26)⟩,⟨Z1912,Z5092,Z1912,Z1912⟩,⟨(R u49 Z2707 49),Z5843,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3816,Z7067,(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1070 u86 86),(R (R Z4750 u72 72) u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2155,Z5241,Z2155,Z2155⟩,⟨Z2986,(R Z6232 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z424 1),(R Z4061 u76 76),(R (R Z7205 u82 82) u88 88),(R u1 Z424 1)⟩,⟨Z1363,(R Z4860 u72 72),Z1363,Z1363⟩,⟨Z2357,(R Z5377 u86 86),Z2357,Z2357⟩,⟨Z3198,Z6695,Z3198,Z3198⟩⟩,⟨⟨Z671,Z4238,(R Z7410 u88 88),Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4957 u76 76) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),Z5508,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3436,(R (R Z6813 u44 44) u108 108),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z35,Z3679,(R Z6957 u88 88),Z35⟩,⟨Z960,Z4582,(R (R Z7760 u44 44) u108 108),Z960⟩,⟨(R Z1945 u40 40),Z5153,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2774 u56 56),(R (R Z6012 u44 44) u108 108),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨(R u65 Z233 65),Z3876,(R Z7094 u88 88),(R u65 Z233 65)⟩,⟨(R Z1101 u30 30),(R Z4771 u72 72),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2184 u108 108),(R Z5278 u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3023 63),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z472,(R Z4116 u76 76),(R (R (R Z7233 u44 44) u82 82) u108 108),Z472⟩,⟨(R Z1392 u95 95),(R Z4882 u72 72),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2378,(R Z5396 u86 86),Z2378,Z2378⟩,⟨(R Z3224 u128 128),Z6732,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4276 u86 86),(R Z7499 u88 88),(R u94 Z711 94)⟩,⟨(R Z1760 u102 102),(R Z5014 u76 76),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2549 49),(R Z5755 u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,Z6855,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,Z7000,(R u65 Z70 65)⟩,⟨Z978,Z4646,Z7806,Z978⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5177,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u127 Z2847 127),(R Z6104 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z272,(R Z3984 u72 72),Z7151,Z272⟩,⟨Z1185,(R (R Z4791 u72 72) u86 86),Z1185,Z1185⟩,⟨Z2241,Z5312,Z2241,Z2241⟩,⟨Z3086,(R (R Z6552 u44 44) u108 108),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),Z4160,(R Z7270 u82 82),(R u15 Z531 15)⟩,⟨(R u96 Z1438 96),(R (R Z4912 u76 76) u102 102),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5434 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),(R Z6754 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4298 u86 86),(R Z7535 u88 88),(R u15 Z737 15)⟩,⟨Z1809,(R Z5038 u76 76),Z1809,Z1809⟩,⟨(R u113 Z2622 113),Z5775,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3528,Z6883,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z146,Z3760,Z7032,Z146⟩,⟨Z1004,Z4718,(R (R Z7848 u44 44) u108 108),Z1004⟩,⟨Z2121,(R Z5203 u86 86),Z2121,Z2121⟩,⟨(R u113 Z2947 113),Z6164,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4024 u72 72),(R Z7180 u82 82),(R u79 Z346 79)⟩,⟨(R u26 Z1290 26),(R Z4826 u72 72),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2338,(R Z5345 u86 86),Z2338,Z2338⟩,⟨(R u63 Z3126 63),Z6624,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4204,(R Z7316 u88 88),(R u15 Z619 15)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z4936 u76 76),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2510 49),(R Z5473 u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3352,Z6789,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z760 15),Z4364,(R Z7564 u88 88),(R u15 Z760 15)⟩,⟨(R u104 Z1856 104),Z5069,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2673 u56 56),(R Z5802 u102 102),(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3574,(R Z6902 u82 82),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R (R Z6941 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z917,Z4506,(R (R Z7679 u44 44) u108 108),Z917⟩,⟨(R Z1922 u102 102),Z5098,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2732 113),Z5849,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3847,(R (R Z7077 u44 44) u108 108),(R (R Z193 u72 72) u76 76)⟩,⟨Z1075,(R Z4755 u72 72),Z1075,Z1075⟩,⟨(R Z2162 u44 44),Z5253,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3002,Z6311,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z440 65),(R Z4074 u76 76),(R (R Z7212 u82 82) u88 88),(R u65 Z440 65)⟩,⟨Z1369,(R Z4866 u72 72),Z1369,Z1369⟩,⟨Z2361,(R (R Z5382 u86 86) u102 102),Z2361,Z2361⟩,⟨(R Z3202 u30 30),Z6716,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R Z694 u30 30),Z4252,Z7445,(R Z694 u30 30)⟩,⟨Z1723,(R Z4964 u76 76),Z1723,Z1723⟩,⟨(R u113 Z2537 113),(R Z5618 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,Z6817,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R (R Z6966 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z965,(R Z4593 u102 102),Z7764,Z965⟩,⟨Z1977,(R Z5158 u102 102),Z1977,Z1977⟩,⟨Z2778,Z6028,Z2778,Z2778⟩⟩,⟨⟨Z244,Z3881,Z7104,Z244⟩,⟨Z1151,(R Z4776 u72 72),Z1151,Z1151⟩,⟨(R Z2188 u108 108),(R Z5283 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3045 127),(R (R Z6431 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4125 u86 86),(R Z7249 u82 82),(R u26 Z478 26)⟩,⟨(R u26 Z1397 26),(R Z4888 u72 72),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2386,(R Z5402 u86 86),Z2386,Z2386⟩,⟨(R u63 Z3235 63),Z6736,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z715,(R (R Z4280 u86 86) u102 102),(R Z7508 u88 88),Z715⟩,⟨Z1765,(R (R Z5021 u76 76) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2569 113),(R Z5760 u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3496,Z6862,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,Z7010,(R u1 Z92 1)⟩,⟨Z982,Z4668,(R (R Z7811 u44 44) u108 108),Z982⟩,⟨Z2084,Z5185,Z2084,Z2084⟩,⟨(R u120 Z2886 120),(R Z6116 u88 88),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R Z3988 u72 72) u86 86),(R (R Z7164 u44 44) u108 108),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z4795 u72 72) u86 86),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2304,(R (R Z5318 u86 86) u102 102),Z2304,Z2304⟩,⟨(R Z3097 u44 44),Z6564,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4172,(R (R (R Z7284 u44 44) u82 82) u108 108),(R u79 Z556 79)⟩,⟨(R Z1469 u30 30),(R (R Z4921 u76 76) u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5442,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),(R Z6761 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4308 u86 86),(R Z7542 u88 88),(R u79 Z743 79)⟩,⟨Z1815,(R Z5049 u76 76),Z1815,Z1815⟩,⟨(R u113 Z2633 113),Z5785,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3539,Z6888,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z152,Z3764,(R Z7038 u82 82),Z152⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4734 u72 72) u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2133,Z5210,Z2133,Z2133⟩,⟨(R u113 Z2956 113),(R (R Z6179 u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z365,(R Z4034 u72 72),(R Z7186 u82 82),Z365⟩,⟨(R u26 Z1297 26),(R Z4834 u72 72),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2344,(R Z5350 u86 86),Z2344,Z2344⟩,⟨(R u127 Z3151 127),Z6660,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4214,Z7340,(R u15 Z630 15)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z4942 u76 76) u86 86),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u49 Z2518 49),Z5481,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R Z6796 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z767 15),Z4432,(R (R Z7592 u44 44) u108 108),(R u15 Z767 15)⟩,⟨(R Z1868 u108 108),(R Z5075 u86 86),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2681,(R Z5809 u102 102),Z2681,Z2681⟩,⟨Z3589,(R Z6907 u82 82),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,Z6945,(R u65 Z26 65)⟩,⟨Z935,(R Z4556 u102 102),Z7737,Z935⟩,⟨Z1931,Z5120,Z1931,Z1931⟩,⟨(R u113 Z2743 113),Z5865,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3860,(R Z7082 u88 88),(R u1 Z211 1)⟩,⟨Z1082,(R Z4761 u72 72),Z1082,Z1082⟩,⟨Z2170,Z5269,Z2170,Z2170⟩,⟨Z3012,Z6344,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4088 u76 76) u102 102),(R Z7217 u82 82),(R u65 Z449 65)⟩,⟨Z1376,(R (R Z4870 u72 72) u102 102),Z1376,Z1376⟩,⟨Z2365,(R (R Z5386 u86 86) u102 102),Z2365,Z2365⟩,⟨(R u94 Z3210 94),Z6722,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z702,(R Z4256 u86 86),(R (R Z7456 u44 44) u108 108),Z702⟩,⟨Z1735,(R Z4984 u76 76),Z1735,Z1735⟩,⟨Z2541,Z5643,Z2541,Z2541⟩,⟨Z3456,Z6840,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R (R Z6977 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z970,(R Z4608 u102 102),(R (R Z7771 u44 44) u108 108),Z970⟩,⟨(R u104 Z2004 104),(R Z5163 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6044,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z262,(R Z3895 u72 72),Z7136,Z262⟩,⟨Z1168,(R Z4780 u72 72),Z1168,Z1168⟩,⟨Z2229,Z5294,Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R (R Z6475 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4130,(R Z7255 u82 82),(R Z507 u76 76)⟩,⟨Z1404,(R Z4897 u72 72),Z1404,Z1404⟩,⟨(R Z2395 u102 102),(R Z5408 u86 86),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3239 63),Z6744,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4286 u86 86),(R Z7523 u88 88),(R u15 Z726 15)⟩,⟨Z1786,(R (R Z5025 u76 76) u102 102),Z1786,Z1786⟩,⟨(R u113 Z2575 113),Z5764,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3506,(R (R Z6875 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3738,Z7015,(R u65 Z117 65)⟩,⟨Z986,Z4692,(R (R Z7833 u44 44) u108 108),Z986⟩,⟨Z2107,(R Z5193 u86 86),Z2107,Z2107⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z6135,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨Z300,(R Z4004 u72 72),Z7171,Z300⟩,⟨(R u26 Z1239 26),(R Z4801 u72 72),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2318,(R Z5322 u86 86),Z2318,Z2318⟩,⟨Z3112,(R (R Z6584 u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨Z579,Z4186,(R Z7289 u82 82),Z579⟩,⟨(R u94 Z1478 94),(R Z4927 u76 76),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2475 u40 40) u44 44),Z5450,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3320,Z6766,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z748 79),Z4318,(R Z7553 u88 88),(R u79 Z748 79)⟩,⟨Z1822,(R Z5057 u86 86),Z1822,Z1822⟩,⟨Z2645,(R Z5791 u102 102),Z2645,Z2645⟩,⟨Z3546,Z6893,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z160,Z3774,(R Z7044 u82 82),Z160⟩,⟨(R Z1021 u88 88),(R (R Z4739 u72 72) u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2141,Z5215,Z2141,Z2141⟩,⟨Z2966,(R Z6203 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R Z376 u40 40),(R Z4046 u72 72),(R Z7192 u82 82),(R Z376 u40 40)⟩,⟨(R u26 Z1304 26),(R (R Z4840 u72 72) u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2349,(R Z5356 u86 86),Z2349,Z2349⟩,⟨(R u127 Z3162 127),(R (R Z6675 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4218 u102 102),(R (R Z7365 u44 44) u108 108),(R u79 Z646 79)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z4946 u76 76) u86 86),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u113 Z2525 113),Z5489,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,(R (R (R Z6801 u44 44) u88 88) u108 108),Z3393,Z3393⟩⟩,⟨⟨Z811,Z4464,Z7601,Z811⟩,⟨Z1875,(R Z5080 u86 86),Z1875,Z1875⟩,⟨Z2687,(R Z5816 u102 102),Z2687,Z2687⟩,⟨Z3595,(R Z6913 u82 82),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,Z6922,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4482,Z7631,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1896,(R Z5086 u86 86),Z1896,Z1896⟩,⟨Z2697,Z5828,Z2697,Z2697⟩⟩,⟨⟨Z177,Z3810,(R Z7051 u82 82),Z177⟩,⟨Z1046,(R (R Z4746 u72 72) u76 76),Z1046,Z1046⟩,⟨Z2146,Z5237,Z2146,Z2146⟩,⟨(R u26 Z2981 26),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4058 u76 76) u86 86),(R Z7201 u82 82),(R u1 Z411 1)⟩,⟨Z1341,(R Z4847 u72 72),Z1341,Z1341⟩,⟨Z2354,(R Z5374 u86 86),Z2354,Z2354⟩,⟨Z3175,(R (R Z6684 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z659 79),Z4228,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4953 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),Z5502,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3432,Z6806,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3671,(R (R (R Z6954 u44 44) u88 88) u108 108),(R u65 Z31 65)⟩,⟨Z950,Z4572,Z7747,Z950⟩,⟨Z1942,Z5150,Z1942,Z1942⟩,⟨Z2762,Z6007,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z226 65),Z3873,(R Z7091 u88 88),(R u65 Z226 65)⟩,⟨Z1092,(R Z4767 u72 72),Z1092,Z1092⟩,⟨Z2181,Z5275,Z2181,Z2181⟩,⟨(R Z3017 u90 90),(R Z6379 u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u26 Z462 26),(R Z4106 u76 76),(R Z7225 u82 82),(R u26 Z462 26)⟩,⟨(R Z1388 u95 95),(R Z4877 u72 72),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2370,(R Z5392 u86 86),Z2370,Z2370⟩,⟨(R u94 Z3221 94),Z6729,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z708,(R Z4273 u86 86),(R Z7491 u88 88),Z708⟩,⟨Z1754,(R Z5000 u76 76),Z1754,Z1754⟩,⟨(R u49 Z2546 49),(R Z5676 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3464,Z6846,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,Z6997,(R u65 Z65 65)⟩,⟨Z975,Z4634,(R (R Z7790 u44 44) u108 108),Z975⟩,⟨Z2029,Z5173,Z2029,Z2029⟩,⟨(R u127 (R u120 Z2840 120) 127),(R (R Z6084 u44 44) u108 108),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨Z268,(R Z3978 u72 72),Z7146,Z268⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z4787 u72 72) u86 86),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R Z2237 u108 108),Z5306,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3068,Z6540,Z3068,Z3068⟩⟩,⟨⟨Z512,(R Z4154 u102 102),(R Z7264 u82 82),Z512⟩,⟨(R u96 Z1425 96),(R (R Z4905 u76 76) u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2400 u102 102),(R Z5417 u86 86),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3254 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4294 u86 86),(R Z7529 u88 88),(R u15 Z732 15)⟩,⟨Z1796,(R Z5035 u76 76),Z1796,Z1796⟩,⟨(R u49 Z2608 49),Z5772,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3519,Z6880,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R (R Z7029 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z991,Z4708,(R (R Z7844 u44 44) u108 108),Z991⟩,⟨Z2113,(R Z5200 u86 86),Z2113,Z2113⟩,⟨(R u113 Z2940 113),(R (R Z6151 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4016 u72 72) u102 102),(R Z7176 u82 82),(R u79 Z341 79)⟩,⟨(R Z1285 u90 90),(R Z4809 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2328,(R Z5342 u86 86),Z2328,Z2328⟩,⟨(R (R Z3123 u108 108) u128 128),Z6615,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4192 u86 86),(R Z7310 u88 88),(R Z590 u44 44)⟩,⟨(R u94 Z1483 94),(R Z4932 u76 76),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u104 Z2495 104),Z5467,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3326,Z6778,Z3326,Z3326⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4352,(R Z7561 u88 88),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 Z1845 104),Z5066,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2670 u56 56),(R Z5798 u102 102),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3564,Z6899,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,Z6934,(R u65 Z19 65)⟩,⟨(R u26 Z881 26),Z4494,(R (R Z7662 u44 44) u108 108),(R u26 Z881 26)⟩,⟨(R Z1918 u102 102),(R Z5093 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),Z5845,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3817,Z7069,(R Z190 u72 72)⟩,⟨(R Z1071 u86 86),(R Z4751 u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2156,Z5243,Z2156,Z2156⟩,⟨Z2992,Z6255,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z426 1),(R Z4062 u76 76),(R (R Z7206 u82 82) u88 88),(R u1 Z426 1)⟩,⟨Z1364,(R Z4861 u72 72),Z1364,Z1364⟩,⟨Z2358,(R Z5378 u86 86),Z2358,Z2358⟩,⟨(R Z3199 u30 30),Z6700,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z689,Z4240,(R (R Z7418 u44 44) u108 108),Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4958 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),(R Z5608 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3437,Z6814,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R Z6958 u88 88),(R u1 Z36 1)⟩,⟨Z961,Z4584,(R (R Z7761 u44 44) u108 108),Z961⟩,⟨(R Z1946 u40 40),Z5155,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2775 u56 56),Z6015,(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨(R u65 Z237 65),Z3878,Z7097,(R u65 Z237 65)⟩,⟨Z1129,(R Z4772 u72 72),Z1129,Z1129⟩,⟨(R Z2185 u108 108),(R Z5279 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u63 Z3024 63),Z6412,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u26 Z473 26),(R Z4120 u76 76),(R Z7235 u82 82),(R u26 Z473 26)⟩,⟨(R Z1393 u95 95),(R Z4884 u72 72),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2380,(R Z5397 u86 86),Z2380,Z2380⟩,⟨(R u63 Z3232 63),Z6733,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z712,(R (R Z4277 u86 86) u102 102),(R Z7500 u88 88),Z712⟩,⟨(R Z1761 u102 102),(R Z5017 u76 76),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2550 49),(R Z5756 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,(R (R Z6858 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3718,(R (R Z7004 u44 44) u108 108),(R Z87 u82 82)⟩,⟨Z979,Z4648,Z7807,Z979⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5178,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u127 Z2849 127),Z6107,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z273,(R (R Z3985 u72 72) u86 86),(R (R Z7158 u44 44) u108 108),Z273⟩,⟨Z1188,(R (R Z4792 u72 72) u86 86),Z1188,Z1188⟩,⟨Z2295,(R Z5314 u86 86),Z2295,Z2295⟩,⟨(R Z3094 u44 44),Z6555,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4164,(R Z7271 u82 82),(R u79 Z550 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z4914 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5436,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),(R Z6755 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4299 u86 86),(R Z7537 u88 88),(R u15 Z739 15)⟩,⟨Z1812,(R Z5040 u76 76),Z1812,Z1812⟩,⟨(R u113 Z2623 113),Z5779,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3531,(R Z6884 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z147,Z3761,Z7033,Z147⟩,⟨Z1005,Z4720,Z7851,Z1005⟩,⟨Z2128,(R Z5204 u86 86),Z2128,Z2128⟩,⟨(R u113 Z2952 113),Z6168,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4028 u72 72),(R (R (R Z7183 u44 44) u82 82) u108 108),(R Z349 u72 72)⟩,⟨(R u26 Z1291 26),(R Z4828 u72 72),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2341,(R Z5346 u86 86),Z2341,Z2341⟩,⟨(R u63 Z3127 63),(R (R Z6655 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4206,(R Z7317 u88 88),(R u15 Z620 15)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R (R Z4937 u76 76) u86 86),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2511 49),(R Z5474 u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,Z6792,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z762 15),Z4366,(R Z7565 u88 88),(R u15 Z762 15)⟩,⟨(R u104 Z1857 104),Z5071,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 Z2678 120),(R Z5803 u102 102),(R u120 Z2678 120),(R u120 Z2678 120)⟩,⟨Z3575,(R (R Z6903 u82 82) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,Z6942,(R u65 Z23 65)⟩,⟨Z922,Z4510,(R (R Z7680 u44 44) u108 108),Z922⟩,⟨Z1923,Z5100,Z1923,Z1923⟩,⟨(R u113 Z2733 113),Z5852,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z194,Z3854,Z7078,Z194⟩,⟨Z1077,(R Z4758 u72 72),Z1077,Z1077⟩,⟨Z2167,Z5254,Z2167,Z2167⟩,⟨Z3003,Z6312,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z441 65),(R Z4076 u76 76),(R (R Z7213 u82 82) u88 88),(R u65 Z441 65)⟩,⟨Z1370,(R Z4867 u72 72),Z1370,Z1370⟩,⟨Z2362,(R (R Z5383 u86 86) u102 102),Z2362,Z2362⟩,⟨(R Z3203 u30 30),(R Z6717 u88 88),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4253 u86 86),(R (R Z7448 u44 44) u108 108),(R Z695 u30 30)⟩,⟨Z1725,(R Z4965 u76 76),Z1725,Z1725⟩,⟨(R u113 Z2538 113),(R Z5621 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R (R Z6824 u44 44) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,Z6967,(R u1 Z40 1)⟩,⟨Z966,(R Z4596 u102 102),Z7765,Z966⟩,⟨Z1989,(R Z5159 u102 102),Z1989,Z1989⟩,⟨(R Z2779 u56 56),Z6032,(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨Z255,Z3882,Z7105,Z255⟩,⟨Z1153,(R Z4777 u72 72),Z1153,Z1153⟩,⟨Z2189,(R Z5284 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R (R Z6432 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z492,(R Z4126 u86 86),(R (R (R Z7252 u44 44) u82 82) u108 108),Z492⟩,⟨(R u26 Z1398 26),(R Z4890 u72 72),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2387,(R Z5404 u86 86),Z2387,Z2387⟩,⟨(R u63 Z3236 63),Z6738,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4282 u86 86),(R Z7509 u88 88),(R u94 Z716 94)⟩,⟨Z1770,(R (R Z5022 u76 76) u102 102),Z1770,Z1770⟩,⟨(R u113 Z2570 113),Z5761,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3498,(R (R Z6869 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3724,(R (R Z7011 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z983,Z4672,Z7813,Z983⟩,⟨Z2096,Z5186,Z2096,Z2096⟩,⟨(R u120 (R u104 Z2888 104) 120),Z6119,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z3998 u72 72),(R (R Z7165 u44 44) u108 108),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z4797 u72 72) u86 86),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2315,(R Z5319 u86 86),Z2315,Z2315⟩,⟨Z3099,Z6568,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z557 79),Z4174,(R (R (R Z7285 u44 44) u82 82) u108 108),(R u79 Z557 79)⟩,⟨(R Z1470 u30 30),(R Z4922 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5444,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3270 63),(R Z6762 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4309 u86 86),(R Z7544 u88 88),(R u79 Z744 79)⟩,⟨Z1817,(R Z5050 u76 76),Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z5788,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3540,Z6889,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z156,Z3765,(R (R Z7039 u82 82) u88 88),Z156⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z4735 u72 72) u76 76) u86 86),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2134,Z5212,Z2134,Z2134⟩,⟨(R u113 Z2958 113),(R Z6184 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z367,(R Z4036 u72 72),(R (R Z7188 u82 82) u88 88),Z367⟩,⟨(R u26 Z1298 26),(R Z4836 u72 72),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2345,(R Z5351 u86 86),Z2345,Z2345⟩,⟨(R u127 Z3152 127),Z6663,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4215,Z7354,(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z4943 u76 76) u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2521 49),Z5486,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3378,(R Z6797 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),Z4440,Z7593,(R u96 (R u79 Z787 79) 96)⟩,⟨Z1871,(R Z5076 u86 86),Z1871,Z1871⟩,⟨(R u120 Z2684 120),(R Z5810 u102 102),(R u120 Z2684 120),(R u120 Z2684 120)⟩,⟨Z3591,(R Z6908 u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3661,(R Z6946 u88 88),(R u65 Z27 65)⟩,⟨Z940,Z4560,(R (R Z7743 u44 44) u108 108),Z940⟩,⟨Z1932,Z5128,Z1932,Z1932⟩,⟨(R u113 Z2744 113),Z5959,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3861,(R Z7085 u88 88),(R u1 Z212 1)⟩,⟨Z1083,(R Z4762 u72 72),Z1083,Z1083⟩,⟨Z2171,Z5270,Z2171,Z2171⟩,⟨(R Z3013 u90 90),(R Z6363 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4092 u76 76),(R Z7218 u82 82),(R u65 Z450 65)⟩,⟨Z1377,(R (R Z4871 u72 72) u102 102),Z1377,Z1377⟩,⟨Z2366,(R (R Z5388 u86 86) u102 102),Z2366,Z2366⟩,⟨Z3211,Z6723,Z3211,Z3211⟩⟩,⟨⟨(R u94 Z703 94),(R Z4262 u86 86),(R (R Z7481 u44 44) u108 108),(R u94 Z703 94)⟩,⟨Z1736,(R Z4989 u76 76),Z1736,Z1736⟩,⟨(R u49 Z2542 49),(R Z5663 u102 102),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3458,Z6842,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,Z6981,(R u1 Z44 1)⟩,⟨Z971,(R Z4616 u102 102),(R (R Z7782 u44 44) u108 108),Z971⟩,⟨(R u104 Z2006 104),(R Z5164 u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2806,Z6052,Z2806,Z2806⟩⟩,⟨⟨Z263,(R Z3911 u86 86),Z7137,Z263⟩,⟨Z1171,(R Z4782 u72 72),Z1171,Z1171⟩,⟨Z2230,Z5296,Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R (R Z6476 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4140,(R Z7256 u82 82),(R (R Z508 u76 76) u90 90)⟩,⟨(R u26 Z1408 26),(R Z4899 u72 72),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2396 u102 102),(R Z5410 u86 86),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3241 63),Z6746,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4287 u86 86),(R Z7525 u88 88),(R u15 Z727 15)⟩,⟨Z1787,(R (R Z5027 u76 76) u102 102),Z1787,Z1787⟩,⟨(R Z2593 u82 82),Z5766,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3508,(R (R Z6876 u44 44) u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R (R Z7022 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z987,Z4694,(R (R Z7835 u44 44) u108 108),Z987⟩,⟨Z2108,(R Z5195 u86 86),Z2108,Z2108⟩,⟨Z2912,Z6139,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z308 15),(R Z4010 u72 72),Z7172,(R u15 Z308 15)⟩,⟨(R u26 Z1242 26),(R Z4803 u72 72),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2319,(R Z5323 u86 86),Z2319,Z2319⟩,⟨(R (R Z3118 u108 108) u128 128),Z6607,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z586,Z4188,(R Z7290 u82 82),Z586⟩,⟨(R u94 Z1479 94),(R (R Z4928 u76 76) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R Z2476 u40 40) u44 44),Z5452,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3321,Z6769,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z750 79),Z4322,(R (R (R Z7557 u44 44) u88 88) u108 108),(R u79 Z750 79)⟩,⟨Z1828,Z5058,Z1828,Z1828⟩,⟨Z2647,(R Z5792 u102 102),Z2647,Z2647⟩,⟨Z3547,Z6895,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z161,Z3793,(R Z7045 u82 82),Z161⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4741 u72 72) u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2142,Z5217,Z2142,Z2142⟩,⟨(R u26 Z2972 26),(R Z6204 u82 82),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4048 u72 72),(R Z7193 u82 82),(R Z377 u40 40)⟩,⟨(R u26 Z1308 26),(R Z4841 u72 72),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2350,(R Z5359 u86 86),Z2350,Z2350⟩,⟨(R u127 Z3163 127),(R (R Z6676 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4219 u102 102),(R (R Z7389 u44 44) u108 108),(R u79 Z647 79)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R Z4947 u76 76) u86 86),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2526 113),Z5490,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,(R Z6802 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4468,Z7604,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1886,(R Z5081 u86 86),Z1886,Z1886⟩,⟨(R u120 Z2690 120),Z5817,(R u120 Z2690 120),(R u120 Z2690 120)⟩,⟨Z3613,(R Z6914 u82 82),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37286 ok37286)
