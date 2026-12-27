import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s32404 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 1062958376059502662) (lf 57349)) (node (lf 8191210140627507527822) (lf 1008892084880637976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 131405666967755) (lf 117659958689846) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905372803241) (lf 127555697705055) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 92918464454789) (lf 3293515) (lf 92918464454789) (lf 92918464454789)) (node (lf 128655344124075) (lf 837755296490618908) (lf 128655344124075) (lf 128655344124075)) (node (lf 64327672045637) (lf 9298167932724164952142) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303419347153) (lf 1004423677142073424) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 114908697059465) (lf 3219847) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957927) (lf 1135002771930857516) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 1004384090159480844) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926621122665) (lf 7748515291257270468616) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1261025489527668744) (lf 8043483056850111528976) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 680003) (lf 1135026961187029036) (lf 680003) (lf 680003)) (node (lf 942187) (lf 860290894061338662) (lf 942187) (lf 942187)) (node (lf 9335178535360133824700) (lf 8560172037099036901396) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 873778601320824964) (lf 3211559) (lf 9002893916859104002108) (lf 873778601320824964)) (node (lf 319523) (lf 138546786959384) (lf 319523) (lf 319523)) (node (lf 62128917192783) (lf 16912449608) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943787) (lf 1062952873400983612) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 3490133) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 123155772080156) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832804037) (lf 9298239996915272777818) (lf 14832804037) (lf 14832804037)) (node (lf 16443662547) (lf 1062972122370768988) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 1080971123422527516) (lf 5570453523) (lf 5570453523)) (node (lf 16644513960) (lf 954863182198259756) (lf 16644513960) (lf 16644513960)) (node (lf 53332555767837) (lf 1004417075508805644) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249018041) (lf 6272640659568023879692) (lf 17249018041) (lf 17249018041))) (node (node (lf 15944730714125) (lf 927820693310373904) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 113261375242286) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 105015709876266) (lf 7852630117) (lf 7852630117)) (node (lf 2056415) (lf 7231970444888118886438) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 8117513256112264724548) (lf 13221666949)) (node (lf 100616656707719) (lf 14630469656) (lf 100616656707719) (lf 100616656707719)) (node (lf 123159329751184) (lf 123159127523406) (lf 123159329751184) (lf 123159329751184)) (node (lf 138554573168874) (lf 1044957722250641476) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 86321394720901) (lf 3514795) (lf 86321394720901) (lf 86321394720901)) (node (lf 3020234769) (lf 1008898681950535720) (lf 3020234769) (lf 3020234769)) (node (lf 12618104422856248573974) (lf 1004384089891045384) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 112434676557187077582389332) (lf 7305541231908302716936) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46730922074117) (lf 138551552344108) (lf 46730922074117) (lf 46730922074117)) (node (lf 9224227823600260169882) (lf 119852807815212) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520916) (lf 1004393986301149204) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2072701) (lf 1062950676525318156) (lf 2072701) (lf 2072701))) (node (node (lf 121506572230797) (lf 819734301850910736) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259987013) (lf 954865381221548084) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 1062972119015325738) (lf 7047274567) (lf 7047274567)) (node (lf 8657969249) (lf 1044936280029069354) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208417415) (lf 3547567) (lf 11208417415) (lf 11208417415)) (node (lf 15637749927) (lf 85765396987932) (lf 15637749927) (lf 15637749927)) (node (lf 133605361361107) (lf 131956025983066) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040714415) (lf 1062958370959122502) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 3285391) (lf 13892722831) (lf 13892722831)) (node (lf 133053390700723) (lf 113260972589096) (lf 133053390700723) (lf 133053390700723)) (node (lf 16644751572) (lf 1004413776705437704) (lf 16644751572) (lf 16644751572)) (node (lf 2023543) (lf 8707664918298619166728) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 1080977173353726030) (lf 5838675991) (lf 5838675991)) (node (lf 33538661785629) (lf 1080977167783411756) (lf 33538661785629) (lf 33538661785629)) (node (lf 12986944728738600452128) (lf 990873288258060308) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 114852675792886373586534460) (lf 7748380189865518874644) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 188431) (lf 136349106503696) (lf 188431) (lf 188431)) (node (lf 12175328519691862294538) (lf 16643981364) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528037642341) (lf 1099000916571226162) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 882808893406216252) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 3522841) (lf 1062963873617641552) (lf 548869)) (node (lf 270365) (lf 95660598984728) (lf 270365) (lf 270365)) (node (lf 113813078204559) (lf 8855419040162426601526) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117024664621449384) (lf 134153237889140) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 92368171745412) (lf 3490127) (lf 92368171745412) (lf 92368171745412)) (node (lf 4094009387) (lf 8855256896282189807644) (lf 4094009387) (lf 4094009387)) (node (lf 12544308438262509879364) (lf 8265123246295321624660) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1085498367919587536) (lf 1004423677276291154) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114909770817673) (lf 3359103) (lf 114909770817673) (lf 114909770817673)) (node (lf 100617327796375) (lf 426028) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191345281055680184474) (lf 1004400582834143244) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1693423836756623464) (lf 9002893888271801679880) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 6107127819) (lf 6715371526736136437776) (lf 6107127819) (lf 6107127819)) (node (lf 1728707) (lf 1117024657037197356) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 1004413778718703654) (lf 1925349) (lf 1925349)) (node (lf 1007735) (lf 8117513229723985657876) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 8560199080687033729084) (lf 4630585349)) (node (lf 1376388) (lf 131948911951896) (lf 1376388) (lf 1376388)) (node (lf 53331750363153) (lf 1117009263874179144) (lf 53331750363153) (lf 53331750363153)) (node (lf 9224444023324234301610) (lf 1004411581708681284) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624270987) (lf 3539287) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 8043708243428550230044) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295802005) (lf 105012756471820) (lf 14295802005) (lf 14295802005)) (node (lf 16846315731) (lf 1062977062656868447) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 4832198691) (lf 14161191059) (lf 14161191059)) (node (lf 11585104750433446281242) (lf 1116992771199516716) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 12839366271999406669852) (lf 990868890211549196) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389615675) (lf 828755799320117260) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537050976269) (lf 1080943082922672144) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217821735768226848834) (lf 123156980039726) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443580645) (lf 882810541734133802) (lf 16443580645) (lf 16443580645)) (node (lf 2023615) (lf 8707709970787567370278) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1543577607) (lf 3506487) (lf 9003056050843736145988) (lf 1543577607)) (node (lf 819750800968704134) (lf 16912449560) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1728595) (lf 117661971955796) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 1098986074036666436) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771571798154) (lf 3228003) (lf 85771571798154) (lf 85771571798154)) (node (lf 335889) (lf 783718698971414568) (lf 335889) (lf 335889)) (node (lf 16577650887) (lf 1004396184519131144) (lf 16577650887) (lf 16577650887)) (node (lf 136905641320661) (lf 7231790284410349322248) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 83418980840614172431630340) (lf 589859) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4094124061) (lf 138546787188780) (lf 4094124061) (lf 4094124061)) (node (lf 1135030266232471708) (lf 122607895740436) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727732019293) (lf 8560136003903971360780) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121508719730837) (lf 9150422809263519252496) (lf 121508719730837) (lf 121508719730837)) (node (lf 57729259986953) (lf 116553870278708) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 122607895986226) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 7674692304856976687146) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 12416524425) (lf 10469343260) (lf 12416524425) (lf 12416524425)) (node (lf 8929206034056162730178) (lf 136354475212896) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129722695761) (lf 1004417079669555274) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892968591) (lf 3178869) (lf 13892968591) (lf 13892968591)) (node (lf 33538661834773) (lf 8855446054063609479208) (lf 33538661834773) (lf 33538661834773)) (node (lf 67626206978131) (lf 990896930509520904) (lf 67626206978131) (lf 67626206978131)) (node (lf 16712130803) (lf 936849886690279432) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 702640708586242064) (lf 12282159251) (lf 12282159251)) (node (lf 16912982202) (lf 981901273039798316) (lf 16912982202) (lf 16912982202)) (node (lf 15101305041) (lf 1062954525352886292) (lf 15101305041) (lf 15101305041)) (node (lf 139105067180253) (lf 882806691967041556) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319063) (lf 8855391997673941401616) (lf 1319063) (lf 1319063)) (node (lf 1053962173398212802) (lf 981897974504865844) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66527500509225) (lf 107764488331332) (lf 66527500509225) (lf 66527500509225)) (node (lf 3211529) (lf 1062952878501363772) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 1098999267706437724) (lf 1106053)) (node (lf 6509830169) (lf 4832198680) (lf 6509830169) (lf 6509830169)) (node (lf 8191291231262545068174) (lf 8043744288718243676218) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960523) (lf 882808887433527356) (lf 7449960523) (lf 7449960523))) (node (node (lf 1006739467) (lf 3260753) (lf 1006739467) (lf 1006739467)) (node (lf 4094009357) (lf 10469572636) (lf 4094009357) (lf 4094009357)) (node (lf 14295916741) (lf 8265123247394833252438) (lf 14295916741) (lf 14295916741)) (node (lf 1990771) (lf 1062972121699680338) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155233932) (lf 3539327) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 9076653869361651826838) (lf 119852807651372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1004406080392364044) (lf 1810525) (lf 1810525)) (node (lf 16712130793) (lf 8560226073697495678984) (lf 16712130793) (lf 16712130793))) (node (node (lf 12550643867) (lf 8855193839290336739344) (lf 12550643867) (lf 12550643867)) (node (lf 11953940559313576148996) (lf 11677368366) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990887) (lf 1044940128051331110) (lf 1990887) (lf 1990887)) (node (lf 14093889000144529899614) (lf 8707908119275567382548) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 9463472261) (lf 3326251) (lf 8707908141265799938108) (lf 9463472261)) (node (lf 1867908) (lf 589848) (lf 1867908) (lf 1867908)) (node (lf 12396644407632502259728) (lf 1080983764853276744) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13429788193594314408036) (lf 1004417079266902084) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7453250302387237781643) (lf 3244381) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 385069) (lf 8855419025868775440412) (lf 385069) (lf 385069)) (node (lf 134705007206549) (lf 115461539487826) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 1099005867393450088) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 113262784528428) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 927843783054671916) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890977949) (lf 1044957718492545036) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599003) (lf 8560054939110678544396) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 95667175669776) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127008023109831) (lf 9150512897748741242926) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676933) (lf 1004413778987139114) (lf 15906676933) (lf 15906676933)) (node (lf 9445859000902036996286) (lf 8707800042780114944038) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764917767) (lf 3522875) (lf 8707908146763358076998) (lf 4764917767)) (node (lf 1035927981531652230) (lf 1008926169741606936) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102158438020456222141603906) (lf 136353669906516) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194347) (lf 1004413780866187334) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973579) (lf 3211625) (lf 1140973579) (lf 1140973579)) (node (lf 1466419) (lf 9150368779262130241576) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 122607895642120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641205973) (lf 8707610875103090622472) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 85771907383428) (lf 14631329882) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860085) (lf 14630469676) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 1004410478975811604) (lf 778327) (lf 778327)) (node (lf 70926889558109) (lf 8707745985290935238668) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 8117414157133615939732) (lf 1008885487811231760) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57729796874249) (lf 131948912115764) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 1004411580500721714) (lf 16040911015) (lf 16040911015)) (node (lf 17248952545) (lf 8560172049193664806954) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936279962468488) (lf 981870486713892892) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8929206034056095482002) (lf 138555109113976) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8657969257) (lf 1044946177043005514) (lf 8657969257) (lf 8657969257))) (node (node (lf 18143082815497) (lf 3252619) (lf 18143082815497) (lf 18143082815497)) (node (lf 1387141674136125460) (lf 95662343831596) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 67626072694859) (lf 1044957718224109576) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577880279) (lf 1098979473275912200) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 837748699420622864) (lf 14429905047) (lf 14429905047)) (node (lf 1564859) (lf 1135023662652096556) (lf 1564859) (lf 1564859)) (node (lf 15101206689) (lf 1098959680724262932) (lf 15101206689) (lf 15101206689)) (node (lf 139104664527069) (lf 1044936278552674324) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269911) (lf 9298122862643030704144) (lf 1269911) (lf 1269911)) (node (lf 8634058124478159274122) (lf 1080980466318344244) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751456828358694338600) (lf 122608835559494) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3326217) (lf 945863686236028996) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 7305793462074738245692) (lf 1138823)) (node (lf 10805813393) (lf 117653515894808) (lf 10805813393) (lf 10805813393)) (node (lf 1712209) (lf 14630469704) (lf 1712209) (lf 1712209)) (node (lf 16846266603) (lf 1004418178241675324) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033287691) (lf 3195219) (lf 5033287691) (lf 5033287691)) (node (lf 1433647) (lf 113260167282716) (lf 1433647) (lf 1433647)) (node (lf 134705007206611) (lf 9298239994716249522262) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255332403) (lf 1044956072647655516) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422724115) (lf 756690501989851164) (lf 3422724115) (lf 3422724115)) (node (lf 136351858475176) (lf 837769590141796396) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605909) (lf 891789698409218060) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114409) (lf 9003001974662858768392) (lf 16712114409) (lf 16712114409))) (node (node (lf 12550627467) (lf 819734300642869264) (lf 12550627467) (lf 12550627467)) (node (lf 116561454579844) (lf 9297996778346138517550) (lf 116561454579844) (lf 116561454579844)) (node (lf 1876069) (lf 1098983323579875366) (lf 1876069) (lf 1876069)) (node (lf 2105567) (lf 846777896155971622) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000375941) (lf 3162419) (lf 8560181070686570725444) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 131948912115736) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 123709085573265) (lf 1135039055815114824) (lf 123709085573265) (lf 123709085573265)) (node (lf 139104396091621) (lf 990899676537126980) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887580933094851559428) (lf 3408225) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 385041) (lf 837761893560320040) (lf 385041) (lf 385041)) (node (lf 65426781003847) (lf 860264503768612872) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867093) (lf 6272523563778688778248) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29138736029715) (lf 123158389325868) (lf 29138736029715) (lf 29138736029715)) (node (lf 138001260044443) (lf 589868) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218709) (lf 1098983321835044876) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250203) (lf 891813890684928012) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736230924) (lf 79169669464080) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1035941177349128326) (lf 8855446057362144362542) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1876165) (lf 1044940128319766570) (lf 1876165) (lf 1876165)) (node (lf 1056893) (lf 9003074048749571244070) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11208302727) (lf 3440961) (lf 9003002015344788996178) (lf 11208302727)) (node (lf 57727112241161) (lf 1117015860944044056) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020456222074355730) (lf 131955757547606) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943823) (lf 990900776048754758) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 3178861) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 1008898681950601256) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711950549) (lf 1004410478170505224) (lf 16711950549) (lf 16711950549)) (node (lf 1135043461982863572) (lf 7231889363602151653384) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 954848892909928580) (lf 16107724912) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8389107765) (lf 16912449580) (lf 8389107765) (lf 8389107765)) (node (lf 1827031) (lf 1004413777510744084) (lf 1827031) (lf 1827031)) (node (lf 68726792364093) (lf 8707908114877520871436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270359) (lf 117657408552976) (lf 270359) (lf 270359)) (node (lf 58829979607051) (lf 14362001460) (lf 58829979607051) (lf 58829979607051)) (node (lf 9076870068535266164902) (lf 1044932977064927282) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3219847) (lf 8707908131370195288106) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605864921497911300) (lf 3162443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 1134992876326191132) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995624981) (lf 8265105228598277226574) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192107217) (lf 1062972121162809418) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5435957257) (lf 3473785) (lf 5435957257) (lf 5435957257)) (node (lf 1396146124410372118) (lf 963865983540641836) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 104576584825608357357895706) (lf 1098953083654496264) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 8560136001704948105224) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330320810210796666888) (lf 981863889643962384) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 175930450870304) (lf 1117010363385823276) (lf 175930450870304) (lf 175930450870304)) (node (lf 876647) (lf 860285396503117862) (lf 876647) (lf 876647)) (node (lf 9445872513900345131228) (lf 8707709960891962720276) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237135) (lf 9150666003643397701648) (lf 1237135) (lf 1237135)) (node (lf 43435743043599) (lf 1135039055815114804) (lf 43435743043599) (lf 43435743043599)) (node (lf 132506789404841) (lf 122609640865874) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326221) (lf 1098986073566904388) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 90117) (lf 3408153) (lf 1098987173078532166) (lf 90117)) (node (lf 1318945) (lf 92361929850904) (lf 1318945) (lf 1318945)) (node (lf 114912858300559) (lf 123157516910646) (lf 114912858300559) (lf 114912858300559)) (node (lf 1117024664621465828) (lf 127558315606120) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 756683911430455428) (lf 3359055) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128654538793098) (lf 10469408796) (lf 128654538793098) (lf 128654538793098)) (node (lf 51132995510293) (lf 9298239990318203011150) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419314385) (lf 1044957723055947856) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88520417976457) (lf 3375485) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107957911) (lf 100059182432300) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003407855819) (lf 860278797688422412) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872528070710259515496) (lf 8117450172732132589576) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1269787) (lf 756683905188560912) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 1080987063388209196) (lf 1614019) (lf 1614019)) (node (lf 876579) (lf 1004406082137194534) (lf 876579) (lf 876579)) (node (lf 9445872510601273245884) (lf 8707745989688981749780) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1089541) (lf 3227943) (lf 7674737350748855124028) (lf 1089541)) (node (lf 352291) (lf 11677319192) (lf 352291) (lf 352291)) (node (lf 53331750412305) (lf 954876376337989704) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846250187) (lf 1062972120223285308) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476770955) (lf 3359063) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 131951865233436) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443482325) (lf 9150666047623862812768) (lf 16443482325) (lf 16443482325)) (node (lf 16443662515) (lf 1098999263142862940) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 107214061027372) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 963870381587218476) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 945860934504169484) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712016057) (lf 6936723446222775697420) (lf 16712016057) (lf 16712016057))) (node (node (lf 51129237069845) (lf 954842291477250064) (lf 51129237069845) (lf 51129237069845)) (node (lf 47834058006599) (lf 116559910174766) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 122607895920682) (lf 7315693637) (lf 7315693637)) (node (lf 2056383) (lf 7305757421183091310630) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1613957) (lf 3424565) (lf 9002956971651933814852) (lf 1613957)) (node (lf 127005875314855) (lf 15033171992) (lf 127005875314855) (lf 127005875314855)) (node (lf 131955422773392) (lf 131955220676686) (lf 131955422773392) (lf 131955422773392)) (node (lf 138554371817700) (lf 1062957277017636932) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 702640716170477700) (lf 3539297) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 368657) (lf 1080956277062205480) (lf 368657) (lf 368657)) (node (lf 14430134471) (lf 860278797419986952) (lf 14430134471) (lf 14430134471)) (node (lf 112434528969722038816768052) (lf 8559919828922833928200) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801155093) (lf 981891932828155950) (lf 46732801155093) (lf 46732801155093)) (node (lf 1548349) (lf 123151745351724) (lf 1548349) (lf 1548349)) (node (lf 1008927827197329564) (lf 1004396185324437524) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68727732084845) (lf 1098979473544347660) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914654638221) (lf 100065222246416) (lf 103914654638221) (lf 103914654638221)) (node (lf 40136939708425) (lf 1080966172666970164) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1098983323848310826) (lf 7047274535) (lf 7047274535)) (node (lf 1056881) (lf 1062950678538584106) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13355901063) (lf 3178821) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335497) (lf 819740897712635932) (lf 101716168335497) (lf 101716168335497)) (node (lf 133605361377491) (lf 136354072559706) (lf 133605361377491) (lf 133605361377491)) (node (lf 8855513644349823500462) (lf 1062972120894373958) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 3457393) (lf 11745222795) (lf 11745222795)) (node (lf 133053122240658) (lf 123156577386536) (lf 133053122240658) (lf 133053122240658)) (node (lf 16644833494) (lf 1004417075240370184) (lf 16644833494) (lf 16644833494)) (node (lf 8121147479) (lf 846777894142705672) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691175955) (lf 1080981571400237142) (lf 3691175955) (lf 3691175955)) (node (lf 68723570810925) (lf 1117005965339246636) (lf 68723570810925) (lf 68723570810925)) (node (lf 12987084341976450695200) (lf 1004423673115541524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245805) (lf 8707610881700160389140) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778263) (lf 8855364976076177129488) (lf 778263) (lf 778263)) (node (lf 99740291233317385788735498) (lf 16912449588) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500738633) (lf 105015978426428) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326211) (lf 891816092660973628) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 155659) (lf 3375389) (lf 1098993770148298834) (lf 155659)) (node (lf 6509830173) (lf 3490021400) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717199) (lf 8855446061760190873654) (lf 131405532717199) (lf 131405532717199)) (node (lf 1925227) (lf 134152767570015) (lf 1925227) (lf 1925227))) (node (node (lf 92368641532038) (lf 3178833) (lf 92368641532038) (lf 92368641532038)) (node (lf 3020251149) (lf 837755297430192156) (lf 3020251149) (lf 3020251149)) (node (lf 12544200348022960848916) (lf 8855419056655101018196) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1153054011731837136) (lf 1044950569250971730) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 720655664502898824) (lf 3383707) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 113254932578348) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675162) (lf 105015709630476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1693423836756607080) (lf 7674737322161552801800) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 6107389979) (lf 756683907067609104) (lf 6107389979) (lf 6107389979)) (node (lf 1613893) (lf 1135039055815114796) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 1004417077253636134) (lf 1990885) (lf 1990885)) (node (lf 1007711) (lf 9002956945263654748180) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 8560226102284798001212) (lf 1409392645)) (node (lf 1867944) (lf 100060390408216) (lf 1867944) (lf 1867944)) (node (lf 62127843385361) (lf 981902372551442504) (lf 62127843385361) (lf 62127843385361)) (node (lf 1941613) (lf 909834889686761540) (lf 1941613) (lf 1941613))) (node (node (lf 11476885643) (lf 3359067) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664227982) (lf 8265096193911231774748) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416725) (lf 105013293342740) (lf 16443416725) (lf 16443416725)) (node (lf 16846315699) (lf 1062977070374420584) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 4832387116) (lf 12013723795) (lf 12013723795)) (node (lf 11585104750433446215706) (lf 1135007169977434156) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 12839492372788973043740) (lf 1004423672578670604) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8255135803) (lf 6936741460621285212172) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 1116971880478507024) (lf 51129237020685) (lf 51129237020685)) (node (lf 98530627489893313900199942) (lf 131953073193006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638241477) (lf 882798991828877354) (lf 15638241477) (lf 15638241477)) (node (lf 1958111) (lf 7748515307749944885286) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 9003074065242245660740) (lf 2617319431)) (node (lf 1035927981531660455) (lf 1080977167783411736) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 50033618231379) (lf 119860995244116) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584210991) (lf 1098986069003329604) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771370446980) (lf 3309923) (lf 85771370446980) (lf 85771370446980)) (node (lf 925737) (lf 95668786282536) (lf 925737) (lf 925737)) (node (lf 14430036119) (lf 860285394489851912) (lf 14430036119) (lf 14430036119)) (node (lf 139104664576213) (lf 8707529810309797806088) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 83418980840616371454885892) (lf 131954482479176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8389107771) (lf 13825065004) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 1004406080929234964) (lf 1826911) (lf 1826911)) (node (lf 68727732019261) (lf 8707709956493916209164) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121508719730829) (lf 9664266256) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729796874309) (lf 117653516124212) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 1004406082942500914) (lf 15638257863) (lf 15638257863)) (node (lf 17249050849) (lf 8560136020396645777450) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13745036271623) (lf 3293509) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637881001) (lf 927827290380140572) (lf 15637881001) (lf 15637881001)) (node (lf 8043744303020015894674) (lf 138553498501216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7584194665) (lf 945866978798223434) (lf 7584194665) (lf 7584194665))) (node (node (lf 1187857) (lf 3277173) (lf 1187857) (lf 1187857)) (node (lf 64325524299827) (lf 95661001654316) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133398278171) (lf 990866691188293640) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130791) (lf 990893082218823688) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 756683904919994384) (lf 14429642899) (lf 14429642899)) (node (lf 138551150198940) (lf 1008922871206674476) (lf 138551150198940) (lf 138551150198940)) (node (lf 17248821469) (lf 1062930883168428052) (lf 17248821469) (lf 17248821469)) (node (lf 139105067180221) (lf 936849887495585812) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319055) (lf 8043744265628499492880) (lf 1319055) (lf 1319055)) (node (lf 981897982089117834) (lf 1008919572671742004) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 108807751488355205487820872) (lf 122608701341764) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3227913) (lf 1098981675520393276) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 1062977067757174888) (lf 1138821)) (node (lf 270353) (lf 360472) (lf 270353) (lf 270353)) (node (lf 8781650092566125297806) (lf 13825065032) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8255266891) (lf 1004410481660166204) (lf 8255266891) (lf 8255266891))) (node (node (lf 2885787659) (lf 3293521) (lf 2885787659) (lf 2885787659)) (node (lf 7315365933) (lf 981870486714122268) (lf 7315365933) (lf 7315365933)) (node (lf 16443416787) (lf 9150566962934502342742) (lf 16443416787) (lf 16443416787)) (node (lf 8255348851) (lf 1098993770618060882) (lf 8255348851) (lf 8255348851))) (node (node (lf 936836693155233928) (lf 79169333854224) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 9076653868811560468630) (lf 123151745187884) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 882810539720867852) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712130745) (lf 8707800026287440527368) (lf 16712130745) (lf 16712130745))) (node (node (lf 14698127515) (lf 9150341744470226436112) (lf 14698127515) (lf 14698127515)) (node (lf 97926681115941660810297348) (lf 954858784151732270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1044957720237375526) (lf 1990891) (lf 1990891)) (node (lf 2105595) (lf 9003056024455457079316) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 9003056046445689634876) (lf 10000343173)) (node (lf 1368103) (lf 116553870278680) (lf 1368103) (lf 1368103)) (node (lf 12396716465226540187664) (lf 1117012562409111624) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 13429734148749317144620) (lf 945863686705791044) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1155085) (lf 3277149) (lf 1155085) (lf 1155085)) (node (lf 3154485265) (lf 783718697226567720) (lf 3154485265) (lf 3154485265)) (node (lf 134704470204565) (lf 120959097626716) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867123) (lf 1099008064269221996) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161436819) (lf 116561319460908) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393259) (lf 954865381221548076) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766869) (lf 1062954524816015372) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598971) (lf 8707628891700623392780) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 7895990169053459496976) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393151111) (lf 9150539919346505515054) (lf 118211393151111) (lf 118211393151111)) (node (lf 1941733) (lf 1004418177033715754) (lf 1941733) (lf 1941733)) (node (lf 2105473) (lf 9002956955159259398182) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 9003056051943247773766) (lf 4765048839)) (node (lf 1384489) (lf 1080983764853276696) (lf 1384489) (lf 1384489)) (node (lf 102157552558725185994768402) (lf 138552693194836) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194343) (lf 1004417079401119814) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301739535) (lf 3260777) (lf 5301739535) (lf 5301739535)) (node (lf 32439284441139) (lf 9297942731852075089960) (lf 32439284441139) (lf 32439284441139)) (node (lf 15101255893) (lf 860290892048072712) (lf 15101255893) (lf 15101255893)) (node (lf 139104664461525) (lf 9002758780282980319240) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 954848892909928580) (lf 15033172003) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 68723570860061) (lf 15033172012) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 891794096455729172) (lf 778319) (lf 778319)) (node (lf 68727329366109) (lf 9002893890470824935436) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615939724) (lf 1080943082922901520) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12101532530700077023240) (lf 138546787188788) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16577781959) (lf 1004418177570586674) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 8707746001783609655338) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 1008892084880769052) (lf 1400875) (lf 1400875)) (node (lf 1744981) (lf 8043735292514105196622) (lf 1744981) (lf 1744981)) (node (lf 7584161873) (lf 1044946171204460618) (lf 7584161873) (lf 7584161873))) (node (node (lf 1140957193) (lf 3375481) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460931489842) (lf 11677319212) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 50033349713947) (lf 1062954524547579912) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577880247) (lf 7231970428395444469768) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870385950048390) (lf 79169669234704) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564855) (lf 981902372551442476) (lf 1564855) (lf 1564855)) (node (lf 9445746397716005126304) (lf 1099000914557960212) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 139104664527037) (lf 1062950677062189076) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269903) (lf 8265123208911926280208) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 1080981565829988404) (lf 1695823) (lf 1695823)) (node (lf 108807751488355205487591464) (lf 122609103994954) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3178765) (lf 990899682509815876) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 7674728343549600366652) (lf 1204359)) (node (lf 15100813469) (lf 123151745122328) (lf 15100813469) (lf 15100813469)) (node (lf 53331750412361) (lf 15033172040) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906726091) (lf 1004423675799896124) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033385995) (lf 3227987) (lf 5033385995) (lf 5033385995)) (node (lf 3154468903) (lf 116558702215196) (lf 3154468903) (lf 3154468903)) (node (lf 121510330785941) (lf 8855446081551400173658) (lf 121510330785941) (lf 121510330785941)) (node (lf 7718199347) (lf 1044956066809110620) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 107212853051420) (lf 5570207763) (lf 5570207763)) (node (lf 16644513974) (lf 100060390408236) (lf 16644513974) (lf 16644513974)) (node (lf 51133398294557) (lf 1004411577950584844) (lf 51133398294557) (lf 51133398294557)) (node (lf 136905641238713) (lf 8707908112678497615880) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111115) (lf 837748699420786704) (lf 14698111115) (lf 14698111115)) (node (lf 125357547602052) (lf 11677532206) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315726437) (lf 1098969576328912934) (lf 7315726437) (lf 7315726437)) (node (lf 2105535) (lf 936849888703545382) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1155205) (lf 3195187) (lf 8707755023276515573828) (lf 1155205)) (node (lf 100617059377319) (lf 13825064984) (lf 100617059377319) (lf 100617059377319)) (node (lf 132505178595473) (lf 116562057658446) (lf 132505178595473) (lf 132505178595473)) (node (lf 1135039063399416036) (lf 1004423676336767044) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887652990688889487364) (lf 3440993) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 925743) (lf 92363808931880) (lf 925743) (lf 925743)) (node (lf 47834326425623) (lf 630578720997998600) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867061) (lf 828739306377019400) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46730922074131) (lf 131948911886371) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224227824150620029098) (lf 113254932742188) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890928797) (lf 1098955282677751820) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846250171) (lf 936849886958714892) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186389) (lf 9664102416) (lf 103914386186389) (lf 103914386186389)) (node (lf 1035945575395639430) (lf 9150593962542034059310) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1044928579018416170) (lf 1892455) (lf 1892455)) (node (lf 8658034801) (lf 846777896424407082) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355786375) (lf 3473729) (lf 9003056064037875679324) (lf 13355786375)) (node (lf 7046766601) (lf 756690502258327580) (lf 7046766601) (lf 7046766601)) (node (lf 120410953392339) (lf 136353804124246) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040943791) (lf 1004423676470984774) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 3195245) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 100066832859176) (lf 102816619585683) (lf 102816619585683)) (node (lf 136354475983060) (lf 891817738707189768) (lf 136354475983060) (lf 136354475983060)) (node (lf 1117027414004498644) (lf 7305676339897124077576) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 116558702747780) (lf 16643981347) (lf 116558702747780) (lf 116558702747780)) (node (lf 4094009373) (lf 954876376337989676) (lf 4094009373) (lf 4094009373)) (node (lf 1827023) (lf 1004417076045676564) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419772) (lf 9003056020057410568204) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778273) (lf 119856431841296) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 14630469684) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1908841) (lf 1044957721042681906) (lf 1908841) (lf 1908841)) (node (lf 3260675) (lf 1044936280565940274) (lf 3260675) (lf 3260675)))) (node (node (node (lf 79791760605869319544422404) (lf 3195211) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 102816082649227) (lf 783712100559470620) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158341) (lf 8265123242996786741326) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192074449) (lf 1098989367538212938) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 82209907356971112272592904) (lf 3506553) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1396180759362289702) (lf 1008901980485435436) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 121510733439179) (lf 1099000913752653832) (lf 121510733439179) (lf 121510733439179)) (node (lf 9150697582724241866934) (lf 8707709954294892953608) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1261025489527685140) (lf 1080943082922508304) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 565315) (lf 1135024762163740716) (lf 565315) (lf 565315)) (node (lf 942183) (lf 1004400584578973734) (lf 942183) (lf 942183)) (node (lf 9445872513900345131196) (lf 9002857866071852417044) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1826967) (lf 9298239956233342550032) (lf 1826967) (lf 1826967)) (node (lf 100949364644900102929465414) (lf 8855274924974350483510) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 136905372803301) (lf 120959098355804) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457297) (lf 936857586492899398) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 1044946176573243466) (lf 155653)) (node (lf 2214830105) (lf 783718697226534936) (lf 2214830105) (lf 2214830105)) (node (lf 131405666967751) (lf 131953610063926) (lf 131405666967751) (lf 131405666967751)) (node (lf 1117020816129425576) (lf 129755191378028) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 79174032212100) (lf 3440975) (lf 79174032212100) (lf 79174032212100)) (node (lf 128655344099466) (lf 1080949679992504348) (lf 128655344099466) (lf 128655344099466)) (node (lf 64327672045589) (lf 8043744303011894837332) (lf 64327672045589) (lf 64327672045589)) (node (lf 9445818464107210014928) (lf 1062972121565462608) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114908697043081) (lf 3391869) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669491) (lf 102258474123308) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410684874907) (lf 1004393985764278284) (lf 120410684874907) (lf 120410684874907)) (node (lf 1693423836756623476) (lf 8560172030501967134728) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 3959660571) (lf 6420223621556246741008) (lf 3959660571) (lf 3959660571)) (node (lf 1630403) (lf 1117015860944044076) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 1004410480183771174) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056887) (lf 9002893894868871446548) (lf 1056887) (lf 1056887)))) (node (node (node (lf 872488965) (lf 3260711) (lf 8560181066288524214332) (lf 872488965)) (node (lf 417827) (lf 4832264216) (lf 417827) (lf 417827)) (node (lf 62127843434513) (lf 981901273039798344) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846250155) (lf 1099000917242314812) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 3424599) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 138548935098396) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14832803989) (lf 9298240000213807661152) (lf 14832803989) (lf 14832803989)) (node (lf 16577880275) (lf 1099000919389798492) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 13086654508) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 1008906378532012076) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556701) (lf 945832893937762316) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445854497302812360888) (lf 8707610877302113878028) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521685) (lf 963849490866208784) (lf 51129505521685) (lf 51129505521685)) (node (lf 47833655336967) (lf 117659421818926) (lf 47833655336967) (lf 47833655336967)) (node (lf 7852564549) (lf 860290894329774122) (lf 7852564549) (lf 7852564549)) (node (lf 2023663) (lf 7674692302657953431590) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1105927) (lf 3359031) (lf 9003002007648207601732) (lf 1105927)) (node (lf 127004935774343) (lf 16107044888) (lf 127004935774343) (lf 127004935774343)) (node (lf 1080987069898670224) (lf 136353267253326) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 138554573168868) (lf 1062957271447494724) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 702640716170477700) (lf 3162467) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 925741) (lf 1116985074618040360) (lf 925741) (lf 925741)) (node (lf 16577650899) (lf 1004393985495842824) (lf 16577650899) (lf 16577650899)) (node (lf 112434676543674628493180980) (lf 8707493781512778776584) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46732801187861) (lf 113254932578339) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094124085) (lf 131948912115756) (lf 4094124085) (lf 4094124085)) (node (lf 9298167940976811344028) (lf 1004400583371014164) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 68727732084829) (lf 7231970430594467725324) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 103914386137229) (lf 837748700360425488) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729796874311) (lf 1135009369000722484) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 1099000916034355242) (lf 6912794663) (lf 6912794663)) (node (lf 1056865) (lf 7231970447087142141994) (lf 1056865) (lf 1056865)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160359) (lf 837755296490553372) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410953375891) (lf 138553095848026) (lf 120410953375891) (lf 120410953375891)) (node (lf 1974385) (lf 1098987168514957382) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3482023) (lf 11745222791) (lf 11745222791)) (node (lf 133053390676114) (lf 131952670539816) (lf 133053390676114) (lf 133053390676114)) (node (lf 16644833492) (lf 945830694914506760) (lf 16644833492) (lf 16644833492)) (node (lf 8121147447) (lf 882806691161735176) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838659603) (lf 1080987068958376032) (lf 5838659603) (lf 5838659603)) (node (lf 139100906021021) (lf 1135020364117164076) (lf 139100906021021) (lf 139100906021021)) (node (lf 106390194929471084095471648) (lf 1044916484390510612) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139105067245789) (lf 9002758786880050085908) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10551960966120767406094) (lf 7896161305839299887120) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 129207314800843) (lf 954876376337989684) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642313) (lf 122608164470844) (lf 66528037642313) (lf 66528037642313)) (node (lf 3350935) (lf 936852088934760508) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3391773) (lf 1044956072177893468) (lf 286739)) (node (lf 2214797329) (lf 100059182366744) (lf 2214797329) (lf 2214797329)) (node (lf 131405532684431) (lf 123157785346106) (lf 131405532684431) (lf 131405532684431)) (node (lf 7315742795) (lf 134155385372788) (lf 7315742795) (lf 7315742795))) (node (node (lf 92368641532036) (lf 3211601) (lf 92368641532036) (lf 92368641532036)) (node (lf 7315234859) (lf 8855274910680699322396) (lf 7315234859) (lf 7315234859)) (node (lf 12544308438262509879316) (lf 9150566961834990714964) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153054011731804368) (lf 1044957723190165586) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7674566190327676371080) (lf 3441023) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653869361651925158) (lf 116553870114860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 122607895674892) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554793) (lf 8560181037701221892104) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 92368640737296) (lf 10537361555) (lf 10537361555)) (node (lf 11953940565910847266882) (lf 1135043453861691436) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1876163) (lf 1004418176765280294) (lf 1876163) (lf 1876163)) (node (lf 974959) (lf 8560280123490093989908) (lf 974959) (lf 974959)))) (node (node (node (lf 4630618117) (lf 3195179) (lf 8707800054874742849596) (lf 4630618117)) (node (lf 15302197380) (lf 1080963973643681816) (lf 15302197380) (lf 15302197380)) (node (lf 62128917192721) (lf 1080981565829988424) (lf 62128917192721) (lf 62128917192721)) (node (lf 68726792478765) (lf 909834883244310596) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624369291) (lf 3440987) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 8855392004271011168284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134705007206597) (lf 12819300447) (lf 134705007206597) (lf 134705007206597)) (node (lf 16309182643) (lf 1099005865245966440) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 13086818348) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648939) (lf 102259413696556) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890978005) (lf 1044940126306500620) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599027) (lf 7231889365801174908940) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 1134986279256424464) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217785703672605851654) (lf 136351119769646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908965) (lf 1004410480452206634) (lf 1908965) (lf 1908965)) (node (lf 1958079) (lf 9002893904764476096550) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 8560226107782356140102) (lf 4764803079)) (node (lf 1035923583082487942) (lf 981901273039798296) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 63228026200147) (lf 123159530176596) (lf 63228026200147) (lf 63228026200147)) (node (lf 7449960495) (lf 1099000917779185732) (lf 7449960495) (lf 7449960495))) (node (node (lf 85771571798148) (lf 3342691) (lf 85771571798148) (lf 85771571798148)) (node (lf 925713) (lf 8264925063722461151272) (lf 925713) (lf 925713)) (node (lf 16577650839) (lf 1004400582565707784) (lf 16577650839) (lf 16577650839)) (node (lf 139104933028069) (lf 828753600028393480) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117108525670547) (lf 13825064995) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064504365) (lf 14227767340) (lf 33539064504365) (lf 33539064504365)) (node (lf 794719) (lf 882810540257738772) (lf 794719) (lf 794719)) (node (lf 68727731888189) (lf 7305793435686459179020) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 6936696433977169445004) (lf 954842291477479440) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535120437257) (lf 119852807815220) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 882810542271004722) (lf 15638257831) (lf 15638257831)) (node (lf 17249018097) (lf 8707709972986590625834) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 22541666164743) (lf 3342661) (lf 22541666164743) (lf 22541666164743)) (node (lf 15637749897) (lf 954848888547016732) (lf 15637749897) (lf 15637749897)) (node (lf 8929188018558074372242) (lf 136355548954736) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8657969261) (lf 1004418179181199434) (lf 8657969261) (lf 8657969261))) (node (node (lf 9346855575561) (lf 3309941) (lf 9346855575561) (lf 9346855575561)) (node (lf 64324987412501) (lf 819750793317302316) (lf 64324987412501) (lf 64324987412501)) (node (lf 67626206978123) (lf 1004423672310235144) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130775) (lf 1044936277747367944) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 79167790186512) (lf 12282159239) (lf 12282159239)) (node (lf 138551150198940) (lf 1080980466318344236) (lf 138551150198940) (lf 138551150198940)) (node (lf 15101304993) (lf 1062972117538930708) (lf 15101304993) (lf 15101304993)) (node (lf 141304224653533) (lf 945857086750343188) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564833) (lf 8855401004873196158992) (lf 1564833) (lf 1564833)) (node (lf 1053955576127045770) (lf 963886874261880884) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 108807751488355205487820840) (lf 108864470450246) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260681) (lf 891820490707484740) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1099005864776204392) (lf 1204357)) (node (lf 6509830161) (lf 113254932512792) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092566125265038) (lf 14227767368) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7181262891) (lf 1004411581171810364) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033271307) (lf 3342673) (lf 5033271307) (lf 5033271307)) (node (lf 7315234829) (lf 1080949679992668188) (lf 7315234829) (lf 7315234829)) (node (lf 14295916693) (lf 9298140915524447191126) (lf 14295916693) (lf 14295916693)) (node (lf 7852679251) (lf 1098993765584724050) (lf 7852679251) (lf 7852679251))) (node (node (lf 936836693155217544) (lf 107212047745040) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 136901614297257) (lf 131948911951916) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057755) (lf 882782499154460684) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283625) (lf 8117513223126915891208) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627475) (lf 783705503087034384) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 1080959575597154350) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990851) (lf 1062954526560845862) (lf 1990851) (lf 1990851)) (node (lf 2105591) (lf 6936741474914936373286) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1122437) (lf 3244337) (lf 9003074060844199149628) (lf 1122437)) (node (lf 30239724216359) (lf 117653516124184) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396716473473078771728) (lf 1080987063388209224) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13429788191944845590572) (lf 945863680263340100) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583686701) (lf 92362466754600) (lf 7583686701) (lf 7583686701)) (node (lf 9003002017000365523092) (lf 127556167467103) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306159669) (lf 1099008059235991647) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 7748434236364146507923) (lf 117660831105068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 1080966172666970156) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733455517) (lf 1062926485121916940) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846315739) (lf 846777894411141132) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 8855220860888101011472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1035945575865442498) (lf 8855401021365870575662) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443547845) (lf 990896932791222314) (lf 16443547845) (lf 16443547845)) (node (lf 8658067577) (lf 8707908129171172032550) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9597689991) (lf 3375425) (lf 8707908152260916215888) (lf 9597689991)) (node (lf 2751782921) (lf 1135026961187029016) (lf 2751782921) (lf 2751782921)) (node (lf 102158438002440724053245970) (lf 119861129461846) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194319) (lf 945864779774967878) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723147) (lf 3309929) (lf 5301723147) (lf 5301723147)) (node (lf 63225878470707) (lf 819747494782468136) (lf 63225878470707) (lf 63225878470707)) (node (lf 16711868629) (lf 1004406080123928584) (lf 16711868629) (lf 16711868629)) (node (lf 9298276040563618513108) (lf 828755799051681800) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 116558702747794) (lf 16107044899) (lf 116558702747794) (lf 116558702747794)) (node (lf 4094074925) (lf 16107044908) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 1004411578487455764) (lf 1843423) (lf 1843423)) (node (lf 68727329366077) (lf 8560181039900245147660) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 8117414155484147122316) (lf 1116971880478736400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663051) (lf 13825065012) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 1004423675128807474) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 8560181056392919564330) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926016521) (lf 3293511) (lf 40134926016521) (lf 40134926016521)) (node (lf 90067113590792198824411146) (lf 1080949679992438812) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132995625029) (lf 8265096221399022469198) (lf 51132995625029) (lf 51132995625029)) (node (lf 111225898279995991999184976) (lf 1044957722653294666) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 44531361882121) (lf 3424633) (lf 44531361882121) (lf 44531361882121)) (node (lf 1387172460931489812) (lf 927837185984806956) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 67626072694811) (lf 1062972116733624328) (lf 67626072694811) (lf 67626072694811)) (node (lf 16577781975) (lf 7305757404690416893960) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 9663873040) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564847) (lf 1008923970718318636) (lf 1564847) (lf 1564847)) (node (lf 843877) (lf 860280998456541222) (lf 843877) (lf 843877)) (node (lf 139104664395965) (lf 1098979474081218580) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564827) (lf 9150566924451595370512) (lf 1564827) (lf 1564827)) (node (lf 44535523139655) (lf 1008926169741606964) (lf 44535523139655) (lf 44535523139655)) (node (lf 108807751488355205353373736) (lf 114362028589136) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244301) (lf 1044942878038360132) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 8560172059089269456956) (lf 1204363)) (node (lf 15100813457) (lf 131948911886360) (lf 15100813457) (lf 15100813457)) (node (lf 62127843434569) (lf 16107044936) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906726059) (lf 1044940129527726140) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033517067) (lf 3277139) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 117658213859356) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 9150593986731289870426) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 1044957723861254236) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422773267) (lf 10469269532) (lf 3422773267) (lf 3422773267)) (node (lf 136351858475176) (lf 12214255660) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605853) (lf 909804096918732812) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114361) (lf 9003074032256896827400) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698373275) (lf 79169669398544) (lf 14698373275) (lf 14698373275)) (node (lf 1026937276495052932) (lf 1080959575597318190) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852597349) (lf 1099000915765919782) (lf 7852597349) (lf 7852597349)) (node (lf 2056439) (lf 1044936279760633894) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 8560226106682844512324) (lf 13221601413)) (node (lf 96218610196615) (lf 14227767320) (lf 96218610196615) (lf 96218610196615)) (node (lf 132506252353681) (lf 117661569302606) (lf 132506252353681) (lf 132506252353681)) (node (lf 1135039063399416036) (lf 1044942878508122180) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887652997285959254020) (lf 3473761) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7583686673) (lf 11274649640) (lf 7583686673) (lf 7583686673)) (node (lf 12618104422856248672326) (lf 1004379691844468744) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528305913909) (lf 6936606350433440595976) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139004497941) (lf 131948912074796) (lf 29139004497941) (lf 29139004497941)) (node (lf 9224227824150620029082) (lf 116553870278700) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218653) (lf 1099000914021089292) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846119099) (lf 990893082487259148) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506572230805) (lf 954842291477315600) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 9298239972726016966702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449944167) (lf 1044957720505810986) (lf 7449944167) (lf 7449944167)) (node (lf 8658034785) (lf 882806693443436586) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208351879) (lf 3506497) (lf 9003074085033454960744) (lf 11208351879)) (node (lf 12416524455) (lf 8264898035527627112476) (lf 12416524455) (lf 12416524455)) (node (lf 133605092925651) (lf 138552827412566) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040911055) (lf 1044943972181205062) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 3244397) (lf 9731956871) (lf 9731956871)) (node (lf 133603213631667) (lf 11274879016) (lf 133603213631667) (lf 133603213631667)) (node (lf 15034138836) (lf 891787499385962504) (lf 15034138836) (lf 15034138836)) (node (lf 1135041812513980628) (lf 8560054936911655288840) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1237015) (lf 16912449571) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 963883575726948396) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 945837291984273428) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658288700) (lf 9003074034455920082956) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221207) (lf 123154966773776) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 15033172020) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66528037642343) (lf 1062972119552196658) (lf 66528037642343) (lf 66528037642343)) (node (lf 3285391) (lf 8707709977384637136946) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605869320014209028) (lf 3244363) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 129205167055019) (lf 6862972507520915324956) (lf 129205167055019) (lf 129205167055019)) (node (lf 46734814781461) (lf 8855446074954330406990) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347177) (lf 1099000918181838922) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79724190736521) (lf 3539321) (lf 79724190736521) (lf 79724190736521)) (node (lf 1396180759362289686) (lf 1080959575597105196) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 138003542139091) (lf 860268902083624972) (lf 138003542139091) (lf 138003542139091)) (node (lf 2039929) (lf 7305793433487435923464) (lf 2039929) (lf 2039929))) (node (node (lf 1261021641035644936) (lf 702640709660016656) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 581699) (lf 1008926169741606956) (lf 581699) (lf 581699)) (node (lf 843843) (lf 105015709843494) (lf 843843) (lf 843843)) (node (lf 9445872513900345000124) (lf 7748515297854340235284) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564815) (lf 85764859985944) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465358) (lf 963870381587365942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789388457) (lf 122610311954524) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490065) (lf 990900782021443654) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 286725) (lf 3490073) (lf 1044949475108126800) (lf 286725)) (node (lf 2214830097) (lf 11274616856) (lf 2214830097) (lf 2214830097)) (node (lf 131405532717255) (lf 8855392018564662329398) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117024664621465768) (lf 129757338861676) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 756683911430455428) (lf 3457359) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053944579064422538) (lf 1134992876326256668) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 64327135043605) (lf 8855401042256591503444) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 990907373118521426) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114909770817677) (lf 3416479) (lf 114909770817677) (lf 114909770817677)) (node (lf 135802102669463) (lf 4832264236) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675210) (lf 860280996711710732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1693419988264583272) (lf 8707745983091911983112) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 6107144219) (lf 756683905725431824) (lf 6107144219) (lf 6107144219)) (node (lf 1663171) (lf 1135030259721961516) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 1004411579695415334) (lf 1892581) (lf 1892581)) (node (lf 1056863) (lf 8117459186528457113620) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409359877) (lf 3309863) (lf 8707755018878469062716) (lf 1409359877)) (node (lf 15369314437) (lf 426008) (lf 15369314437) (lf 15369314437)) (node (lf 62128917192777) (lf 1080980466318344264) (lf 62128917192777) (lf 62128917192777)) (node (lf 15772246187) (lf 891820484734795844) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 3490135) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 7896134290838605381660) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443416773) (lf 105012488036360) (lf 16443416773) (lf 16443416773)) (node (lf 16577880243) (lf 1062977068226936936) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 107214597963820) (lf 12013707411) (lf 12013707411)) (node (lf 67624059232307) (lf 1080963973643681836) (lf 67624059232307) (lf 67624059232307)) (node (lf 12839492374438441861204) (lf 1004418175020449804) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615707) (lf 9002758782482003574796) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129505521677) (lf 1008885487811002384) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834057990151) (lf 119858445107246) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906709733) (lf 1004406082405629994) (lf 15906709733) (lf 15906709733)) (node (lf 2023647) (lf 8560136018197622521894) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1006706695) (lf 3424567) (lf 8707908145663846449220) (lf 1006706695)) (node (lf 127005875364007) (lf 16643981336) (lf 127005875364007) (lf 127005875364007)) (node (lf 1080987069898670224) (lf 138552290541646) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1957999) (lf 1062972120760156228) (lf 1957999) (lf 1957999))) (node (node (lf 79174300680324) (lf 3195235) (lf 79174300680324) (lf 79174300680324)) (node (lf 7583670289) (lf 1134999473395957800) (lf 7583670289) (lf 7583670289)) (node (lf 14430134423) (lf 860280996443275272) (lf 14430134423) (lf 14430134423)) (node (lf 139104933028083) (lf 9002641686692668473352) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980732527781374738436) (lf 117653515960355) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094124077) (lf 136347495497772) (lf 4094124077) (lf 4094124077)) (node (lf 1135030266232520860) (lf 105015709696020) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727732084797) (lf 7305757406889440149516) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121506572181645) (lf 7896044212248988041232) (lf 121506572181645) (lf 121506572181645)) (node (lf 44535120453641) (lf 589876) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 105015709941810) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 7305757423382114566186) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 85766739165212) (lf 128104447402121) (lf 128104447402121)) (node (lf 133605092909203) (lf 131956428636256) (lf 133605092909203) (lf 133605092909203)) (node (lf 70926084186217) (lf 1099000917913403462) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892706439) (lf 3539313) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322962) (lf 136350717116456) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 51133398278219) (lf 1004418174752014344) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986667575) (lf 891813890416492552) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 1117024662070427760) (lf 5838921751) (lf 5838921751)) (node (lf 12685099164) (lf 963886874261880876) (lf 12685099164) (lf 12685099164)) (node (lf 12987084341976450596896) (lf 1044957719029415956) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 139105067245757) (lf 828755799856988180) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319067) (lf 8043735258429244735504) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 963883575726948404) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642281) (lf 107764958822468) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178761) (lf 1044938479991849020) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 1062970470687408220) (lf 77978150488493595035746308)) (node (lf 270361) (lf 102258474057752) (lf 270361) (lf 270361)) (node (lf 8781650092566125297862) (lf 138550948364346) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742763) (lf 882810542942093372) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3244369) (lf 1138699) (lf 1138699)) (node (lf 59926403964941) (lf 9150422815860589019164) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832804051) (lf 9298239993616737894484) (lf 14832804051) (lf 14832804051)) (node (lf 1153054011597586640) (lf 1062964968028889170) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 936828446616682632) (lf 3506559) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653869361651925142) (lf 117653515960364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 860290892316508172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130805) (lf 8707754990291166740488) (lf 16712130805) (lf 16712130805))) (node (node (lf 10537361547) (lf 8264898028930557345808) (lf 10537361547) (lf 10537361547)) (node (lf 11953868501719538221060) (lf 837765192095268910) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1925351) (lf 1004423674323501094) (lf 1925351) (lf 1925351)) (node (lf 974943) (lf 9003001981259928535060) (lf 974943) (lf 974943)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 8560280145480326545468) (lf 4630683653)) (node (lf 15302197380) (lf 12482723864) (lf 15302197380) (lf 15302197380)) (node (lf 12396716473473078771784) (lf 1008926169741606984) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 68727060930605) (lf 1004413780731969604) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624500363) (lf 3539291) (lf 13624500363) (lf 13624500363)) (node (lf 3154485289) (lf 8043744272225569259548) (lf 3154485289) (lf 3154485289)) (node (lf 121510330671253) (lf 107764958093380) (lf 121510330671253) (lf 121510330671253)) (node (lf 9224480056519836713138) (lf 1099005860212703327) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 1597484) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 12482723884) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218715) (lf 1044912086343999500) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599019) (lf 7305676342096147333132) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 783705504831881232) (lf 51131384569869) (lf 51131384569869)) (node (lf 98531217821732469624815622) (lf 138550143057966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 1004411579963850794) (lf 16443613413) (lf 16443613413)) (node (lf 1827007) (lf 8707755006783841157158) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 9003002008747719229510) (lf 2617368583)) (node (lf 1035927981128999046) (lf 981902372551442456) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 63228026216531) (lf 131955623329876) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449731119) (lf 909835982755938374) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3178857) (lf 1171471) (lf 1171471)) (node (lf 11216124825265393434640) (lf 8855220874082240544808) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 135804116164807) (lf 105015709597704) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028053) (lf 6936723444023752441864) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 117108525670533) (lf 14227767331) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064504349) (lf 14362001452) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 882786897200971796) (lf 778331) (lf 778331)) (node (lf 70926889558125) (lf 8560172032700990390284) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8117288054694580748428) (lf 963849490866438160) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57729259970569) (lf 123151745351732) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 1004410480989077554) (lf 16040911047) (lf 16040911047)) (node (lf 17249018081) (lf 7305793452179133595690) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 40133852209159) (lf 3162439) (lf 40133852209159) (lf 40133852209159)) (node (lf 128105521160329) (lf 963856087935975452) (lf 128105521160329) (lf 128105521160329)) (node (lf 8929206032956583854226) (lf 138554572243056) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7584194641) (lf 990902975072010314) (lf 7584194641) (lf 7584194641))) (node (node (lf 44531361898509) (lf 3342709) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325524299797) (lf 837765192095219756) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133398212635) (lf 1044909887320743944) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130743) (lf 1062950676256882696) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 79168327057424) (lf 14429642887) (lf 14429642887)) (node (lf 16912982172) (lf 1117009263874179116) (lf 16912982172) (lf 16912982172)) (node (lf 141302345474257) (lf 1098983322371915796) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224653501) (lf 990893083024130068) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1826977) (lf 9150548910053085855760) (lf 1826977) (lf 1826977)) (node (lf 1053962173196812426) (lf 981901273039798324) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 108807456308923179341512744) (lf 108863999959110) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293449) (lf 936856486981271620) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3408159) (lf 1099008063799459948) (lf 1597573)) (node (lf 794657) (lf 116553870049304) (lf 794657) (lf 794657)) (node (lf 8781650092016033906830) (lf 14362001480) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040960235) (lf 1004413780195098684) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 3162451) (lf 2885804043) (lf 2885804043)) (node (lf 59927477723149) (lf 1134992876326420508) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510330785989) (lf 8855446079352376918102) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852679219) (lf 1099000918718709842) (lf 7852679219) (lf 7852679219))) (node (node (lf 1204243) (lf 13086588952) (lf 1204243) (lf 1204243)) (node (lf 12416630952) (lf 138546787024940) (lf 12416630952) (lf 12416630952)) (node (lf 53332555816989) (lf 1004410478438940684) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018101) (lf 9002956938666584981512) (lf 17249018101) (lf 17249018101))) (node (node (lf 14698111123) (lf 79168327221264) (lf 14698111123) (lf 14698111123)) (node (lf 125358554259650) (lf 1135002771930906670) (lf 125358554259650) (lf 125358554259650)) (node (lf 1089999768121016514) (lf 1062972118746890278) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 2105583) (lf 8707628905994274553894) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221568645) (lf 3326257) (lf 7674737355146901635140) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 119852807815192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132506252353743) (lf 1117024657037197384) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104396091627) (lf 1004418178778546244) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 80999653353768227677749252) (lf 3375457) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 385065) (lf 819747494782402600) (lf 385065) (lf 385065)) (node (lf 1761367) (lf 134153237332063) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 1099008066416705644) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1220629) (lf 119859854393388) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 1116994970222805036) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103053766813) (lf 1062972117002059788) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315707) (lf 882806691430170636) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 819734300642934800) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 963883583311200390) (lf 9298140893534214635566) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007269) (lf 1004423674591936554) (lf 2007269) (lf 2007269)) (node (lf 8658067553) (lf 9003056034351061729318) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10134560903) (lf 3408193) (lf 9003056057440805912656) (lf 10134560903)) (node (lf 7046766631) (lf 1080987063388209176) (lf 7046766631) (lf 7046766631)) (node (lf 102158438020455122562727954) (lf 123159664394326) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194287) (lf 1004418178912763974) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301723143) (lf 3342697) (lf 5301723143) (lf 5301723143)) (node (lf 92487031301390908245950482) (lf 981877083783725096) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16711950551) (lf 882780300131205128) (lf 16711950551) (lf 16711950551)) (node (lf 1135043461982863588) (lf 6936741458422261956616) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 116558232961156) (lf 16107044931) (lf 116558232961156) (lf 116558232961156)) (node (lf 4094074909) (lf 16643981356) (lf 4094074909) (lf 4094074909)) (node (lf 1827035) (lf 909808494965243924) (lf 1827035) (lf 1827035)) (node (lf 68727329235005) (lf 8707800028486463782924) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117414157133615890572) (lf 116557896908816) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 58829979639883) (lf 14227767348) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 1044940128856637490) (lf 15503777959) (lf 15503777959)) (node (lf 3195139) (lf 8707800044979138199594) (lf 3195139) (lf 3195139)))) (node (node (node (lf 40134926082057) (lf 3424585) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884478223274941366282) (lf 1116978477548273692) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045651) (lf 8855392031758801862734) (lf 64327672045651) (lf 64327672045651)) (node (lf 132507192107241) (lf 1062960569982378058) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5435957261) (lf 3449251) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 954858784151683116) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1098983321566609416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 7674692286165279014920) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619751945) (lf 963849490866044944) (lf 18143619751945) (lf 18143619751945)) (node (lf 1056829) (lf 1080981565829988396) (lf 1056829) (lf 1056829)) (node (lf 876645) (lf 1004396186532397094) (lf 876645) (lf 876645)) (node (lf 139104127525053) (lf 8560136008302017871892) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826971) (lf 8855446040869469945872) (lf 1826971) (lf 1826971)) (node (lf 61028197556295) (lf 1080987063388209204) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905372803303) (lf 114361558098000) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293453) (lf 1062957276547874884) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1597579) (lf 3162407) (lf 8707746011679214305340) (lf 1597579)) (node (lf 123156108116112) (lf 136347495268376) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535523123217) (lf 16643981384) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040943819) (lf 1044957721713770556) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3424597) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 119857237147676) (lf 131403384971431) (lf 131403384971431)) (node (lf 134704470319253) (lf 9150666044325327929434) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846332147) (lf 1062970465587028060) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570256915) (lf 981870486713819164) (lf 5570256915) (lf 5570256915)) (node (lf 136351858475176) (lf 927841584031383596) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725987057749) (lf 1004413776973873164) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249018089) (lf 828743704692031500) (lf 17249018089) (lf 17249018089))) (node (node (lf 1286173) (lf 9664036880) (lf 1286173) (lf 1286173)) (node (lf 1026937276495052932) (lf 1116988373153153070) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258181) (lf 860285396771553322) (lf 7047258181) (lf 7047258181)) (node (lf 2056431) (lf 1062950678270148646) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1220741) (lf 3375413) (lf 8707800059272789360708) (lf 1220741)) (node (lf 127005338443943) (lf 14362001432) (lf 127005338443943) (lf 127005338443943)) (node (lf 131956429430990) (lf 119860592590926) (lf 131956429430990) (lf 131956429430990)) (node (lf 131957302051044) (lf 1044942872669577284) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 86321394720907) (lf 3490145) (lf 86321394720907) (lf 86321394720907)) (node (lf 368681) (lf 927833887449907240) (lf 368681) (lf 368681)) (node (lf 12618104422856248672278) (lf 860268901815189512) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329169461) (lf 7231754255613330292744) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46731190542357) (lf 136352529055788) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 117653516124204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053717661) (lf 860278798225293332) (lf 139103053717661) (lf 139103053717661)) (node (lf 9298289549712696230074) (lf 1044936278015803404) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386186381) (lf 1080943082922737680) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535120453701) (lf 12482723892) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 1062954526829281322) (lf 7986815079) (lf 7986815079)) (node (lf 1056889) (lf 936849888971980842) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13355835527) (lf 3522881) (lf 13355835527) (lf 13355835527)) (node (lf 11342766217) (lf 783712100156801052) (lf 11342766217) (lf 11342766217)) (node (lf 118211795902611) (lf 123159932829786) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040911023) (lf 1044957722384859206) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 3342701) (lf 11745239183) (lf 11745239183)) (node (lf 102266796662930) (lf 1080956277062434856) (lf 102266796662930) (lf 102266796662930)) (node (lf 136354475983060) (lf 1004411577682149384) (lf 136354475983060) (lf 136354475983060)) (node (lf 1135043461982748884) (lf 8707628889501600137224) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 3691192343) (lf 16913031292) (lf 3691192343) (lf 3691192343)) (node (lf 8389107741) (lf 1008919572671741996) (lf 8389107741) (lf 8389107741)) (node (lf 70925010313249) (lf 1004418175557320724) (lf 70925010313249) (lf 70925010313249)) (node (lf 114852675792889672121417788) (lf 7231871355800711905300) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778267) (lf 131951059927056) (lf 778267) (lf 778267)) (node (lf 12175328513094792527882) (lf 16107044916) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 66527500754985) (lf 1098976173398679602) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293443) (lf 8707908135768241799218) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92918464454791) (lf 3260747) (lf 92918464454791) (lf 92918464454791)) (node (lf 102266259726474) (lf 95667980976156) (lf 102266259726474) (lf 102266259726474)) (node (lf 64327135158293) (lf 9150593980134220103758) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507057856721) (lf 1004418179583852624) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114908697059469) (lf 3187075) (lf 114908697059469) (lf 114908697059469)) (node (lf 1396180759362191382) (lf 1116988373152940076) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 138003542139083) (lf 666609717040283660) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440393833) (lf 7674728314962298044424) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1261025489527685128) (lf 85771570872336) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 614467) (lf 1080983764853276716) (lf 614467) (lf 614467)) (node (lf 843811) (lf 122607895887910) (lf 843811) (lf 843811)) (node (lf 9445872513899808129212) (lf 8117450179329202356244) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1826959) (lf 10469212184) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929432590) (lf 1080963973643829302) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 136904835899561) (lf 127556168122472) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326229) (lf 1044943977549987910) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p32404 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe141db43ed870e0fb21f7c38707dd11be1c4846e8a1f155c287450b8aae142a284c5570a1114362ab850ca0e30e1c83845738aaa15ca8aec38522b946162d990f4a28b0e248a251838b6e440a857c373215d460601e888089670104259517f8cae1a328bec11300ba09328bdc17b22f322ec402c8f7100945de09481588107037c0414817902e07928bac02f072545ce42488a79182229a423c8f7108d45c632b8686a2df0924125801122c145b636183931ecb21ac4764f5f9ebe3d928b5c4a5011945a62ea85cd0e490e7e2d8839ea2cf18dc31c859685471ec41518200a2bb01942eb83bca1df0394071802087270dec1c94fab8a9a1f142b14f618f8a148409f914f21de4572236c38908d93d7e7af8f61090e3eaa7afc47f08f63d7a8b2c37501be425a8b1c035228e45862c3822ca2bf173487e8011049d45761048349030a06d2820c47f2081456e2d3860490271ef4290914f0416230c0da88611025159e2a68566873b00dc1ce51598b9a18128abc6530ca2165a8aac8bb11eb23dc47a514f8a9a082c2908562a0b33e3c822847d20b13ece3ca879d0ef13eb61bd802f0292445c1c9446d8d5a11b2547d14f151e0d1c53b4f659eca3ecc23e8faca2a735cc74b847d1c9911b6099846ca2a30e1c3138596a29f0d6c1a48b36867b0dc419e514d806a0164041483190a620c28a5c12908dd45262ac855509bd451e02c824ea28b155c2ac8468a28717542e887b085af089416b5141871204a4236513f8e660cf286dc7c921b544f61c4846c8fdf235445a87eea27700cc0445139862205b40445137870a172c1dc51358b9a092a19fc371067d44ce1b88733067d3d2e31380af05091d763da86bb0eb90aae1ba82aa9e6716dc1184f2b9e663cac1468f4a9e670a4c1448f329f9b0a447e651318b3e17c213ac223012609d2897c65f0cb6165a1c7c37b071d09e6111809304f144b64e58a91016a2ce2415c28f105544ae1e7859f072544a612e830f04a1449e07b80f91d7544966308c6f0a2a319a891c02d2243168c1ca482b8b46183c1bd8223012600b413c882b072921ae45a886a9e3316e478c511f8b6e1b5a88ec03b0451446e01d8230a2331dd425186d8a22f21b43ffc8530ffd3c66021822c9e2b3c5478c847b1e0544560a281b4a227169c2e690ec8827155421c80e10825444606f8110a21f1ee41bc510d86f6168c1c8510b81ea2772861c0932185442687687c70f61441e1c2855b0ab20ef2066c21d0199441604e8276907323fc41c411596a618bc635410f822a07ac0875103807e08ba086c0e1021944060998470a1ff1fa443250fd8b5a08b287dc029072143e61c2805f01d20ef287bc5ad21eb00ec11650f3814a0faa878c55902de00840c68200a1df22e4406c907101943b6397872d0b2d033606f81128193032400980cca1d702941f650e98e6214dc3bf508b8ab603a484550e7814a0fba872c73508c2142a871c85d117f230445f50e18072048c01050df8e56062c19450dd86e21cec86dc6510f6143662ab83710e7a1ec286bc6cf0ef9075e356813305c507560ea81e703ad42ee2c290bb0c69435617684870232052a869c5c500a60eba3f4c9010fd1434632b868aa19f1ccc3d850cd8396032a865c7c90ef143260bd90c79146242c40050c58ea618d2861c02501ea02ea860c7770c8142fe2c68587077142f62c290bb91b223fc46250b98c1e0a3c31950b78662080285ac105018d42ce1c890b18c6a42ae43388dd91e22372415d0ab10551f763ee88eb0d8942be37c8171061d42b62c5832d05c921e643c90ab91fe218a854c6650885429e0d580bca14b169401784870729428e33e86770f611c5623f811b02951c3638687150f6142860b086e3213f05fc384909d900e230447d509b8caa1a2a84cc1eb03d20aac3d28310a12f195c155509582be1b9417f8709108a242c479415b8e62142a0aac5ad045502360ad801502a9022e04680110115424e388871f8e3e1ec2846c38721194246030824e8d1f048c0a846898d121e5c347508f8c1a18d2846c627015e0fb2092cfe904ba3ea2091c12502460802843c25d0451207e843881ea1171984209508986ea198415542a986ea0aa23c1c55b0cc2105a3c0c7810f261e0a824c16f040121d62ad8412905316b42db90488fcb1f94414486f916a21d23eac8ff10f1001e3ea886e8003001c00085c3046d421e47f88ce89670e0c25948d191fe20aa44ec7dd1139002600480010b820eb23ecc7d911a120f63ee883c90e31f64438483b870612a41cc439b870616e41cd48219042240441d508590f223fc46c508392022082840c5ad0b7216cc82344b38b6a12ca440c3830b560e6a259c4b307390a961ba82a48fc31f84440507f895241f61c1839ca0f723fc40f47fb87060e6a322c8bd11ca1fea0b7c16b02de0082320c6450b1219020b4c16d02d2008283cc7310326142a83bc68b0b4e1a32481c84d1216240a83ac12705c51b7e03f808100411b6636f858b0db13f3614a828b1f993cf679e80f31dd541ce339866f202541c60c7819307dd41be0f581f303a541b62408475201541ae3cd879303220cf2834c66f0ce640c2216d06920d6306c21689caa0d7109c20e8c40a0d3319c4ef84291839419e3cd879920cb01740308200a0c700f41cf50618072056282fc21706f1) (ReplayFast.packedGroup 6 0x18741414b9f88321f2491c8219173e156c32a80e10d161a340888113082a21d431b85f9017e01fc1c283bb21ce41e423286de97770a0c05380a302212ec61b29132973f10648d1923904321f248e48b9f056248ea5cfcbbb173e106c5d8523b970a2d1c20d8b62a47310648d18c6913c210a460f52378832468c634923598da109c60f5233832244fa304c1870a364452303c6070b0e1822918c3bb082d430e8618566a45f16bc36b522d809608e290bc661242d48ae039817ea45318941424849900e2122913c0330109489602a8084910f221c45e5223831a05340e75221824e0b7a90fc2fd243b212c3c8521b88e212d23c6c16100e60e8c069817f1002220c451878d07fd43563db90d4a43343bc155521781d20aaa8e0c6e705f944a689481b0910b47044425215902206d2909c7930f2e1434908c1f310e9483e3ca8797241148362cf8390818700e4061520b83e61432462c7d91189481e11d82a7054a1e9490351d3a3a60f82904c23b0556481e0fc8310a40b210c17950fb81d243ea901c39101761fe443652018fb221928ffc0690466176c13851fd807a0e0a8fdc12302ad47661b891d8a3f300cc02a8020a3ef07cc08951f58b12164c36d51f38b120a0a8f8c03523df16cc11851ed902221728d1c7cb234547ae45188b70acd47a602c8020a3cf06340c786dea3cb0304878432b830a0caa8f1c18d031e0082195c353065547860af817e8f1b1e342605133832244ca8bcc56722f206028efc7950f3a1dfa46fc7f911bd477637887b0a3b7193c1fe51d98e6e0cf48ebc6a70f61475601f8230a3a71f8440c51d1805a02f28e7c18506571ca419551cd8c3a0a028e4c65701be1a348e48112a397085c3e28566a393099c84b51c784760c440fc9096a38b214c46551c39192470645284c0a37f085403991bd8ace45e40bf51bb854a0aac32d8284a37301a408951b786f244840bf51b582d20c428d9c0d907fd46c639e850ea35f0e8c3738167098146b606e8112a357087407081128e57062c395832aa353016412650d5a1aa15928d3c5cd049946962d88396a347086c29e8572a34316cc115519f832614328cec5d70775466e0c3851d0e4e13e28ccc809115d465e42e88bf0acd465606f82a8a32700d4117519181be44128c7d0e30ac946362d48604a0bf1f1482f518b8062462605280ca91cf217c47351398ac6218a895c03521f944a64068802a243201c42e43d387460f4a043c055010d441632b82a8a1f7198415450db8b560e5a86bc89d10d143563af88e1117143164358818906320c440d50c38fbe22da02ac05500ae08020f2c1e5119542ce32a8414a13316948b649118caa1a32487c0350451243632b82a686532134194490b82661ab4172476191c21d82484c80502fd0a8e1ba82a2920f44a4126490586f642ca480c373227123fe2d090c491ef00a4895472f8e5e436a478c37b224123ae1bd90fa91cb185488248c1851e430a45ac1ed2131228601790d490c31f1c86b4277844609da1f1c37f07c515962a6856487530df41d443af86fa0eba11cc221047108de110823687bf0dfc1ef42d9844a0b621c8c37b07210e361bd838c872b0dec1ca4455870211521d5c37d07550eb61be83ac88a30e04228445987021162229c38108a513e62a784f887fb154c1fe481590c2205242fc86110bd2146430885090972184425480990c220220f2c8c103c9222646088a0902323044084853918222223fec8c10ff9201e4608806801f214c007483790a620da3fcc8530ff11fc642987f08fb722d43ed4893916a224a3fbc8b50fed238e47288e2910f2394443489f91ee227a421c8f71085229647b88a490ef23dc43b48e1920e2412427c907109d21064838840918f242c46347df92161f7a455c90b1155228e48588a29107242c441484d92162132422c90b1089233647088ea9167238445948b191e222c2447c8f1111d21f6478887c906b23c441a47f591e21fd2446c901111920ce4808832903b23fc40e456391fe158a44bc8ff112d1e4648887909197243c3c848c9921a1e42463c9090f2116164648584918b231c2c2481d918a161240dc8cd0b092066465858483cb206c0f24815903a07923f1c81903c91f7e40a81e4801f1f8c00747db8fbe003a3ebc7db001d1f4e3eb800e8ac71f4c00744af808212bc83e44f78a9e13da25ec551097912fe2a884be8983154426043fb8aa60fea1ffc55307fd0f761bf83dc87c30dfc1f043db86fe0f6a22bc38108ad15862a68562873f15342b0438387060e7a7d5c2171f55458e12f9162a2bf09848af439d87060e720adc55702b5453612f914ca0c70e0c831513f86e244fa8a5c389229543ce1c390f2a2031ab488050e7870e439a852c37b214942fe02d90bea1d70e1c87550d386fa434a872c55721c9425e1ba9096a30f00f43fd507f8b5641fa83cc53720f120a62dc8828a10f00fc843483b808220ea153c375054d0ab61ba82ac882f156c20b45078aae141a1ccc38307310e5e1c1839687e30e1c1f843eb870e0faa1f4c38707d110462ad8410881f156c20744158ab61052186c37306190c461b9831086270dcc1894469871211a21a0c37106810cee1b8833a88e30e24238446b871211aa1ddc385077513462ac84d0861f0dcc18743bd870a0ef21dcc38507710ed61c283b4876f)) (q (ReplayFast.packedGroup 6 0xf4433485eea53b10e41dc5083a1061f4a939c7ff0291446637e84e0906b1be492a4823846e0b3c41a88229d5b00e40ac8e93803a032a6dfc37919fb33f4382436b86e20daa6c8c8f30e1135be00e80c69ad31c7488c4d3982421a6c22b4d338c36190a691c2bd046d341e38e86da99fb217c47e404f8442025c027800e99e7019c0104cb987261f9443645a190d64292143c5a11b220924110837106e60dd495892b519e60b7c1709273003a1a442c9828719724acc6b78e931b860dec23e860f1c1209a41358cf71a463ab265cc37106e60b842c592b11972446c67e4cb986e20dcc16f82e10b16164c1ba801d050e1a449398cf30b4232e488d8d129973121c88d837b049208846858d0704d209ac3078cb91a5a348e47b85c3218933ce95a8d3925624b946918d691a66121c702837b04920dc41b982e124e6164c129826904d64a746798ea725ce36fa691c37b1b2209245438d751a46341c23d8d0b24e6094c134826b197234b4973c04b11ee170c14d886320f608da8f7c53f14bd16868f785a50b424b966898d751c8547be1b883732566168c8f78d399a7235d475952e38032031a970c01d01894b7e1ca90ab0c654b763bb8642a5b70dcc96bc723063d4b2e1e690a8a56b0dc41b991eea5670b4495952b186e20dcc910529d86e20dd49585199a33205fa47fc60f11fd49c627383e0a2df0f442e0804d0bde01e421283ac99b717042f74a818d16180a124ca8106e60dd466d8248a2c31c6430150ff894a055a854c029072643fc03c4cdb84c244d2124d2a7150242a48b7824904ba379c124825d04a649c494e837306ea336c96592d700524ad46f69161009a01e407580c7003209442c38230a5b3161c88d52b580524a749388cdb04920974129803b22c337b4685804d256909261b98375049200448b052d7a4e2333a96ac99725a70ae4575516186e60dd48b0824a99b70f041e78cdaa59749c49658029005e32fc8438ccea59f094495dc011046142a63cd83730f520dd485485870b6e092c12e8725257542a685492cea5a3163c32152cf86e60dd4124801104594b3601492cb8fe221b41c852c98c1e18ca945c37106e60dd4140928b04fd45be964837306ea09748b752c99bfe0dcc1ba859f22de09746f3527184be49c2963c2b915654b162c7863aa58715a422252c1a13a05ea95fc6650bdd4af62d787710da94aee1b9831b1bfd4ae61298316a56f013403d52b581e601e23f9c0f30ac61fcc05b513d8d4204a424f913c86330dcc18c52b386e20dcc72491ef1b994ac60518286a55f024c05d52ad8c4e02bc14352ab8cd617ba954c8a711954a9e2dc929ea54b183c40e52a380221fea950c01520f94a7e02187faa15309746ff43f387e603ac854529d86e60dd4946c5d700ca0942945c58f00320942944c61b21cd47b68f681b4875317041d4527989f6439a8e6c4c320ff016c1dd50638b6a0e5a1b5c77703960daa6cac5b5095a418a6c8c37106e6360609986ad05cd35f62d592829a7f010483f4d038876044a661c37106ea4a225e2c04307312a1e1b8837523992a063d6879b150e34fc5408d95198636045e282931a063644343866b1629340e93c826b1af9330e5438a812516330c3d183710f36446c1b385b703961de2661ca811b2a49e43d681fd0f3607b468182951afa09a41358cc30216364434380f30cd626a2945c37106d136662cd8d798cd618ca540c37115020da45408d751a0634fc1b881ed03ea36040e681a925162f161b883731af12a0669f837106e62f146c08a811af30bbc1748d991af247be35182e095032a045e2cd7506e207b40fa877725192a066ba837103da07d46c08bc5039a2a041a38a609aeb16cc88d4bc586e20d241ad8b04950f00fc54391ef1b292a1e6ba92991b320dcc1b892211af21e8c3cd862b253a36043bd82eb0eaa2a1c1a48bc4a53b35d494dc37106cd35d694c837306e248846bc803f0f461e6c1ba82310b1216cc1408d951aea4a6c0e4877906d14a6e3158d990f460dc43cd8d810ef60bac3aa832517894a6601f8f32a52f024c05e52958e821b72949c6a1252316a436d5061838e4182947c7710db14a360e78366a5172a041a58a86a513028c13f42d585aa2072943c6fd06354a161e085c1226145062619140a4f704a40ab4319a4f60c62941c0370ff54a063b98368a4ff45cc260527d8d42452a93dc79b06e61ea418b8724a4f30dcc18b8d7ca4ef00d493ac5b7045d49ce1b8837305c20b7c2c58015045d49c61b9837500b20922859c43b21652156422885488cf16441dc846709a1475e3e686010d0d1aae35591d6a4df1ca43af526d8fa2087421e8572a4d71b2c369912ea3b703648ed52698f2a1e9434352678dc605842605265809600a403d90ff071d498e0ce873d0a15498606d80dd0041497e373816705fd49760b086e3097d496e2b392591096230a870c0a321c149660af86e505fd045608a8c66a4af14542918a70a4ab05c42685253842205fa928c6e30e09493e0af8161164549360af9244826304c40968200a497116c27152498066054a600c15f02c23002923c01300320222922c7bd237b08448de52438022006406552418bfa1a2291fc20f247b0d64887523b86e2064410052398a6215ca91bc191067d478603991e0973f2e7c91b51c182ce47028e4c0a32267) (ReplayFast.packedGroup 6 0x155434a85a5072a21a4466886d0ffe1f8e2ab84f78e2a1b140cf84ba88db3ac41a9869501de16941ca8869119a359c27b86fd0fc61b1423693651d391f8e27b8d671d620d4c07786bb0fc63a7427390b11ce91f8e758916b0392387c1758ddb024e00fc87f44f79d620d4c34a80ef0b4a0e5443488cd0d8211b46b387411d3a15542ab84a50a8111b62738753145e39d21a9c0ef1d6216941ca8869119a218c41c886d01ae15642a585571d1a0e248808ddb009e4d8c6b3404f8d2e1ffc2d2837b05da228408c86c50d8608140c3869905b20b5c28e84f706a6057c45688af108e214440a9259009e473a077ceb10b4a0e5443488cd10da1ffc431883906f6035c2ac855701de3a341c491011bb6089434b846d1d3a4d8c6b382ed11420464361820503460b5c06a85230d8903562aa85590a96155c2ad8c9118f6059c92e80d50a5722943f1446d9d6221a4466886d0ffe16942368741091e15642ab83892202376c2aa931d0a8a359c0cf88a088db3ac42ac8557071244046ed86970aaa1b14360846d09bd03be75885a5072a21a44668863112e1a5422884570236359c0778e9d0a561b0437e9365894a4522295ce9d1ace035c2aa85570a561294644452b82c208443db917b0ac103be06b8eb10b4a0e54434869510c6225c22884570236359c08f811700160584459886d0ff2152c9b28069006605440be819f100214ac29487510eae08448de8e1f0fbe071469880ef01714d962d283950d2a21a446685550ab24d949b3d3170d854d9667885a5072a218c44b869508ae046c08b80d708a2058443488b326ca359c06b85550ab2155c2ad93670a5230bc0cf83c302a2397c9b4c011076d4d9e108817b100a216491f5365919a16942aa8559262e1b02478c60d1136227443e886907c2000c4785363892a4c729b0c5590ab645741db8d93008a0884007535f80b6441a4b4c48708f625a46b3535d8f421e642aa85570a82150c0e5877aa54312442ab855908d645142c592a0a6b71c748a453598ab2156c98452d18b0e4b429abc5b1230d2a0e5ee8a830a2e2f6a52ac4a314a912be2d884aea6ab02cc9a8c55503de07dc2ab8543261a0732994c4a1072d23fe14788fea4e749cc43650df8032241a52ac5550aae1502313c5570ab602bc31383f094931a8c1724a2fa6223aaa25dc7410a8d12e625d84b907f20fdc0f24969a63a3a32236c5590aae440424d8ddb05da359a06bc0d70e8225a42aa85570a82151c0cf8473094a128424784a31ace39047468eb1005e429408d911681af11b452a89690f421e6452480d7073f128c3bd40d78aaa290c4b4846d149214fc4ff820b0aae29040c3847314aa035c755851106861dd475884a509420e7c6b38e41116e22e4017935111e2213440682ed10c606dc6ed90df11a228bc13c832d1b7911b699485590aae290451e844b1d1a4514236931d0d42376c6b38eb105da289a9a9c5570ab60fac1f480130b1241f206bc7ab0f32155420c868501ae290c2108a4481af156c51d40d581aa035c2b1533391ea1c2252ad33312d2155c9a98a550ee23ac441d84a51c824c74526847b1d194d4e9998969094a4ca498e8a3d08963a32999ca491ace25a43b887771d62387c177933326a247f4720848714794d462398eb112d24d442508e40a6a315642ab802f0b4a429443688690ffe23340a486c5022e046c34884711d194cce70f8d6703de07dc69881cd035227fa4b4c96926654d3e0f781f7269b4c4c9a5cd75039d4d262db911aa67b0cb41b449699c063a743d081ff0f3207bc0fb933d1ace4d243bc91a11aea09a469881cf021633c40d580f312d14d2699e8d671d3a07bc0fb85b7223634c40e781ab13fd4d1e2ac855726354d162ac85570ab60ed41db858f00320fc29a1c32d06cd4d0628b8a40a67f0c4c18d533d8f421e6499dd31326734a643bc53378aaa156427153339d3a15549998a43266b145452453338aae2902858c5570ab643cc1f4908d07d64c44698860b0b1e36f400c8eab220e0a3c72f837d0b4642c489153318ab2155c62a851518b94cbe9898778a22f445c0a3532d8d0e07fc0f785b12506461c085532b8f561e6434353298ab228fa993c3b7076a00442c387faa64b04a423853238ab2155c08b811b0232349c68486ad08e1137e37e84dea63b15642ab931ca60f4c1c69853218d42451298fc1cd0a854c76094846aa6370e2488053158b66464a983d3072617094c8d04d238bde348c03c5307a6164c542cf839110ca1f6498393198aaa156498bc6fd09c5346e68d915d1a094c560178d01262716cc8ea53118aae156c987c61b07d14c362aa85570eee1502985c5590ab60f3c1e08cbd1a364c2602d83b6a60f167c2ac855b250a346c8ae8d050b8617c41e783b700b632f2982cb530a2a2d42981c4c107921c2296fc60d0b464b7a34cc6990e520b628cec0652339433e3e490cea60315c40848446a5db096c955521f80a608da326c23704721934372921ea4e3025493850bda17a4bb297fc7310a0d4bf62738c4aa5f7187432152f98c3a18fa97bc6f50b2d4bd631383eea5d315a421f43f38c1a4ba497983f30c654bce04a80baa5df139497787cd0f614bc60c9850ea5df139437684dca5db19a431952eb8ea6149a974c0950c1a0f7a13cc60f051e09e2973c301049d4b962e1922ca567))) (q (q (ReplayFast.packedGroup 6 0x218c3ea8095016607bc0fb81cf00a20f843068d6d0c2618442c183dd06fe15642ab83c107f2059461583c109021674016839510c60e9c08e856282cb35cc6b18d510902155c22484b5189504760b283f709021674016839510ca1f6443488b30ab2152c2ab8d5f071244046a2811d034e1b8c9859130834f12fc45488a5102a23240d3855f0a5101461fb84810b3a00b41ca8869119a218c003837f0ab2152c2ab84e709da357c1c491011a8a089434b83df0dfe1c0440e861107ae232c4538581097a12fc1e08051075916062aa85590ab631e428b8aa687ef15642ad85c30b8235048ae8d5487bf1a5c36087410eae0dbc6a5411f8ab2155c2ad92a11abe139c08f8d5518aa30fc1d18c18823f15642ad932681db18346b6400d801a12a4077400d94e206bc04c87a10f324d8c006837b0b3e00b408f80ed1cda39f423a8695072a218c0f2881d26261de473c875312b907962ac855b0b8617046c4915d1ca103b601680990b3e0dec9b185590a96156c04a887f1d2e1d4424083cf11ee03b4431886d10ca001c83d87d50fe21fe43ec83e107be03c4276825b07ee395c8ae8d8d0b86012c972823724ca17c42f786e50c96057c38081e487ef170402683f70b020eba43fc02d08ea49c443c83948ea302642cf93630aaa156474b8ce709024d641ca8e5710ca1f64271887f0dfa363412b9284823f047c9b18e6d0c1a4c4c74845818be201ec37f870125524972076c3cf0b3e011c07690a904b237e48438d8c81e300b40d380f10171047e0d7811f1cfa29c400680990b021d423c8c8090f2121fe3cc85550ab21e9c2718e030e491d46016859f08ea0e5443488cd0aaa156498b86c10ea64c4c73c411f835e183408f93131d6d047e2c081af14e2003423a802d0132167c1ca8863112e139c22b811f08a2059408b87d5012a0f7443488b3119a21b43fc854b10fe00cc98c86c10ea205440cf80b90a52108c0698215218521fe0d78a71001a0264273860d0aae21fc1e78c1890ff4c4c67a47e180e202e2006c5550ab238bc98b800c8e8b15642ad85c30b8213be6c2915d1c51003672693631c6e026404a859d08ee139c34a837f0a96387c2288457001a0594277927110fe1f8446688190d8216f42df85c10e8a1d448e14e1f913621f41f084ef8c1a4c4c72341e589de13b40f24e038066098c6edc059011136f62ac855b1b3a45747334d958ab2155c9924d31a6c63a22538c1af01de02647528a71095238ec2ce8473072a21943ec8577266e1bf46988ced079e096c2f84d319c7600cc2bb85550ab634c4740843f0cca17b412982289a6315542ad83cb0bd6304c2108c1a96fb15542ad90a90bde2aae0758665088929c601684a91c750e0e02083828aef15642ad85c30b82146e6c7915d1cb506be0d780ee893b15542ab851b0a42317a0d7c0b3013207bc0fb84730956358c6ac81cf012a2aac6b6857714e212746a8859f005a0e54431886d0ff202f40d78d311a9529c66b180b303de07dc0e78d5f09ce15542ab8a7116fa06bc92b8d4b0ee62e022bbc4ab1ac635645558d6d1b2a218c6b180b303de07dc0e78aab1ada36f43b985af08e60db42498d5f0aee35141968d398516350a2bbc4e71a72226c43e92710aee08c40118043072a35426cacd951b7b0a446a54d95816607bc0fb81cf1ab234c46b14d6789ce34e2698c773112e1f54239836d0926357c27392711a7218546a2832d1a852aae2ac85571556357c350847119e300547994aab8c1a0dfc23992710faa218c8918d51155316d494f4a938d4628be09382e492d309a48c9491f8b6e00d41184099813215542ac84e30e3a380a455c4e7115522b62ab855b21e522ae2ab8c1890a31c0c47a88c8896736542aa81ef03ee155c259931e8faf1dd42a04497820a110206bc4a126b9026604c8e4101ae1f5c74e80ef09223a3427c8e830aae156c8798e7509ce125a3ebc03d09420e0c9ae44f98f561e642aa855b08824cb421f44978aae156c61f855518be106c60c40d78132390406b93591cbe34c42aa855903de07dc2ab855b09ba128424884a91d3a3a346b381cf0356125c73a84e715522abc1d18a92892f155c2ad83e90b124a0a06bc0991c82035c73a935309423a7469881ef03ee12a46b381cf035615642ad8a99153a4d1454883a31cbd035e6988cf1004a026472083531d62035c0f781f70aae0dfc04a84971d3a03bc24884a91d1a359c0e7869509ce046c0d5891f1526115c037889d0fad125e04c8e410aaa156425084dc88db15642ab849708d711ac8a2801b0b22441a1a9c47301df15542ac84dc81333ac404c847312d1026604c802d005234c46788e0304d2447204cceb10b4a0e2c06b839510d22334077835308921a5423681370236214436086c3027a0bbc27c87b9013113e675885551d3a12d428a875315564d3c7554099872a218c44b845510da0dec2888e1f0e4e1d0406b81610ff215542a585570a8e072c69884f90422158404c88b9031213cc47080bd1cea1d7c14786271b7913e62aa855b1882306c1d18e5f268a4d8404a8e74813308442b088bb116e201445587df02fe13e404c80ed0171214606b8eb106a61a542d2839510c6225c236811b08aa04dc224838b0aaa1bf43719149096a144442886bb027a22b410887bd0ac222be8aa8708915b31ac29f8aa090a3) (ReplayFast.packedGroup 6 0x155c8798d590c1a0dfc1fb866b12aa23142f545858b0a206446e886b0c621ae41c647d78ab2155c34a86971abe4c6c6a247918aaa155c25285428ea3047425781c70aaa155c2a184a5023919363bd85468c6b1eac3cc85550ab61a1c21f44af823a003468084a5253212bc31a81c9011918d63d087990aaa155c3bd85408abf183440e44afa60e12bc68b44ad8446166c952411d8f421e64256811d26720474256800d0abe18d46958d370ea64a6469e464b895603ba31ac03f1e6618d43258eb71d4a1d64712464b8c961d4c3ab8d370c6a388a325cd2b1d421d5470d8635838a0dba308c2e30681157e08e84ad0abd160e0bd8581a2420de22afc7ab0f321a1c04c855f0b0219ac70345819bfa15542ab91248abf00fc79987ab03fe421c8ea8229055616642c4858b0b72094c1348d950abe3a847528d8f1c7633b4744866b00960f3c23d8b8b177a0acc854455f83fe1eac15585550aae156c1f485810abe39e42738e908b032e0465082b5176d0476256800d01321e843cc85590aae156c68083f71ada358c2cd85811ae61de43a990f31ab20dfc306895d12be31942738d5f2202351434b858511ba04722c0c00d269234022afc66b224912b600693131aea34021efc8c50bd901462499320801b0034988800d0c4e02642c0859b00a20fdc6a182230c1e12b41ef8473091e128c2508d5f1ae635441c0864a87bf189c6a1859b26a6354401680f107be0e42256c051001a189c6a185810132358c2af84ad1ae6160c30844ad81321604028800d0c4e350c2af8d63095a18469a98d50895b16dc307828f07ee166c01680f1095a1aca2afcd630c1e0a3c1fb859b08e6157c6b98493094e357c6a883812246219c46e8d788abf183c14782230b061d4c6a884911abe0e04308449989324c82256c9050d224a52028c581001a12b402843df8c1e0a3c049802d07bd09e6900913080a3157c04c859b0c4e4c640288db71b5a0dec9b18db308ea448c4348865119a1f6431a869504f118d631380991b8a460c1299285268a36ba191cdaf22ba35da13cc7530d81014614782230abe02642cd862726c618d43a883231c6e0e0413c88d900a10c8e04c855f26c618d43a8859b0c9a1acc34892991d2e11d434d882b1bc20c8c51747518132170c2e092991b791ace016837b0c1e0a3c1118585103a42ec3fa8863252e1494891464da5323a9231ac60f0446166c31a837b0b0615dc744847b0c971a5486291228c6b183c14782230b3638dc3a28e3b07021d4c308c6952175160e1bd848111fe42ac8914581801a35b42ab855b07d216248ea455f89524d4a276c01d02b112f62ac855b0b8617040d740f181e20f046aa42798c1e234440e82790d361a541918dcf15263932259c43f1ab501467238dad0c1e35e2006c00d00a212b625280ee88db1ddc2a3444d887e39a21fcc59f01e60f3c90143e1833e150a1efc5550aae21b443387f911ba02f431a819f0e8215121d6c3cf11d508e62e1804b04b208da0b2c59f02c906be731915d1b2d069e30e828482cb0e4408fc3cf07820f2c729935919c501460068d5900a2047c0b28d51005a02642cf83c10722219c46e886d0ff2025405985550aae156c0d385430a824d440cf87411ada02e43068aab0c61069e0b28d51005a02642cf83c1072221943ec8869119a21b43fc809507ee15542ab855b08e6128c2478d731abe1a5498c85eb0d8219943a084450a8e03ac0cf80b882cb13e408f41638aaa155c25687d70965047e04c8d5b07ea0f142ad8c1280a301449538d5081db15642ad92a3076d01460068d5900a2156c2ac8d5522ba3504110837f01320fdc2cf802d01e2058c1c8886b26aa35b4306811f10321d0434891451abe1134076416381323554078802d0b3e156c2ac915d1a820fdc239839510ca1f6412b93591982012c8548b7d01ea356a08fc86711ba167c306811d8cd618c2076cd591aaa026407680f18ab2156c1e783b700b63302076c55b0ab235548ae8d4104420fdc016859f072a21ac1bf88190d22219c46e88650fb219ac31885eb0d661bf488f8d7280a3355404a8511016602642aa81ef03ee155c2ad80ed033e07341a180f11aa2167c016805108e614fc1ca8c5f187e3194431886d0faa1fe41f080b90c1a184c211821521a901466aa81ef03ee02cc07681cd01e2354404c805126b23302028c02d0b3e156c2ac8d5522ba3504110809506fe0fdc2a5825900960f3c02883911ae6218c432932120f61f542b187d91abe08e41f08163024217c42f786130f761932078c55b0ab245746a08221012a0dfc04c83f70aaa155c2368d5f0942150498687751ada35cc2cd860d0d2a474a076c0990ab615646aa915d1a8202541fb85550a96155c9ac8cc1004a03c46a883cf00a2167c1c88d7310c6128c3ea854507c21dc407640f18aaa155c250854280a316740258259004a02541e7839110c621b4432907b0faa1fc43ec8239046e0f841ee80790be217bc37280d90c96184c07a8701238a0ffa006c0b3013215640f781f70a96156c0d7800d1ac635640e78d7306fe02542ce811f1aa200b4240839510c621b4432907b0faa1fc43fc87d907ee01441f085830c22184c08e8d5522ba4d646a08cc100960f3c07882590ac644c403d823902c61bfc380879102f504766b98d631aa212042ce802d072a)) (q (ReplayFast.packedGroup 6 0x363c2518d9d0d2a04746c4837d009218344a4881c823b010c1be80490c4e4c446bb84ad1b2d03b61a9804301aa36141e085db0122167c1c9886d0ff202e46c685570ab622ac6c4862707d64c448798d77011e365c682828f214d03562ed84f90172363406a84a71b3a1a542ce84a11b1e010c1be80490aae156c6c580ed1b12189c4568d771a0a088c1f493110c16365c14790bc81db155c2ad83f509ce30fa06ac3530086156c06a8d8b078a4d4c6c483f5184503562ed84f881730d4c02185db254236142cf809107824a846c285590aae0e248808d7b0aaa02e42498d9d05da1a5c98b916c81734a846c285590aae0e248808d7b0aaa136c99091450dfa367434882ed22d9025e1348088812300bc06b404f8b6e341a021c04f0b3e0794021859920fa013c2ce8dbd0b3e0bea027c04f0b72229c076895e80db129c077404f81de02445178493012228bc2ad8559012e45740f2837b01de11cc03688c511ee21a4466886d10c60f3c2ed80d7004e013c2478d8e812315642aa809107ee138a048c449012e0e140f2837b01de11cc03688c511ee21a4466886d0ffe176c06b8027026e15542ab8dbd096a024427b806d118a176c06b811d012e156c2ac915d03ca0dec077847311ee21b43fc8027027a02e406a81ae817335d4988887f1b12025407980b8823b07941bd80ef08e601b446288f710da1ffc1e785db01ae04740138fad028e0bbc0cf813901aa06bc0bac77706dd03560f2837b01de11cc03688c511ee21943ec83cf00924bb204bc1e506f603bc239806d118a23dc43488cd10da218c1e785db01ae047401384bd1b7a013c72d848f145e035404b8d8706f603bc239806d118a23dc43287d9079e0124453825d060211ac18e40d586f623dc431889710720f3c1768fad02ea0622027cdbd0ffe20e40f2837b08e6047409b85590a96155c28884b5071211248808091012e089417688a122da3eb436282d703460694027852301a912f66c381e506f603bc239806d118a23dc43180490b6e124c51784a307ee396c453825d045e004c25e831d0602025a25ec8970aae156c112869b1ace2074728860b07e111ae37e825b22610fde38e88a6864715642ab846a835f15642ad81ae85f7129c0f242078aaa15649b341e58ab2156c27741898d360b5c22a925f0dce49fa08ec11b0232047451786ad012d04e62ac855b154d01b69ac806c823b15642ab8117023611c451740c3838a030a048c5590aae1a5434b8a2f2202025a036cd8700da161c12f919280db01b404b8091114d034623e839480db4d7c6c3805903f61e9c168806d061e097c127406da6be2b5a024c5db0b76170c2e08049118a4d7c03680d681234d7c555406d8b86170402488c505f616ec6c3825f232601f42c58dbd05de0bb4453806d012d01f612f927680db1eac0ff8d871c2a0c0417182e100360cb415482508093176c06b85c10b8601f46de88ff0e8a0f3c01482fb0b7e15d42bd85550a96155c24382ed0726218c4368869112e1ffc3f888cd012e4d1c517806d023611540a38457033e061c02485df0d821d0428e85470aed01b62e185c100fa36f417d82ed012e4d1c51788ff0e8a0f3c0148575090e0e4c43188970af604e422b81770b82170c47f874500fa36f417d8487027202440ba854b0b7e15ec1e780290aea0e4c431889705da025c9a38a2f08aa13044548815114a21943ec85bd0afa15fc0c484f309ea158c0f288c9262201b438084bd0cce17d204bc5590ab62a4a048c3cf005215d41c988630b82170c2be857f008e158c0688091215221fc129911c80fb29c42e085c311fe1d141e780290b7e15d42bd857d0afe15642a5855b023a0fdc03e84730946124c1c98577145e218c08d889708aa115c27384eb03ca189c103817702ea13044548815008e158c04b8322840f170c2e0807d092628bc25185770af611cc538811d07ee046c47f8745079e00a42ba839310c6225c22b84eb08aa21b43f887ff0e3a16fc2aa854b028e145c02485df14b101f69ad8a70809301f403d82070092011c295c52b098123fe2e085c3114e16ec47f85c10b86257a17dc5c30b8229c417d87450b7623fc4afcd8704ba3c6217dc5c10b86257c17d8473090e11f46de9321145d0bee53885c10b860bec6de8b818e3a4cda17dc5c10b8629c42dd85590ab60bec1e783b5118a2b5e6c3826915ab00d46ed42fb92be00bc2e085c314e216fc2de85750af616ec2ac855b22da1c042ef82fb076a361a17dc02f072621a446686c522da15642a5855b22ba097456b88c9108e2df46e882fb06022b525bec02f0726218c41c811905ae49647d64ad784ba155c3938ad69557361c131805925cd2a9e70a915d1b052a4e6e8915d1af529c62e185c1114d28be2ac855b1b1a457472b495f8bb6035a47fc5590ab60ed2462c5590ab6337c8ae8cc4914f15642ad8df122ba35fa43fc5590ab6346a415d07b0fcd1fd62c9858b0c851f5e02585f1103e08da2c2c0a30505047638e811c895f11d497e411d8aaa156425584da81e34c1c68b40d7895e4d243a884af01ae35d46b640d78ea2026431580d71aa203c42c240d7895e035c08e45858ea2156c25785571ae643cc6ac860d06fe1f5c04c859d07ee1fd4415866b12aa1612415c62b26551fd63a884af1ae618ac3eb80990b3a1eac3cc86870ab6) (q (ReplayFast.packedGroup 6 0xb1c15a8ead092e3c947a88e1b1d893ab67cb8fd31c363b7a710ce21025d3aae1e08b389d43028c0634e9d838e3ab272fc3d1168938862db8e5f1c413a3606f810b06be08645304e8383ce07cc0854e818b1616243cf87ab1cea028c14180cb018e0a840c881071d0139a6734835196b20d445974e5f8f3e1e5c3bd8e5e9d030cf491d83031cff04ac1714e75867e48dc0cc80ca9cd32c5c1a58b049cbf2d64729c359161138861348e1f8b7216640924e1b80520f3c415c04b047220ac03c4db784320732097c12f0ce62b9415f8b54825f04bc3358db705262d526dbc12f0cd636bc14a828d15ca095c12d8db71f4a3b3c7918f95006a028c85a4db79aee44747954daf8cd62d526c6c40121d504be3cf87970b6e1dec70d812f05af0b146de412f9b2a16dc2dc8599205a407c81a8f791b5e00bc243839310c6219483d87d91b1a04bc7d485c31b6e0ad42f7412f8b72407c6ca8f79005e16642db9035090e0e4c43488cd10c620e47108647046604bc6aa8fdd0d2e0bb408c82d69c371e7c3cb85b70ef6365470d8e1f04ae394c6c3812f1f723d8c1778b149ca7386c3cf87970b6e1dec728c2cb1c3d39060b091bc9c3f2b1c1ac8ab49b172b1c1a58ab90322362a70dd02d0b72407c6d78d8d157536be1e783c11b5e3bea701c6730b1216646c180011dae0a642c24d678ce616342c485990b0e1e947d08ecf1f2a0f2c07c83ad0052028c24b886310da219414180070fe21f64330916f00f217d47d180450dfa0ef4010831b09960b6c1894b7d80b60ee2000c5c300011ca635f8b1480030f2c2f788cf11aa41ec435800107211c0641c82d885af426416c82d70d8a1c043728b7d0e524872097c58b0b121e7c6bb8d67067e0c0409782e29b1b096c6c64dd19e8a3c8c6c18ebc9b7b0d741aa8bf8824b094c80f81251b063bea6c4c79f0f2e16dc3bd8d889b07170c6c14d899b122e2a6dbc2390b7e3bec0298dafa04e365e20290be9aef16242c38d769b2b00fc1144d9381be363e10c810a9b1b243c77d4d8b958e0d7c52d4d8986b22c526c3cb8b06962cd26c2c2530b323ec42e185b904d240fc7898d8380520f3c1d68d238096218c436886520f61fc43ec8d229af7166481685b904ba09a480d8fa51dee170c1e788eb1af3480468d4d77853e093400c82829acf1e7c19d833d053e356605582829aab162c2c3830125ce006c1734d439a860a4c1448fd69a8740b41468fc887f300b41fc4d41842245e2482c5a31209034601780d09a57166c9594d1b8b364bb2683c20d23c1341621491be8af704bc2bd44f3841613ca0c4c59f031133161b890ce977b00b41ca4bb78b46423a56cc7bd212909de14782768bbf05b42ef44f58df213d256bc49522812aae10d9238954f0dec89148f786f623da472c22311c91d4609b87509527127c93e4a7181c242ca52ec55720f102460488d9294b3005c8ab43ad8b3e0eb213bc0930c1e09da517c4fb07dd056601f81c902b1257e01981569293016c89d48ff8b8e17243d848a78a6a229a462c6e505f922c62d682709157028c04f82a8914f116c43fc1930a15205603b925288cf07c40f481ce82d7006c0b584668fc709bc04547458b9e0ee2359c05f0401199e3338429084e277a333c9dd0856319a2efc241062116f610c80dd040116ee24084871f1915fe2ef857f0b7a0f242dd457f8bbe15fc77f83c51e09177e33385bd0bbe16ea333c57f1df9177e2de83d1206d16ee2dd903c8b7b0f342de45bf8b8608da2dec3cf078641322ddc3d1078e40e22bfc57f1e220f04785457f87960efc786457d84da44aa18cd183220616b418c457b83ee07d42bbc6ab05c915062ad80e1040113e6107817a89ef059c37382d3097e45cc8e044f589264952279c5170ac113be458889a89d7447413584df9aea1a2226dc6590b2d12f62b981e703d614343cf8874884b034c212864907fd129e056850107dd125e051828488d71e5c3cf877887ef087421e811085f70b1416689a683cb1ef492841af9cfa189c6e241a584ba46820d1c7bd042247ac92e4189878245d20a3c5590aae145c62a41398ab22a7206ac5590aae1a8423840b98aaa156c24b407d80da01f40488deb0b6e0974115407d81721c7403e8253064102e606a807d8172010c1e0859f0122176c0a38d0d01ae01f412e8353005e32f41c9886310da219400387f10fb204e20a3c043078201242cf85db001a00ac1a9839310ca1f6498c85f0827301242f885ef0f761bf409b86b10aaa07bc0fb804d256e45bc1d7817724a2452447d84a3117e073c2b38a5d027a2b6208ec8a311e503b621f8e7e817302e4048803b01da35d470340ed8b6e097411740b9970202e406ac09104b601f466840b980860f042cf80490bb6035c1a9802f072621943ec92aa8123176c06b80911b3a03b48a4871d1afd02460768353008603546c283c10bb602442cf839310d2233405c8d8d0aaa156434a811d0e82137c360411d809202e46c680d51b0a167c07686950aaa155c2ad85411b1e12bc6c48627262243cc6bb8d970d663412076c353008603546c283c10bb602442cf839310ca1f6443488cd10da1ffc05c8d8d009203b46c784a31b3a04746cb813905de360c8d0877704a64afc32041398d2a15543f1411d817236341a9804301aa36141e085db0122167c1c9886301da) (ReplayFast.packedGroup 6 0x3de42f38ab89ef30b2c5624f5d8b6e16b43d287970e4a19cc3cf8f0b0cc240247ae92c30ef13d7673f8ee1059a265c35d90169cff0b344d54611803a028430842a3853e1e7c3d587970f4a0da41b78191038639fc1514f579eae03cc7894eb197c217945834daf961a2dc435d8b6e82a30714970815087e704941f9826904ba1e947588daf1c423de4782cd8701be042c18d81e904324d0c1894daf87e609a412e82530b6e16e41a185890b0e1e7c3cb83151b5e03ac782866301c2042c10c836f1eba1de2782c6710ce60d0c06f810b0406086410e837910b2217440288bf0ace2c4c5398a1b164a04f40af84f89b5f16dc3cb86710ce616e43cf8f0b053219844aa8daf1dc21de41668997133225b40af820f06f2216442e8805117e05ec2b3814305f614e44d14eb1824a0fcc113825d1d623c147bb8f7985762bfc2f28af09ec70da41b780bf1ec53dde2c685890f56361c06f84970146032c7b1c1c3247605a418d4f0587e609a412e82530b6e3c146c182cd132e1aec4d54d838b6e16e42cc904b1f72360c78e4eb1824a0fcc134825d04a616dc2dc85890b0e1e7c3cb83151d62198c78580eb1e1a1de40e58f5da2d60aec52f8a0915d604f47658f831c363d8a786c58b0b121eb43cf836906de06440e18541017e0a0c73fce7f06813c2e15d82cd13293ac62db812507e6089c12e8eb11e0a361c05190cd0b6e11ac5ac4f058f3e1e5c7708eff8ef23bf60e580c89dc30b344d64eb18b3216e42db83f304a6097413486fd05321f5c33082270b1a162c2c487ad0f3e1eac3a0836906de07140e58191038636bc06f80bf022608046c6816f0a1a3ac4767c13108e13ac625a8b090d7e2d326d7c6731b5e1364223903f1f623c4c1668e1a9b5f0b344cb86bf13451f5e8258fb91e3a170c1e787d687e70d0c88e8229006a0fca4aad04b1f723d7478e825701e6386a1f9c6710ce6362c15d82cb1566037c0858203043a0de48cb8ac085af0bb49738ee0824b049416b83f312aa0a4c7584955824a0b5c1f98954915f22bc2b349558f2e1e7c3d285b70b5a1dec3928daf17162e2476785b712a936be2db85ad0b1a1e7c7588efd1b5e0aec1668b171cd2405458089ad06ae0bbc1758a791ee23f6c91b8127053e09ec36f88b09dfb16dc2d68eb11d9f1d5480a4eb18b5a3f9a1f9c5b707e53ab60a18a6c9d5710048464e8d868a2cba740c5890b0e1eb4741810b0a82037c3314e5189461392710c2cd133d387e37287089b1300a46c44dd180b644da6dec66125d136be1658ac69b170b34165898287e716e42d68daf04a60974134822707e60a4c80e8fa71df2012c0148293051a3f2c14a8f490b32374481580f9079a3626966807887e71e7c3cb877b1b5e089c13483f31b12362c3aa8b171b7a0aec16683571af626b41ef8a789b1719bc1f98daf044e09a42d690571b1636f2701d1550acd36f658b8e6905760b341ab8d7b135a29e406f82191d02042a6c5cdaf04d20fcc1138e6905760b341ac8d7b132e037c6c543f38b5a40cc1f98b8b162a1d3c39487530d762db45c484d9143a2e0c91f820f21c615821f9c5b90b5a36bc134825d044e19bc15d82cd16b240ac77c90330b321d4c8178dbd1ba23d241f98b090d7e12945a643f3a056407401490331eee4294579886310da219c33087d50ff2237484683f3205137462c48e81092d36f65798d87133d36be2d68d67052a0a4c88e8f489acf2d54316c2cb15790b5e09285b705ae16b480942d7824a18b416b8d669b0f037c15242d78f3e1e5c3bd85ad20ba0b5c2d68269044e09742c587ad0f3e1eac6c48e6905760b346bd8d870542362c58b89ad06ae0bbc1758a791f223f7c0c8821920ea0c0c1004d8b86b20d7c4cb8e8d14c2086474081129b0f0cfc0f982a49af72bac1ac8b009acf1e7c3cb877b024a18b416b81251ace18b245ec8bd11c619d26b3c79f0f2e1dec2d68d9520ba3e441778e51162918b62d69030824b16dc31681251b5e1e7c3cb877b0b72359c12985db0f4a1e5c392828d05260a5433585890b323fac7f08f351f76028c1418299053e3e6445882c31af6361c4fd810518720f2c7f24d878d7631b26bdc9bf020a00047f24d67851a0a4c3358fbb1aee3e6412b8ae492af0ae457e4955962a1ade35d8fea8bd317a45a2462d8b6e18b409287970f3e1dec16b8fe88c5b04942dc85b70c5a3fa46c4867320121adc4588d971fee3aac80046b78f2e1e7c3bd8e6905761adc1ac89568d6f1e7c58b8aeb06be0a7c91b8a608c5b176c3d287970b6e1c943cf877b1fd218b435b895515862b1455cc5e51575255e1ab8b0114f20a7c91b495584ae3e7a35bc5b70f2e3fa43cf877b0b1a35dc19f8199032a362c12d8eef006a47a2316cd8705962b1c1a58ab887bf037c097c219022504960978253024a36bc2dc85b704ba09a4113862d0f3e1e5c3bd8293052a16646e883df1d0235ea316c28d05260a542c4862d0b32374424b8ed71b063e52316cfc5092e3d121efc28d05260a54335859918de25544ab8bdf1ba218b46b38e0320423e8435b86bb0b860f7a092c5b71c4204bc3cf87970ef6094c2cc85b904ba09a41138ead1c3e3a0409282911b7a3c947a88ec5058e0ad470d4e1f8b72094c70f8dbd0ce60b1c15a903f1e26386c7d84ead84d209742dc82530b12387c14882891b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x16242c3879f0f561e5c0598f770cc603847b187790a22072c53a806b827a06e2000c3430cd616e42db8b15036e09a416b8b890f7e083c1bc885d10a61ff442c88f51086201412e82530b321e7c3cb864713520ae457e866116c201ac00082f1075f1af435d818116da2e2c09e87790a7e29d2178c0d31d8e3c2417a802d01ee050c96f83fc800326a457e866116c2034c2db85b90b3202cc47380fb1da60004784406b81a619ac49d893d01f201cc03583fd07fe18342e08d1b119e001c40e83af0d6a494216bc315164e28740af820f05ae2e0c82f895510b2201472f817e85af083c0af84d909ae0b5c5b68b7702fe050c373880110062014451884110b212fc17a923d08f611dc2258b8b0fde3c0a16bc15f09b2135c5a28b6d16ee0f240a186e7219213020dbc66b06862b0c114911d006a0b244cb89a882a316b409281b720260d0c178826905ae054442d8997943a043c6c1820f0832087455c485b8b5a09a478d825d044e094c2db905d21022d141e69055020e216a0a8cb150b5a0bc41348f1b044e16dc82e89a901e603e47ac905511ce2e240a8866112ad239e3cf87970d763bfc5c54151962a184450e815116da050c7c8485b81d63ed402585890b32161c3d687ab01fe1a3c7c8848721520f0c8288401880a0ee4331801900c6361c85b91ba85af0b5c07582f1044e09a412e85b7068616342c485870f3e1e5c32387a5132e3a0c0878d83083207a40f5821910b60dbc1b3877911ce3c1418d866306260b6c2008405065a02c467948e78b5a09a478d825d1f6a012c12985b720ba42042c585990b0e0c548b588e6932f0b5c07585ad05e209a478d825d1f6a012c11382530b6e4174840858d0b1216642c3879f0f561e5c4cb8f770cc603847b18779039635dc82a83cd215211cc2438e9d1f2135de20280cb20a2028c1e18fd905362bc24cbc0eb04a6166418a8997079a42a423984871f220714046499781d60d0c2c585990b0e191c82a810701fe216c34788e79f22121c17690a91fbe0f0c1719051003610141dc468f8f5a1eac0e2868e90b7282c3e1820f0cea239c1bc42d78b5a0bc41348f1b04ba3ed402582270b6e42041a1859905ae3d64079899704a641743cf87971e1619844d0885b1cfe1af435d83f921523b8420e87790a72111c82a485b8f86094c3238315133225b40af820f06f2216442d880511c613e433a848725950b5e82e879f0f2e35dc73f82d71b0b0b344cb42d78d7a1aec1fc82d71dc135de785866120ba05447c8848707f2184426c842d20a90fe616689a285e316b42db905d0686161c6ca8229223a3e4400880351eb23c6c07982f11d06043c6c184190406086410e836707e63ed412a895515810fce2c3879f1aee4b9c1a042f19306265c12a82ed1f6a4b9c7ef41b78b720bc40db83f3168a3fdc1e583f887e716e47fb8eef079e2d1216bc7790a7e03220dbc2f10b6e04941a185870f3e1e5c16b826907e606dc08784191b06080c10c821d06de2e0c3bc87c520be14448c74d839d022dfe0fc810a91af044c394c0e10cc5070e1e483cf207506de059812505e20fcc2c385b705ae089c134825d162a0d0c2c685890f3e1eac3cb87a50e522e243df81b70832235c33180e11ec6044c3bc8203038614441bc8a75143a217409e88110371235e06f8d870226125c19681e9267d06de5c487bf016604941a1858d0b12161c3cf87ab0f2e3ddc33180e11ec61de428881cb14ea08241bc885d117e20442b281b71706061c3f7c52f16fd1ca62c385b705ae089c134825d04a616e41a1879f0f2e1bf418a8a1d041e1ca420c87ef0cc2038478681130ef208742888b83106f3eac871905e8fdf106407585890b32161c3318b61053203341678b83106e106c46b85f48e5303ac1a185990e521fbc65cc43915732e0c4aac7c5232e417a3f7c0ff020e03ac2c685890b32161c3d687ab0cc60a646c382cf092e028c19888370402235c0b785ed0b8617041da8fae8e5340fc7d88f1300520f3c02585f50ce31fbc03c43f38ce22e244d485870b6e0b5c134825d04a62c542dc83430b321e7c3cb82b904261efc1bc885d117e0fcc39489550d761af42b38b8b16da2e0c3ebc5390ef11ca63388b890b0e16dc16b826904ba094c58a8efd08d6360c35d8b8a85af2c546ca8ac30452095c12d8011006a3c7476882d71d9519c62db87970dfa26a458a85b9068616643cf82b905922bf4561866104ba09a418a87d7164e28740af83f30ce23d5c3088b6d0e52050c5c584f90ef220142b4885920be2e0a338c5990b7226a415c82c9158609741348afd0cc20fcc2db86fd0fae3bf46c2846b17161ca45b6861189b2111a1f9c0f91e0e000476842f18b5a16dc2dc81250b321e5c3d2867307e61c947ae82f1006a08a4129825f1d6218442f290091b2e041415d90011e823fdc80b8f9f00a600b435e8cb90b7d18465a38ff707f340241e08d9720010bc63d285ad0b6e1e5c3928f5d0ce2184455c88b105e217947bc88b10b720a7c7fb8eef1e823f0c04983f885e33a0c1a1879f17c20aec57f80df053e042c50f820304320de41b38a7710b20d0409e884305a20bc2308c7a50b5a16dc3cb87250b1600ec88e88b10c2217941518f7985762bc2151c79f0f2e0a8a308c79f0f2e0aec57f82a384760a7c151877903960d9c30880ca9573) (ReplayFast.packedGroup 6 0x2b3a401c0e315711f5e2e18239103e17ba347c7bf041e2152336c20f037117b63cf87970fad16ee10d856d19710ef60f9866d05490b0603184cb0775080e1018f05024a16b42db85b900020d0c2c585890b32161c3d6879f0f560b0442d821d1e22360c3318d8d0076447407f82a3053224f41de899704a6080437e84d709b2057434785690a1a11a460e8bdf148a16ec62781431e2a3e1c1e48f8c8b77083c62781431ebe05ec2dd85c3100617b442088cf05ea41ec24082391d910b062d685b91eba33cc12e8661055e0b047654e81858626fa160c5b70b0e1e7c3cb83bd04360dbc2b68778855f0b0c4e94203824a16dc7828001055e089c1608eff08323c4c5dc8f570636080c2c485870cc603842db858d0f5a1e7c3d587971b0616144cb8f6304021de418181cb1d01080e1a182029eaf16242c3866301c20d0c2c5879f0f2e0c541018d83065e16144cb8f0d1e070d043bc81cb06cd080e10189549dff049400085b71e0a0abc12e82c1044e0d0c2c485870f3e1e5c77f866301c2044c10c836f0ef23c0c5dcc2b117713c0e28888369dff043c3308d871dfe028c78149f7842227da679c2c3056226d2160c343058127de372815f0f7a3d5a1deccf307790b0616189d313ee25ec75582b113c619844da42af8b5a16e41a185870452447400882af1b06043c1018419057e255457442af858226444e982af1ee226d2160c2b305822b3c56f8f718cc2111c1dc857e9ebb0b0c15f89909eaf159c45d8d77900a211c47a8f569057009c41543bd8cc21eb43d583bd21f200646bb4f57918a05ec17687049e27198421f4cf38cc21eb43d584cb0e8a00640728cf29e2310e442d493d844e09743d2893c9e0b0b1400045bb9f0216ec7c94f03887e032c0874eff81be1984769c219087e044a768c1430d7a0bd2765c4430afd3ac610e843e9d57083c20d895480af016402b83129d3b1ef410885669d030d041b34e5f90a623ea6cbc15f23791c9e39388c69aef018c679d1bb216e0a92437c82710de434a65cc46b06dd2e2609191f8970706dc50d4997814206fc065421f843e0802484c2cd13392416079899e91af0aec5794855a4b221541bc48af89c61394248883490b708742c48587019a235a336c331015646ea200c33105090b5e3de88ae800300045aa41b986f24ccc42c41518f3e1e5c0dc406b841e2552000c06b02a219bc00085ad0b6e16e409283431c4203ac42d82d7044e1004505866d202a3fd48038f3f0d7a2422336c5890b0e40547fa90070d7604143368eed0cc6161401484051f823ffc30783c312091006075866f161240547fa90070d7a100479f8909805a2a9c43687f925e64abc8028eab1f81100680a86bb0d7a19bc803879f0f2e041c33680ff0d1e0aec7b88af7160204f48f7877885af08a488e82f1007e00d416b80df0216080c2008f71027a255449d485b8b5a16dc3d287970e4a2d5a336c58b020a0a8c45844018596280a1f9c85f06f10cbe3d687ab05c60b84197812b040101ae092815100020fcc113826904ba19bc2d683430b12161c0358f111c42100437e82bb0cda3ddc3318a090872083c5c1466d8f4a3c1457944018cda19bc1a18997062a284c107837912aa2164414890880d704940a8800107e6089c134825d0f4a100437e885b00d60aec49e8a088bd3085c457406b90b604942db815100020fcc12e8269044e100437e85e90cda19bc1a185890b0e1e9415d820f06f22174408806b1e0a043c33184391707255457d406b868616342c485870f3e1eac3cb80b31eee198c0708f630ef214440e5806b14bd216e092815100020fcc12e8269044e100437e85e90cda19bc42d87ee9573028c152485b8686083c1bc885911ea0b344aa870b0e12269c35e86e307f2134c4d245e98f4a361415d893d15d510061f9822704d20974336866f068617a442d89970802284a4cbc7a505762bfc49ecf771e091006134825d04a60d0c18a820f06f2255442c8805108e20a40bd813d080224ec6c1482982c2057c59184d7164910060a1813d12761004176882909b2135c59091c116cd20a65928b6b238213545ba440181d616b42db85890b32161c3d687ab1052415c7db80ff009642a41e1840120a524ee10c821d14e5239e8bd856690b72f8418a82bb1606282c575815f041e19841bc89551616216458988a509ae2c1c58786e70ffb0e8c26045e99cfe361418a85e90fdf0b344b645e9859a2664107895506f2057c4d3885909b220144d1814302f50fce1148035002a004488e87a51b160c5c7418d8303d208641b383f3062642b46c382f185760b2c55942d785962ad2000c151024a0d0c335800105ae0bc450e43af8782400a178c5b70cd616b43d287970e4a2e2458a82f10f2e19ac3cf87a50f7e083c1bc8859100a210c47a83af1de20bcc12f82d1061a2c9c1fec6e50e090bc603488b1046619ac50e879f0f2e1efc107837910b22174421884711ea22fc92c8b2705e21af435d8b6d17161de428885390ac22e0a178c2f305a249448578b7685af16b42db87a50f2e1c945c485e9158506e635e86bb16da1f5c5c5400182a219ac0008a1c836f085c4aa400182a219ac09283430b7216dc58a81b704d20b5c113825d0b12161c3d2820f000206e4782810f0cc6106465c41b986862e243df820f06f221744088b150b1a)) (q (ReplayFast.packedGroup 6 0x10641d78657214e42ae1588ba8a14f000415882110f6e195c2b388c310be48fc5c8507986ba01aa829cb9b17420d74755475b8d761d6a442c3a30dce2212564c2bf05622b221d7d03900020ebc83a843d1705405659e8b0702863e367c6923e9ca70d6441b43af8002394c1d78b838bfa214a1d7ce53075e000432b8b830bf6214a729ca1316a610643db82110ace230c42f923f16112e0e56282b715fd1d860af87b723790ebe81c800120ea17f41d7926d087a1444344862b1612284c3da923f06b21aec3b048af9672414c5a943af800241d42fe83af10a716cc34443afa0f2000432b8419167241d42fe87b50dfa19543238b83075e394c42943af89c613943d285df0e8a13d44578ff9075e40525c1d03920ea41e45c1509d942a286c505908786b23dda5c1c6fd063610643da87a509c605c4113825d06260b448438b83041e01ac1bc8b13211f481442c50878e8216343d5835906be39a453082db0432498491d48539706083c1bc806b10b2217457d8b5f164a23d442980d902be387c1ff83c91b0542061af8a72a0f31aec58450758002195c82a8abca0e704dc2c281cca0af1aec35c8b0ca0ab0adc579505388362d2a828d1a922f90fce1a183f2a09b2014823c34310b20de281fc6d30bd940e681c80010cae267c81ec2b1136140e616180010cae40ba81bc79f0f2e2bfc36687790ef6144481ac343106d40ce29b919ea05f0ae4579502985722bd2813c0731f4d408615c8b00a0270ae4504500585722bea7f5c13d1fbf4b043824fdd8f7a159a7edc41f16953f5e2118b4a9f933f247eb82bf056e26527ebcfc913060ac44c24fc985920b0c9634fc182e20c4a556cfc1155a2a127e0c13d027e2fc2556c14315593ab67e08ead14c13f0609e813f16193ef60af880511ea05fc12d8e1e905720ac4734fb78422159c45c880d027a239c6a081dd01e606c2720c7c11c811d6e3ad87890e093ed658784d316192ae658986bb170d21be4378ab89f631b9c90e925e910b22141ff497b858625ea7d7c7850ff92fce0358f5f06aa05845f94bfb80d63d7c926834702ba28b45fd821924753e9e0b08f871f4b431c0bf4b8b971629d47d1c52306be20da7d0c53f0ef93e7e3728b1c9007087488891a31006032a20ecf5d15f62d0c330841d16bd3e1e0b08f868fd3057c46247d380f21fa43e948bd8bca085c45e4f9d86aa06da7c9c7c5231e417a7c8c7bd1f053de609e8f789f1b448427c4f8787461b8c2604a2d945a302c544835b00d53e0e108925a9f031f042b34f79840a44a40bd450d8a5e1432785cb03068a2c6276acb0306ae298a6c5c357036d33ce5928b1f084206da40fc5e51b150bc66798f0b1da90a8e151881f05e20adc57e40018b66000250eca09057628727bbc41b036d3dc6026867119b50cd619a8200917b1f0445e85669ebb10847ae88d69ec710845a54d8d8ace22ec45b884711060ffc6c68b629ebf1f148de4581841e04f41ab858102f91d863b088569ebb19845a54f578dca057c84f4f2f8f82109c8de4f1b88424932786d24b09c93c160bf909d0e093b564ab89a89d6305c41884dbd9d723cbc1e48f309b1b496458f4d8b8f7642525dcc01b01092e7635c870a97130b344d04ac39e36411c1e190508c8b0d943bf42159fb23b7c1e78fd281f708542b3864501f52ae62e2921e8e5310ac20e89a08cc73fbc77485bb87863fea197c2cd13310a960858eb1021d0a8e40f82f1158507666b382c515c90546358815083031c2c47d880702fb06040ec817c836b07740da42039572362c56182c9135104968ae90f90549000678282a304060004092832f0b6e16b412f85bb00fe1ca4080810908320d0c2c485871712198c21c82c5036e2ee25c4ced50b1a0ef46de87ad0f5611ac1b78369039e09ec5c44729973a16242c391110e512e7677f87a50f2e1c943cf81e9043208741b787791b1a161c1dc893d89ca138c24784d08b7716dc12f803519e60ef42dd8b9d010916ee3d687ab127a489467986610b7610b249ecf3b052a4022197cf050546080c0008125006216342c485870b6e16b412f893d00fe041407e81031eae198c19781bf01420d9c781c1950dbd0cbe2c685870f5a1eac100832f02e205a41dd80a508210cbe2c485850b161e7c3cb8f0d065e3c0a7abc0fd020600c408287a50f2e1c942c687ad0f560ef46c38201014605bc3cb84e309c215cc2f68f1183960dba49ec25f19e600c449e80311d420a92782c90f05453b3683d85be9b071efc76442a38406000409282a31d9a22c42c485870f5a1e947888d8303d208641b38f051daa0cb486f82829e2333cc782c29f1dab3b547a0828b1f853b367668ab91b060874789881e9dab0a541468f289d9b043c55c88b10b7216b476642a384060004092911d0b5a16dc01d85b91162162c2c482a31082161476a4effa0e6402433590069d9b0abc2bf80650e8a1984679c2c519e5095612a8eed04ae3b3212ac25b04aa3e7276acecb051a3f0476a83cf1f793b2e8098eef079e3fda394c7290221080e42d82029d93083c8db4d8d8cc232e61588baa97bf014c2df4b9d8f5a1eac33083bd26020152157c2c5055d27e616189f895bf139427a84e295730b147ae493d81c6031a42dc269121d21061628840903f0b1440f4855858a0afc56f484185622e7240fc2bf0562) (ReplayFast.packedGroup 6 0x198432f865b008e1f040d18299083a085c7c088bb114a23d41d3862d0f4a1e1619784e28bbb085c7c088bb11ea1e7c3cb8647165233cc2f288bd06861c1c31586b10eaa17721d3c931127e165c7c385e51c3e0e241c28935106a249a197c23b0d2605c45be83131b1a20d20d1c7ef0cc20b340238299083a085c7c087a50cbe18b432b84470002196c0d187850fce0cbc461885f17121f040af8eab11ce36141a182cd0f3e1e5c91e814306ae3b841fc83a712f91f9e5c483150e020ed44d283a31ff51e1614c8047083a085c7c088bb11ea19843e0862d0cb6197c00087a51cfe179470f832f0476138c0b8899b06251c0611d83151d61011e0238b42897f04f41ab858285fb1b9c0af879f0f4a200440288451146216417e84bf247e0b442248b870d8e1aba34cc23b0626361c16e84968d27037c11d911b0462042c00981e923760b7418943278dca057c10788bb116e230c402884711ea231c42f817b02fe0bfc17e8e1f06f2050c09d804b064e16fc41082d88bc308ec18a82708bbb1dec5954047808e28421fdc343026e2c0c76a8f0b028648fc10c819103a22c8429f8b2a83470b3448a4047808e068c33080011ec608447c088c310be1f0432d865f1636057c473892d036e165c1a18b070f3e1e5c91f813d02862d245338b3d074f1b1c7d041a38c5a196c32f80010f4a08ec18a830d125a3d74583859705ba288c596404784221f0433083a70bba493c02384190ce610843c28b8916c62c7c03480df1c3e044c47d88fd043222fc403885f14d63eac0bd81ad20bd011e2ee83a7249e08443e0854d0c5a094c32d865f0cc200043238f8111ce22ec45b8847034639fc5bc8b29127e0b340db86e723821a440238613118e046419387010fcd068e2ee82111f0222ec47a83a7249e1f048de862d04a6196c32f86610532000432381a301d6011c3f381b720f60fec7c182391c3d0fee1088927163e2c8c8668596834708447c088bb11ea211c45288b70f82239c2a6832f07f63e0c37289f71c3e23140d19251200a130446385e117be046434a8825119a20f434c86c48c2704dc1a18359068a2e0c0a18b8d166e08640c881d10a7e2dba2eec4b7074e08443e0862d04a6198414c864707f603ac58d8f5d168e057c7c1924d0dca3f74473804b1176009c47a80790e123b343f344259056387a1fdc2110f82153473f8b89065e1b9478d842102be3e047c188e7117622dc110886f0096009c47a8883118e10941fd80791c3e1c14349861312261f9c2f085dd10390e9e10887c10c5a094c32d865f0cc2000432387a5047624b459d8f5d059a2d1c03585971fba1a4445d88f521be0e9c59f50df82e20c4c16e8b07068a2cb286ad11b0215433e5378d8b161d433634883a7a00a0e9a6c6c3890d5a165a4cdcb891b0a10841668915036e0b741a2899a808f084492791bd11ce009c03c8047009a012c6c650c99f0649348ff8e1ea18f245c2cb493f927e165a498c9310b2d430e49c8596a07324cc2cb41c18382032a81bc6a30e4918b631687ed8cae2d523a3c03101111c2e37381670f3e1e9445288470e150e9e7ee88bb11ea22dc2a681610dc60e9c92888e70e12231c3f6859d0e8e0bbc3ee5035842204fc8bd914ea00b05840d1925108fe239a6c8c6e3114636420c0c14303011e1610887c10ce610845b190a116b90e9e1088fdd1176229440286e302c21304922817b074e009c03c41818d7a06020a2cead1416285c0a289fc8e1712fc8e0844905a21aba383c70b0f0a1c1a7ebc50703360fb27b0c7750db1245648a85969b5f1b8c3844af5800218fa4d7c2b1135d26ae4d582b915fd2b2e57882b91339269e80289a694470d140db49af858626ba44fc6bd1b5d1236535841b14cd122e4d0841b13390ebe7eb899e8003122c15880010cae0ebc511448b94260ebe24582b1000240e41d78639159617f4344843d0832195c3cf8797091a1b4c3bd834300d62ea2246c00120720ebc31c8acb0bfa1a2421e8657175200041d786390f3e1e5c81c8acb0bfa1a2421e889f0ef21444246489f8d9a1392245c00120720ebc31c8acb0bfa1a2421e84190caa195c3cf879715ea122c369877b068601ac5a9448b8caa2d2c31c85fd0d12106459c8b53041e191c3e28567117622dc45c8805113e220c40691b323b60f54245448d89ca1e7c3cb90348917083c3cf8797169a40dc8198a690a423d8409f8b2f033a143c224848d09161ac41e1877b02f20d0c0da5037969a1e7c3cb8b510a26139481ac6cd206a1dea57ac5890f562bec5788af504221f142b388bb114a40dc7c38aeb00d62be44fb834506ae2bb45778a5f02e22ec410c90bfa47641d6053828295972b2c15890749597000432b8acb0cae2bca1d7c0010cae0ebc85f82b1175d42fe1d78b5895a742fc15882bf15a542fe58082b7158d42f635e8be2a177308420d8c4697672e1c20d8b64970704f453b89f714c5221628781f109a120560af881490a7059c44243af80020ebc32b88530bfa0ac45654853800240e45c1843d10a5213e4278bb3216f1afc5f0484f8d761ae45c94817909e205a85ac0110032086406550a79eee2e6a5c1d0a7075e00045c180010562195c56550b386ba443a565c2bf15952b8656e841b15c142c647a88e10eb542b61588a22a14f0ebc15890a70002195c51150a78002))) (q (q (ReplayFast.packedGroup 6 0x11743aec92f22ad11763cf87a50d960b74357844908c2117492e8b730a2e29ba36fc357068a2992246cead042201ac82f841910b221744028843102205ec0be81dd00d2043c05981b114da3b4453042f5891a0bd45c38b13247e215c470885911ea0d6455c87bf0f3e13941ff92510f122dd43ae88a726090bd63df820f170e29cc1af837910b2210c5898ab9027a0bd2246c0d3091a24fc2728809008e0c6c5aa86550dbe2b4c59588af05f51b7e4048b5500021e7c4848e690dbd24264048b550ca2086402380010f3e06444cd86df906e144428a89090f3e1b7c8ab499b86860d646bd833f16060adc5dd8ab508320bea36fc8371336144436f49ab82be0f4a4cdd305106d24fe5ac880901a612345aa8655008e00044cd8e69127d266e32882190f3e064400f834300d620dc20c85110a2a2eec484834105ba455a4cbc30f061a05b4126448d90122e2c32a848d162e29e45b283571eee2d22246c6551f4629841ac848d00d50cee16e833b1ab20cf24a0c6430d1124fe457806a92770d2c58c49399f46298a49bc1f9022524ce32a88ae924f249c8ab492583f2044245ec79f0f4a0b7445e831292130e241c38507126d1f4e4a0859681a7034c4cf43ffa47e1aec67e42fb84223f748aa890881a7011c4d58917134e08447e482531012000432389570caa40a406984231fba22dc44183ff0fa60ae417d47d3808e1f4c48bd01312d90bee1088fdd117620143de892315da455c7c182fb1a0e21ba3e9d2d3008e269c40489570caa40a421187d31226245c1a1806a922f011c40489570caa40a42118001003e0ae40db834515dd007e328879f032248dc19e828305ba007a3e9c0471012255c32a87bd06ae1f4a489c2b914bd24263de90c8803f007c8ab47d3875e3eda04dc88301b246cc8ed87df009a026c3e94185830a0d3c88a48f98f5a1eac08580c1037e238e05f9048917b07c41a048b58f3e1e5c29f889f8d961de243bc13f1fbd212e82b889f162d18f630b863c905718842c247e78f3e1e5c3f341b5836a05ea414cf6f0ad23daa404c04711ad200e2e386028fdf0aec57b47ed85762baa3f3c77b0e53185c31f44db8cba136a349c0691da518b6106902683031ed435c8704808f011c3f6415782e2055c41a4047808e060426c862d142519d65a48b1b02be4052316c62d008e38840c086570cb6197c000879f0f2e19d431f87290a7a1de436386928e53195c32d863f09ae087406f87ad0f3e1eac3cb87290d8e11ac3bd8569019a044403f8081132e032c4018201003a08ec0b947298cb6197c349470189ae2d3a33ac0010c5a011c2ae81811c422d645a6867516111a4e49785968ceb083c0a1923f10b220140be817b00d220ac4144181800218b402381810cea2d5c3498a128dbf118443f46938d2617943dd866116960fec2698b4e8d271eec32b865b0c7e1e94496820f225e12fc5a484d3167e05843498b1b05f6216491e8b068d271a4c583806906b2360a33acb5714261eec32f80010c5a060432d86610f4a2ce42f28b4d169624bc10783fb225e2d3c1978b1d0dca057c0c78b088bdb0cbc27045dda09a1dea25fd26b0bd9107658e8b0914d2057c3728205031d06060c087ee87f3059c3fe41819cfe1eec48485e50cc22e24394804703020fe41fd84d3059a26921fdcd911f0d06066c287bb0bca1e7c3cb86470d7a0604383807311fa23e442f88e3041e48fc33a83791dc218ac1a183570efe14f44be43d3841e12fa17dc8f50e161ac492841a3924a165a0c7c1430d7a3f7a0abc6ad0625011e3168001008e068c17d8a1b07a61f0c32f865b2186055c5ba818f074f0204118418f82c2083c3308b5f10562c9437387fd1152212c42f880923820de41d384f882af1f0c49c86610f4a1c0426a816b164a057c1fd806901021b7c76483431626055c2c08a731276063a1fdcb6b041e037c32b86611da629cc09f817b100a21641bc835716250f4e50d8b850bca197c3e186610cb6430c3d2820f07a60cbc3498b7500d242821e9c20f0f862c940af87e711f623cc47e8807108a217c27c88c506f20e9e1748b128347068c14c8047083a18b432d865f0cc200043d283a707f6085c7c088bb114a0f4c2ee8081122e285486391af143213540b586df1416055c6c581b713fa0d0c10c818f817e063c0e645dd8cc2195c06f8ed313fa362c50543d3842e3e0445d88770cb6197c33087970f4a431c2ee88b500d228545068a1904760c541e9830d0bb640da45aca0d1057037c11d8315116a43522eec70114190fee1d381a301be1f0414c8047083a18b432b865b0cbe198400082111f0222ec40288a507f6057c2ee91bd09f201a4769882b107b3ab486786c90e1520ae330865701be3b4c410c4d51d5917760af89310b2e46bc49a84d5237a13e44998069027e3b4c48d43fb84223e04461885f01be1f0432b8661002e44bc2ee861307f63b4a309ced5036d0fee03481b707f635022eec0df0cb61e9411d83151b0e0c4445a830d02ba0b7424b810b00d246f200bc01704610e9e0d187c10532011c20e862d0cb6197c33080010f4a085c7c088bb10ee23d41d385dd0fce287a2eed0c7141a1a4c1978a15143e01a450c85e507a50e9e14c8047083a085c7c088bb11ea068c3e08661074e17740db815f11ce1f9c3098be08fcf179470f43a78002) (ReplayFast.packedGroup 6 0x1b2426a8b130e4a0ed45ba831502c22c9417e885302fe106403488108277000400f875d116a026c30086530caa194402387970c8e1e940a8872509aa1b243678887218e24c40a088c50fa608443db813a82a3007c3ae88b50136011c32a8647062a13540a88a09142a283450888091431054632380470eba195445a801f0136000418a815109aa1b243e2821709b21e7c9278183034606c449989550ace239c1a188bb107a14fc43041b18f8a085c2a6864703621b9c38588c910b222ec82f8fab0ace1d345d941b1961e2d748438b7a83472c7c576813b1645060e364879f16362c1c59f870b10b222ec82f923f1f560d0c5a4851110c1054632986550ca2191c4988141118a249c40484d5110d026e000801f0eba22d430086510f2e1e9404d815103461c940d886c7075e060c26e43af887a25020d8c6530ca2430c936843d08ba1a220d1ca130caa180418a817d0306194c1da81a3036249b421e871d0d120ebc13483fe875f083c33a8b1b160e2cfc8d1852f0e16299c5a0880f06ae18220d8d24f16262c945ba820f02860bf40bd41a3a49e2d6c59e8b6b16ce2c8421e820f0dce1a241ff83f900d23e920c1c4d716a505f652c823082a3026c023801f0eba22d430086550f2e1e9448b891b0362269c96a81431596135c425815102c21c943638f8d121105464258315249e083c0be817b0dce200445187fd20521dc204dc001008e007c3ae88b50c02194c32a86510f2e1e942ae83af02a21c9404d90c714221b1c84e8a208137194432a865302a2157430084dd09f2060c04d81a289f31e942ef90af02e21d146c684d0830715743d2879709ba1c9481c86a3215e248a0a8c3150caa194449181a30f3e1e5c0c18a15141628447bb841b1b1605441a2834313fa288450782190d8e1dec5d886791775060e18a86550ca2248c0d1855d09ba026e2ae8655115e1f14108859501d6153430082530caa19443d687ab0c8e25542b38343117622dc40288830136184c27c8f5f026e050c410806916162bac10c80d923661f7c1d081831022073407f80c111c5184e1a1879f0f5605740af8f0b0c26086485f92368137084459d8af1125624a458d815f0135068e32986550ca2431c4828927034608440af81431225248e50b8b5b167a2c84586821108361f144aa8d8b02be0d0c1a2835914da239c5998b7104322ec40c89072875f011c00f875d116a18043cb87a5122e246c10881b1075e1c9496a86c712121edc28f85611186245642f923e875f22d400f8047062a0ebc0af817c875f011c96a814304221d7432a83af12271f1447341b183621d72482c931083623164968596916b00041154887926a455a0a0c92322ad04ee20d83a3110e159a04dc54d0ace239c8de88b70276050404d4887910e46ca245c4290915212e4d282b915f1204608791870afd202606c841b10a51dc64d083f9134911763b8864287ff043c8fe857e82fb2bb415c899882a3147c729401f94262d5c00f817d10221e5c269853b043615cc023800102a2194432a865324da19e496a845d122a269437188b50f7e0ffc484445da0520ae4565862d15f10546404804700022ddc5a28b1512ae1efc4d484390e522d840a8845c9023007c0be875d067610f4000865124da14f432186890bb6086c0238bbb0f3e212c38388fd10be083c58487bf06f20d0c91b83508677011c17ad02f133d05f600f817d00020bd43288655067649b421e85110a72134c32186890bb620445358a6714de1efc1fd481188e61efc36f8b171f6a107458346df827a0d5c0da433b808e0cec02387bf25aa134c1e985811596058403989a485eb202453a87bf05ea2c5220ec1610dc6083c3df835f221e3b2442c88a511ea4c0a17ac3d302c20bd20dac205036a0de219dc91312f906c63298651008e000448a91570572248a0beca6902fa2d343df841c82fb0cec00f875d008e00040be82051d5a49b4288852f03621efc36f88c506f22c4442e8187242906c65b487bf0dbe061c8f6837882fb0814756875d008e00043df86df06f2216442e8805102205ec0be81dd120a06c219dc75d0ca6194402380010f3e0cea48dcaf70572268a484d02113590cee1b7808d1d5a1b644258f7b1eea39a418d833b03460d643e945dd841e1efc3cf879702be034c27c86b10bb92316107835707a60de40ee885d10224452292c13f041e0d7c292910f036b216442e8805102206d222ed251023a3e1a17ac4d316ed034e0af86e51fbd007e5098b5716a6117417a80d30eba007c3de8211008e24cc0db8fdd117623d446286b11f3e1c12462c3430ca208643cf87970ef619e44848bbb1761007e22e875d008e00044628343003e24267468b08918b246c3aec80916a9123687a822d006a043a22ec7bd04220bd4069880900021eb43cf87ab0f2e1e9422e831b1212123448d83431daa057c3ae86cb0efa1dec28890a30ac222ec40288471f7a05ec0bf9259118a01a411982e904e22ad23aec6530ca21d7248dc93300d512363de82110f3e1e5c756848d06863b540af86e502f63f7c40286b111761df42888560921329d458a89ab164d117617a8809008e00045aa84e508ba1b7e48486df14c20d2458249098686194c328879f06761d760d1915706ae246a22ec79f0f2e20dc288845d06ce1df4365875c88bb417c42c88a5106e)) (q (ReplayFast.packedGroup 6 0x202680e83cd20551ff60178487213104ce35681328fcf145c62547e58fca0d6c1a48b2c8fcb299c1a38a8a8fbf058440b47dd9f1211ec7bf47d389a2138a3c2c3c31ea91dfe1ad8349141d178e10b820f0412280222fc4e508be138a2e2c5c50bc51dc62508bc483cb1ef470181e48ebb3cec0798ee88657242c41a41dd83ba0caa3adc531233d19b629c903f0cda455a062c03b01891d3635d8707122a23f2385c6a309461b6a099c13308dd1b9e77883c31ff117a637285e88a571b9c1d181670a551c261af86928dbf00c404245e98f7e17a20f0c1e70ae503ee3de8073085234140f080fa8d6f0d7c0dc46998d6e1a644d946b785720b345da4699857627b2349c6e5037119d63398ad88cdb1e7c3cb889e8c8f0c9c189462183a612940e641b383661382309c79f0f4a2212304c209037117b609988348bc7014c411419983323c0a2eec7c306f116fe728877e8b2b0b4c60142f982be0be22b0d02d0cd640aa2aec2bb175906e63df81b88a771efc33643a780c20e9a27cc68f181513ce2d488028983173c1da416d83d22dfa06ec0dd02da019a25fc16102be2ff2230c1e9126d117660e82bb173510962d38802883b0d6435b441b86ae0d1453e43ff87fe2a141a48bc287ff0d5c1a28a8c874f1eb43cf87ab0f2e0e9a1fcd04520b60f0482740a18142027c100405f80be0ee20e0c0a103810fce3108282875f02ac10043a7a2860942037c2e5062501ae035801f00de42b219dc1e723ed0cbe18d827080df007c158806e85fb000488d406f85fa01ac0378baa847314bc93641b38a7649b2037c06b175a08e40d9806b00de0cbc53f814117510cbe32a801f065e0d545c8432fa14e2e820a0c53d24d901be00f806f02822ea40dac53924d905063df835b175249b428881b5027e2e8a037c7bf040a007c1ad837910ba22fc000879f00de20dc2798511028108e6035823917590c9e0f48924847301ac5d786510002190c11c81b300d6007c193820f2166216447a832f175249b429d8a7e865f06cc0358ba9087a1a242ed884f0e0d0c9e32a806b20a6007a11cc1b300d608e45d48baf24da0c9c2698b9b083a2e92193c5250f6a144436f8b92847301ac5d787bd040a007c29185611186217c85941dd920649ba0d9c01f058606cc03589b083670ac400f41a38b3e0f3c6c441818a2a2f6a0a0cba30282455c1c483870a0e250a0a0c6550ca21e7c5d390e508c23f5a06cc28d1e6101be1088521028204fc8a79035052222e40ee880d036501ae03582fd0cae2912035c6570cc200043cf879705fa01bc035872901b212fc29c8967075e1dfc10787bf07e622a206cc65705fa31b432b82fd00020604037806b0e52087406f865b0cbe198400f879f0f2e1e940d183270b2a036419782390a7a1dfc27083a711f10cbe32d865f0cc21e942f642398cae08e45448aad0bb908e609f85dd180903663a08c2701b20d545f840d998ee1a443df820f05320de442c88a511ea3e1c643832f180e1b940af868f01b2387c3828d830bc61b1411c87e511dd0c9e32b8959225d068e15f865715c901ae0c0806f05fa01ac32b801f0002328c4b2912f057e083c3df8ae907f21f9c0d190468303195c17e801f0586277a037c2fd00de195c636406f8002007c17e86570c7a0c9c19d820f01be197c33087bf030201bc6418c3909a60ed464c8f8707463e9c1fd88a900d20f3c42f82a506f2461c149903a80df134c1ae820f221e216447a88a50f7e195c0378c590dc60584260870907923b221d7c94b12c23e1c26989628303000432b801f05fa0cec15f8ae518de195c3df820f0cb6197c33087a506ba443c42c88f5075e1ae40c092510dca30144ac8c59065e44ba1d7c657189d0cee193865705fa198400f89f90586083c4f189fb21660d7442c88a51086274c7c389ed09a627a47688e80864f0bf40358657003e328c65287b506ba083c1bc885910ae238408a88f50f6a195c3ad8bf68347229432b8965225e198463e8ca30cb6197c3d28c351f0e325c1978c0b01b22fda0a8c0010e51034e960870881371ed4102813f0d72034a035c06b0cae198400f82fd1472292c20d8f9d145101ae32b801f00d648d47ce8be080d7195c330801f00020cec17e88b504a6026c035806f0836310a037c657183901ae32b80df0cc20a643d5864700d601bc348912e80df03ac0d1855d00dd026e45a83af05fa0cec00086570aba196c32f8661003e1e9404d8151083625843c2912e82a3195c32d865f0cc21e944a58bd1225e0d540a8832f00d230b40b08d82813722d4000865706760ebc17e865b0cbe198400f87a501360544197806917e501be0378a2d0d262fea037c2111fba22ec47a87bd0a9a1b944fb924d1f06387c382806f0b7e178c4129079064e1f720d1c1a317fd01ae2ae806b17f60d6c0348ed312410fe636584e4875f157432b8f128677195c2ae8661003e10b417e8f9d1d010bf6162801e836306c414982891f8506c67dd828d1fd1068e1088fdd117623d43de815f24b6109492641839f9a3caa0a0d03503ba05020a8c0df0226043c0f48698828304fc409413b84221ef406c835510b2417a06cc15f0dca35da04dc001002e44ba023c0010461007e00f875d116a180432986550ca2011c00087970c8e1e9404d833b09b204ec50d8b5f15f6430c5a1820f01b2) (q (ReplayFast.packedGroup 6 0x2604f80a510e9001601e800919f200dc7578079000a096c56e40898aa6153c30683da80f300dc1cc8eae800b094c002825d1b35001601e80371d5e224c46a88950fe200146b8800919f2009c1c78e4b0096170c03c8d2b01ea3ad49ab8d3a806f00146b8800919f2009c01e85530a9a00dc12982651b3603e4025843100f21fc444a4037801233e401e85530a9a00dc439888f01f210c201bc38f1c9616ac01e85510e46268c3028d9b0b96434c7324009871e392c01b800911023aba004c03d0736222c0038009112623541c78e4b006e274c75a86690b36098c2f782530111098e2e18d9b04c63c621d4c5530aa20ea21cdc03d0aa6153421880eb07321f8c7574399807a15342a98398871f00146b8802f007a154c2a6838f0b320e44432888d085e0e6c75785a70cde3ad21cdc03d0a9a154c0028d71005e0e3c2cc839110ca22341cc438f800a35c401e802f0aa6153c2a6839b1d46120c1c7886910ca22cc44685290862067c0d580eb019234ea1cdc0051ae200f41cd8e95196e154c2a683ab10ca2234217866509523ad43348eaf0a9e152c2a8854d1832306c60b84fd0ad6135c49b44a9996e153c2a585510a9a306460d8c1709fa14bc2b584c50c7a1ec2229c09507b90eae0028d71007a0e6c74a802f196e44341c88eb50b3e3abc2a7854b0aa2153460c8c1b182e13f42b584d7098a428c49b439b805e11f41c790d7075500f601e8e4b079a0f2c1df8cf91d5e399402d826d006a022201ec0051ae20e6c67c83d1078e3abc73285ab0b961fec008803d077634ec26180f51d2a114c1d5847321b5114e2d585530a9a226444684350cca180c26a90da873700dc1cd43ab8a9e154408d8452873319cc2174005800a392c1cc80050952392a004c5530aa2011402d83ab1cc900162a9854f0aa2153401f8a4b1a76252452c8eaf0b3e1fac67c8673085e222c44680070faa225c43283910006001400483dd1cca39ec1c2805b014a008409481271d2a377c34d84588fd72964757825b0fd5296601f90fd0afa094c3f58cf892930f341e583bf129233e2525ca4b19f229641e583bf12933abc732826d129129665258cf9005a00fc2a9854d01ee10c452c888d04da21949068eae94b300b42a9854d14b1292e016803f0aa6153452587eb01ea094c52cc431111a2194886889f1d691fae01f80291496154c2a680f90fd601e40258d9b0862223443283ad1d5e098487e47eb8aa615343f5888f0861292e1e883cd1d5e34fc725427585220c9414d82749063088c4184a45842e3e4a516c6c70d9a136a489c3730dde1ec2477c65712250fde3e89191087a0fdc8689077019a22ac47792fa945302bc97a4a238cae1a3434585cb136643ec845861d015e0fbc2ac865706ea41dc8a886ab134a1a9437887350d5d175e21d80df212e019603285d6943f17ec2fb859694331bb43924a17942e3134214842713ae29c46274a1788322854627842b13ae238c0708797082928563e886550ae607ac20a4a0f800241da506c0151add282e832825094034d5c41d81ce93f73f3c7e883c91db1175e2eb83b893f30ccc91449c78cae425c4e382a693e3163c2c4860493db0064071824f212d27a635c90b68d4b1aa435287b093c71bc43d886a909a1274e2d887fa938f038c14249b3a26e172c02f8065212d26c61358154935b173412749a7911e219a4d2c69f0d3a1ec24d1c26522b1268638d8f60933716dc36e49998e660d024c8c14d029e43ba4c2c7cd21a1259e4f8834b138d112e2ac85570ab62f9c5f4844b17c91ba637586e90b2d25963e691670dd21b1c392496383f210524b0c4370caa25663e8868c92af0834915495588321a324a5c7c70ef104be10c843b01c204bc0884943843236dc4a0c777039d04be097843b01c229c432a88750f921a2c34692890b96473452e412f88760384097493f81c241dc3458d3310e90fde06f83f6859b0b3456782b91321174e2e987b0926f23fc30146e78dce400a166c2cd0576261249aca5d0e6244f43bc44c1a33a0aac33084c0926700848778059055524ae49582cd05862db2498c2af125f26741668b44925b24b45868345166524b61aa8347178124ae4f482c5134524a61aa835d17a5249e1628e80924b161c962439980820e62491c62307d124863cf87930d0d246e3cf8793122a1a1a48bc5fb0bee43b248ac5f90bfa43b203ec07d0131244e30087cd0d19171e2e391609027071c409450d8e621432212c6770849055e37c81569213193c8d9416b8de205aa482c7312065240e37c8eb091fb0d9491944b98aa612e2477c031020a23ba47cc031064d1016202874491df468c06548e3843a15ca464c1050d11231600a801b0111230e02d874491732c6c11a8af0915316c494148a58b9e101c5be482380b2208a44fc5b30459221e33d810e910b19e4087410d843a10e4086485f81be042a2e8c5d1049520c630a883111c9217655b8ac11406493456248539d760f3c79b484f9d820f04761484b890211d478b48438536208241ecf691eea11ec7b64825823611f47d648238ba20932410c2591c35205e40b848708fa402a40bcff908fe3fc2409c039093645da408c0151d251b1634a86c48a83118419d81130a82017a407c3490d2520367f78ee9079e401a404c8091df23bcc1e58ef6901320241e883cf2035) (ReplayFast.packedGroup 6 0x335c68d8579052a18ca03cc159007b4a9c01b80050006001c334862b0b3a176c2a8854d083238e404f87531c6a01e42618e2d007a0f4466b88a518ba315c62c87cb0d0900f60028003000e1d4c334859d0016154c2a6842f1122223444988b311b623542778631090a15e46a785ef007e094c1164037800a000c00386690aa6153401b92a7007a389a01bc0a5000a000c003800b078a0f447138e5919ba027c01b839c814b00140018007001602941e283d11c4e3374250839c814b00140018007014a1dc471340a5800619a42a9854d007b0ea4439888f085d001e334862b0b3a176c20c83cb11020094445888d000e21941ed90a5071a4434475848108f6008c016841307c60e3423d848111d6153401e80a51d0e252467240a5814a0e1c1c6848111d6429426184311ac233ac094805b004110c62a7855109f6315201ec47b007a39521eec54f0aa230aa1edc3c50751039e26d840f082a02940738020871f186c2cb40038006002c94f415980164ca2001c0bb000a16742a7855102b2000c1ee802d071e11441c88e771d1e218c1ed80071d3e0ea427d8e61098631521eec0bb02b2000c002859d09fa34d474783db1d3e123c60a8487102635aa1edc59d09021fac1c643ab81d602121c7c02d08a621e41c84003801600142a9854d08320e3c0018431085e03ac332863f0c16164c30d83db019244b41d543db8a9e15348d1890518bd0eae2ce85530a9e34741ed887b0faa21c4431869a800716742a9854f1116223400387d510ca0ea41c888eb214a0e340118003005a120423d83dd075618fc1f184910827104c6924491a3120294875812f018d104e24d8d19197616448e643e39a3a39bc73588131aad0eae2c9861b1cd6393c56b8d56871f00142ce800b0aa6153c2a686430c82182c2c9861b0cca10bc445888d000e1f5443283a907b642941c68e4f1aae11ec56b8e6a852f154c2a7809d0c2a0f8a0acce45017605646ba8d14847318fc32186550f921cc43d886f125ed0566005854d1836154c2a781590c32185c30d8c131832104c3ad912c82b3153c20c863f0c86468c60c8239225903de2c7863e81770f2c1e2800b07a24a7c7138cd7012f016c01a80971bd1002e2dc800a815f130c72e40798c1a02248428630806f124472a40258aa61534044842f111a21ea005c5b3075601e400280370aa61534722800b004a222c29340258b121f5444b80891c5a49e41c78e34801701e468a85ad00f2391400280370a9a154c07b843111161f540448e2d112a1fe444b8007075616242a78551083238fc33483a91c4e252466b88c1004a36ac0578a2f1c6a1a541cc845908e611fc00581171a9e02ec0ac82971c21252660d8c1d114a15ac34243ab80f20eac2d68e3e875701e4002858b006e38e41d585b31c890eae2a9854d0cd2027c2178e351116224400388b3075213bc713848515ae353a03cc005006e166403c83ab0b66252401789a309020e3443187eb112e0e624d1c58b0b323a7c6b0888111162234003886507520e3472c847b15ae3a1a4a4c5b3006e166422883910fd7218c4328007111a0ea44408e8f0fd63982440c5530a9a19a421747eb898614a62a88c16875701e400280370b1616642a9854d075600b4228839110c6219400387d5111a0ea4229842f0cd216cc7478e611cee13ec261848f08d10eae00280370b320eac27ec47b07322274434838c875716cc002803700f21fac28885530aa215341d583a909fa121c8528865111a10bc3348e8f1cc2130c2478c48875716242cc85530a9e15344398007111e21f4431842f072219a400183dd075513f62c585530a9a13f421786691d1e35ac56b8e6089fb162c2c485990aa6153c445888d0faa21941d6839100060f7427e85291cd62b5c7274529838e162429447eb8b1616642a9854d0b6634d4334842f1116223400388650d370ea4852838d08f6126a294d27923163392254c54f0a9a14dc8d18c5e88a7154c2a7845280f3001425485ad00f113f66ab92791ab9126e6928cff15ae346203cc0370b3233bc24d8e9b090203e403c449b8b3200dc01484511d16162c294849b1aca121c24784fc8a53154c2a7854d09f639cc475886310ca1f54446808907ba10c42178ea9012a03ac3328d2f019214dc32044a9800a00dc2cc84a90b5a00d42948473090e11ec6b2927b1d1514a62a9854d071a219444685278cde10ba27ec54f1849126e24d914a89df153c2a692ea88a311ec22844a98b5a16cc75444518726435c1cc43ab9d3e34d473b92791d1d0e662a785510d2a114203cc5530a9a10c44d3838c806f16342cc85870a9e152c2a885ad07320f341e583bf19de32d472e8b7d0582016c83f84c31d1611ec34a8451113a21a41d580e1072a4294011802d1aca34bc03c8036875702140118394873316b471f83c507a2389c66b805b07320e6e01a8084873316b471f83c51c4e0f4466b858720fe130c71a869516fa016c16085530a9a03ac07083990ce60e6c44c888d08690e6e2a7855108b2114408b811b08e649246a74399995e16342a58219040200d48f1438f8d2a153c2a8845908a2045c08d847304c741846a7409f8a9e154434a8477013e13bc22840f5838e45aa04fc54f0a9a1d4c23b852680f3028408186de807b12042438e591026354a01bc0210206048a002c0051c15)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8e01183e30072134c26b80d281cf30a42a98419184628cc10f806901f246ac4e640d381ce002c1cb8003000a08e40ac83a901a6045c60f43a9948e1af451341178832000c005855301a6311408b83e713c2038410e83a904ce044a1f3c41908560ae46368bad142a1f4451143a981c249b4844855d18d908e6001800b0aa630ec60a8c51147a285c1d8821f0c0601cc93689d681cf002c1cb8003000a009471f8c1518a20ea451e403980164a7c005838707c615340118003000a106411c80390826154c2a68c410a9e317c1f383e300460e1c00580050a96106426184650a0a116c2318c4d09b6056424084151ac232cc69481eb01c2442c8fc8cea8073154c2a68c410a9e317c21784c308ca116c2318c4d01ce056424080391ac110be2a684138826313423d84811d0d104e2a684d5096a290c634813701a508e6002838700460f8c2a9854d1882153c62f83e51c7208e4722875318d61cc43bc87c90cde319a11cccaf0aa61534620854f18be002c2a5823887c715342a88c570832000c1ed83e307db15442948c4909b2316c51f821f00d201cc8d589d887c70f6c01183870006002c002854f0a96154420c8473004a0f8c62a8c5b182e0f943e787110ae6238c0f689d90856316432a8a1f0e6a1ec21f1c47322310f6e2a9855118790eae71f83a9879a087a0acc487090a38e208bc6070c0a172c50a40d38f1e076c0f1878701a501e6269854f00f232345268c25043e01a403991ab13cd010672e83bf1c7d009674d8481090a38fc6b2804120f9008e011854f0aa200f40128c54807b15442a68c56804b008c002852d0a5e15446248c5d0d7e2f62011c0030016153c2a5854d08320094011803d02b20fa41f7801301521fec71f8caf0752105408b80a48753153c2a5854d0f2e1e7c32a8937071b135c62f415980460094131403d804600940ac803d04c702b41f7421f8f1e076c0f18787213d071e3d2840709a10566011854f0a9a045e2b68c5e807b008c01283e9007a130c20c811703fa1eb420a4117807a131c012854b040202a4517403d80460094002854f007a12941f4811708f6312a08bc54f0a9632c40528e55077e3062052c4cb0812080201ec0050046009401e40798aa6153c2a68c7b09a631ca01ec54f0a9a439c1f780a9007a35742438c5f09a6312a01ec5a508f60e6444e8869177a16942a58cff195200bc100845109960efc68c4023804a000c00284fb09fe140403c826307ce0294269856d0ad6135c298803d1d1611ec1cc889d10d2087c0018e8b196a0e1c005854b004605bc1008409081613444f192f6804700142d28003004600cc22880bb879a33ba01ec387001600142a5803d013e02ec0118033022e24dc32a87b0822f16946588ca7079a114205dc09f02de054c26881270b96056201ec387001600142a5803d090e429460a8863077e027c44b83991962395420387b0807b152c655803d126d029613180050016009403c8501070e154c2a5854d0832029423984a509aa14d40e38399113222744468869017619941c683a9195610d404f8116875301e400280a508e6071c1cc889d10d242921c6c005014a11cc0e38399113a21a42528003043e01e205dc0030016001420c80bb043f42946b240bb8c06200c04f80ba838f029429a84d5094a11cc131800500f2169428084fb004a0e1c001800b08323a2c6ae802f013e071c30188030177172c05d41c7870e027c658854b0832071c08bc0eb0caa045c05d41c78cca154c2a68395134e10d2052c26307ce00140058003004a01e427f84fb070e152c04b848708f635747458cb1071a3a3c1d481c70072152410f87c901490ea62a68d25052a2d4a1cec66718350e3665883870a96106404f90a30c7612a48b54263806e00120acc6af0b2d01e627f84fb004a0e1c001800b000a152c03c8473265238fc6578e3508fe353c0ac856b09ae14c449b826307da00f632a803c84c7004c2764159800a00dc0ac80050016000c27d8079265238d423f8d4f195e38fc23984ff004a0e1c2a5854d07ce027c10f803319ae306c1e38e27080e1c7c272421f870e027c0b784d10b96101c38f860282b301e423984ff001600141cb8037195e152c32a92ee822f132c204821e80f301e404b853309aa045a04fc5c9013d045e2a68c69000a31ac35d8bdc8177258c49e40a58caa152c01ec8ff0079027e3788596812f1534626407989fe00941c38003001600142a584d30ad6135c1cb8e3f195e24dc47f80370caa00f68ee8596804b001401283e5006f154c2a68c4109a614bc26b8c3b188e1ae462240258c3e188c2c7800b004a00dc1cb86650006002c002854f0a9600dc003856b09ae180c65a8e3f0f621314625847b1d1500de2a7854d09a6317a012c54f0a9a317c012861f0c36163c00584190ad6135c54040258c3e186c3118003001600142a7854b083232d400384d30ad61a143d88c8b098a3a2c1cb847b1c7d001e2a7854d18bd000e03c803d006e001400180070a9e154404b8d15004a38b404f888b112e029471a869507321164239847f022e098a052c4c30861027e00386690aa61534217843507a203ac66b805b0dbd009600386690aa61534044802510f60f444468cd7086a016c01883aa812f01e401b80050006001c334859d0aa6153405d842f111a224c46d88d5012e) (ReplayFast.packedGroup 6 0x7f42a58003134a11cc001854d20c6165c2d480a481cf1e7426780e682a703840fe81f90a9610643d88153070a0ec4001854d0832034c2d785a90d0a0e720a9c4d10a06103a091c8d92591026e04481f9000615343d2865d0cb2103426883890d42026c26b871902a602960208c1a81371e9404481f9081a134400186a10712102c32a86590cba03840f9841901362aac28684f302a601045188a910a4a308204dc6550a9a0e72044c09b0112106408684730006152c2a680a50986132409188751836418c0c28719031e32bc71f89a5022e1a14722866918cd063e2a583cb1d1632d423a87b109fe3a6a0c2c54d000611cc8318c1b18d21b642a690d9181a152c0ed873114ba1ec45508373195e300c1e5880e824711cc04d84e501121e7c239809b014a130c2038419012e4bc41c28123000505e61e583d119ad048e5168548814b000c2a684190822105460d9063014a1c64020409b89ae11cc001809b0db102be78283d10a75026e04d800308e6022483184d708322aac358878f03b6078c3c3852f015e15cc0f3815b098610540528a9110ee28c204dc00308e6022483184d70832048c04d852f0ae6079c0ad84c3082a029460f409b89ae026a091c4d7083202bc04dc4730db2000a044c419021a000c2a78089013621d420886590caa0e14261800709ae054c0918c6282a716d42cb41238006135c27981230a9e054c2f28c6082a7000c358878f0a9e076c0f187871c7e1c0c74583cd11f611f440381791481026e1c38089083211cc00190630136130c20a84db0b520104091409b800611cc831809b0247153c60c410d8cba0ec420a409b821a106405284150762026a052c0030caa101c279804180820f2c1e28e26813706142398089021a000c2a58419082a026c1b980a5252238fc74583cd0245029620c84150992152c1b987b10c460ecc0c283cb07a238d466b818f04c6029204dc419082a0ecc0c2810d02a60f2c1e88e3519ae026c0c7c56d043a38e404284790066353a04dc419082a13242a583cb195e1ec431185db0996022423980030a9e15cc95e87650d0a391439f86692476294c64f8ab11812026c65041538832105426480890006152c0a98caf1c7e065c3d8415388321054264818508e6022408680030a960f340c787b1032e3a2c091ccef08fa11d46b28e9b006615b40528123037a054a0cbc623070e16a42cb418f83da32d42b985a90c064af484d418588e61394086c54f0a9a0e32044c0030f1e153c2a581db03c61e1c2a68089030a043438e8719195a38044d283c5080e37ba086c10d027f153c631410d8f0e078c0ed854f0f1e000c358810d1fbe2902086c54d0f0e078c0ed854f0f1e06142c5859308e61394520813708e604fc00186b10f1e153c0ed81e30f0e106438288fb100e05fc4ab806907a20f340c7898121ce04320c7c21b0ae60e5c87390711c7e37a44d081cc8113106484588750caa02220c2cc2f09ae28dc6198121831e2f32044c0030b16171c2a7854d0112326c26b806a8113000c35086a30d2219cc2a785511ce63764745812108b2226c43e8089052e114c7548dbb239234ba08bc3870b5e0e3a07cc1970041039e0f984090a1d00de60c89db08563182012c54f004a30642a9854f085630fc07089da804b153c6304023a506043a001c54d00060094005c54f18bd001620784110f4a07e42684003800a008c0128003006e0e2400580f9007900de2a8854d0832103c2618c568007001401280230016106401e80e7070a045c011879f25e210640028025007a039c2648385012e00dc3cf851100060094005878b03be076c2a68aa1181a136c3578bdd05a206141a783291015056620784110f3e482a04bc5070a121e7c9084037833a46c2002c5530a9a00946204003804a008c2a985510a9a0014001803718f231d4640845b0a664bfa01bc037004a153462684d50832002c011800302b2000c0128f0d09ca0014011854d0f3e141c2998c6a8007009401180030aa6153c2a8854d0832324463d8c8909aa30bc5288c9d03c201ac43a4005804a00142a7854d006e025c64484d5193a1aec5fa41e18a9a153c2a98c7b01c227cc039821e812f009401b80050aa6153404b8c7509aa31fc35d8bea812f10640058023006e025c0acc40f070a045a04bc00b004600dc3a08003000a153c2a587970f3e1eb432a809709aa116c49b85071ce63a2c25083991c7e18f44788ea8812f009404b40f988c6136a01bc5510a9a315c012c0230aa2009401b84d901f207840ac8c4883c31064057855118b9056600286bf004a15445ec40f9804a03e2057c7cb015d00de01280050aa200dc07c852f0a5a316c62e86b9189103e62a780398aa2315201bc0250a9e154462a8023083200dc90984bc806f0f6c012c4d70046002c002841901f21f2c0128037007202be29781e10a1900e62a9854f0a96254461f840f10ea13241d881fd21da1ec2012c0390016134c1cb80f9000600142a780251c7e14bc23d8c191d160efc05740378aa6153c40184250caa11ac01b8c3e81f300e426b800501f227a46384117881e21d426183b103e6034c28740f98d7242f2073c613081d034e39a87390b2d00e601c84d709a6000c20c80790a5e14c4628878f03b6314c35b8a9a8073135c2698c510006134c26b80e700160e5c11c83ab1479)) (q (ReplayFast.packedGroup 6 0x21d2105c20b0a2e159214bc61d092d01d600f868680e301c403a898300ee25b203ac07500e6280a038cabb133a01c450842798df23f0211cc3cf04f20eb211bc82d10660b3a10fc62309fe0fba10dc0a908060faa103c29b0179079e2d5932883c708ec15541e1865642ba0efc37103da07d41b3894106d1076e2ac91dc838f05c437c90af062608ec19041bd843207420cec4eb021d066e1e790a8832f174489a868c831f09fc05383ae830b205c41e4179826620d20adc321062105663d288230621054e734835d068e303a09fc5a30b3e169482e41218c5e313a08bc3750fa2195c3d8410d8dde0c3a07cd1e30399039e8ab8686817b420c11b40bb86e60dd457582d315d9026e01581a9017902266f389b101760aec1b8837501120a042c9837304fe00741738dcd0136390c6618d13052a3d2c715837f0c16092411087ad0f3638f434385c31b32166c5938b3505aa236205dc09b1c8602246618d13052a0dd457940898136390c1b8837306ea36a4044828d15de2bb405d8aeb24420b4c6e640bb8176383c1b9837515da0dc45778d4d01ce37341698aea81cf1e8c1b8879b06e60dd46c092b51c6639241b4836708fe1de429f8af681770dd41b88aef0f461e6c1a1834b064a2c046e692b50ef5026e1b8837501362a1c6d48089051202be577834515d5026e707809786e207b40fa931306d20d9c6ba89408113092414d8da880f31c648c6403da54e38ec05d8099007a01e404d8cec807b00f405d80d7254e38ec239809708fa02bc752403d807a33b442d8dfc80f7088c0498562807b02249538e3b017602642cf80d7005e0e4443287d910c641ec024803d00fa096411b8d89057a17ba01ec86d0ffe4a9c71d80bb01ae1d442aa85591d4a00f44508dd5268e12d426e403d8176026406b808910da1fc49538e3b005e00f409e825b00f500f6752803d10d2233405d8099254e38ec2cf8206817705541358dfc815f4c8474440a58ab2156c002409b87824d6472d4097890e11ec6988d62811315642ad804b009a146a03cc5590ab60f3c1e18099000a396a020c47b177a3d94362403d8d2e1a546ea93471d1100e63dc910f10b242c442b40378d2a115a012c6d10d92165a003d1570d1900162e583b48007001c00184d3006d000e01280070006106400291a30db10016012800500061ac43c7855303b6078c3c38a99147630ec43b8c44806f00141ed4025800e00142a9855109ae30f2005c19b01f1001e2a9854d188200162a6800b0f0e078c0ed878f000600143c980070e2e154462b84e50d62229c01c400b800a1f443e785510832002c23984d307da14a462d85e518b1002e001803d0009001e003854f0aa2315400287d10a9e00dc6188037000a1f2c3e880250dfa002c001804109a61b52020c0030d621e3c2a781db03c61e1c2da85a9017601a47828a52806f00143e580250dfa002c00184d30daa16bc2d4866f0ce63aa2012c025000a000c2a7854d0e2e3272012c0050f9e04fa005c00500161f2c3e780030d621a8c012803709a61b6201bc78f0a9e076c3c38551192a324c6df854f0aa20d0c1af834b155e41ac608400b8a9a002c012c041000a1e4c00186a1004a21fc01b871709c90106002879300061a84012887f006e00f63e787cb0db100de2a8803d09a600dc54e403d80061b24358878f03b6078c3c3854d00732a845218bdd1fd631a2012c0030946001400187170ad61392002c54d00720014001802509463132012c54d004a00e40054025807a1064012809709860562012c03d007200940f9840b02a61e74262850a804b0f9401e8039000a000c20c810d00821e7c34f83870006153420c85970b6a16a40128c4d1836319c36880bb18d201a42f2821f1485010601c80050a9a313401e854b0832116c28581f103ea071c3d884c9082900f601e8039800600e42518041000a154462440418072000c25180050112153c26b8c8d184a293400186b10f1e076c0f187870832010403c408989ae00e4052800280830f447824039800a1064471803909a6275c01c84d709a6001460a80030d621e3c0ed81e30f0e28f462880731e0900e620c88e3000a000c358878f0a9e076c0f187870aa200e44f58a4f190a0f7426c80731e0a324a01cc4190ae6079c471800500061ac43c781db03c61e1c2a880390a52312451f807309b23c1462d403980061ac43c781db03c61e1c2a889e512ee136424989cf13de056c9318967015d00de0f187870aa22f641e98a3e800b154401b854d000a315a01bc005006e14a4002800308e6418c20c854b09c21c3c38c8041017641fc2c385910cba1b74398852f0f6207b42b940378a9e00e4002c54f0136001400384d718c5001604d8005000d00962d785a90d090016239800320c600dc20c808903d615cc28886fd013603840fe81f900061ac43c78787004a176c38188fb1112039c0908005077e33743f18dee800b16a4358854b0912112426880050f3a1a7437a8117213624da090c3cd078e389a073c78f0a9e076c0f18787024228da012c0890832026c4888024806f02240f584190ae61bf404d80e103fa11cc001854f0a96103426489a50f624af43b286d50b521a1401b40bb82f202ec71f409b811207ac23980030832026c26b8573014b14bc36c409b81361064044815301ce103c1f283870dea) (ReplayFast.packedGroup 6 0x4cc40b0851103de07dc2ab81d1026e05ec63287b706c505ee09b93310ab61454623821102c205ec40088a3217630847d781ac896714443d0879903de07dc259877d0c960742259c343036e0144274851f0c0212ca28fc5550ab62b8415f88ae89d34c642888b9f09d11476288934e8a273ddc5e344e983de07dc0aa911d0ea2073a259c7ab0f322552257cbdb0a262f5a210c5571c2e384c2578e1880a3014409b85550aae12cc89284e90c061f140768181266205842ad8363188e10847ce436384220d8c2c144e98aaa0b145a944518aaa155c2288c5f18d6146462644b380a203bc255851100a21e843cc932e88a3114428f851318c911466298515189506b60b0845081db4cd452040518a2207bc0fb8051039e03b453482c5154503b628881f703de01440e781ad0aae174c29080ed0aaa156c0d5843f1a4106b628881f703de01440e7844d01da15542ab855b18be2a840d681ab1a2212cc98787731a3e34f42738d27268e34241768bdc896703b428881f703de01440e78555154206ac2e98c670c9211340a387a10f321de469b86cf18d21eec259866b013112ce2ac855518ae14440fb81ef039e051c22686cf18d21b8c358855718be152c2ed849310a213a4693444d8aaa155c0f28c6b18be147455041e5889a2a9428a8a9e81db14440fb81ef00a2073c2e985550aae156c07680511a02035c2aa8b53022a169c31f861d1a71045614a8d6c80a314443d087991aea181c02840ed8a4212ca028cd7500a235b42aa85570ab6449408a86030c5e311c21084b280a314446ba80ed03ca060402885550aae44949a3911b0b5a026433585179bba0bb475b444d8a2e148c63241818aaa155c0c08be283cb1e843cc80510ef103b66ba85570ab643cc28887a10f3203b473c86070aae156c8798555022a4494301862f188e108422640ed9aea17d407685550aae156c2738c6118be30fc5a8842103ca3194317843f1d0907962aa855718be156462a85110f421e643bc86b10d9e079463140ed8a221e843cc8e9101da181e9a487788c0b15542ab8a8281db15542ab855b022a4494301862f188e1084076460396a214545ac45f59aea155c30185f526923a4428887a10f321de474b8753090a314a301c5570ab643cc7368479169a0b1462745f589ce11e4625452188422a8c28b8c60828f155c0a385f50a421f9a2faca9f0a262a6a2f9c5930b1618fa2e9c5550aae156c61f8c410a2e2a622e8c5550aae317c55084e7035a386220dc2bb0835173e2aa855b087d171e025804d0085170600892e28b6b1a5434b849d9c6e4d1c6e741478aaa2a842aa849d189904e60a38138802f0dc42aa87cb0e66005a297c52f11c516ae82890b50499169610787bf1ead127e2d6849e8b4300c436f8021020602822cbc11b08fa11520c0c18117b9163694385f080c7018c35945798a62073a2bac2332286173403e456d95920b0c06f898a893f09ac8814277893e4a4a11bc28b046e09da22bc11b08ad15ae2d286c30b4223b22b2c7a50f2e1c922b0c25d1aaa08ba2aec5f50aea17ca00bc5cf0ba5001e00b80068733005c1cc4389802e0e22208c0170821154600b9218804b005c01240d3802e034a04fc017013d039e00b80e68017005c00540f9802e03e22a6c0171265152600b891a8a6b005c4c84533802e4792298c01723c514b600b89148a53005c48b4527802e2592292c0170dd1146e00b91b48a1f005c50f450b802e19b20ccc0170331142600b91e68a0f005c9304505802e4382281c01722cd140600b911289ff005c88444fd802e43c227dc01721d905a600b816882df005c0b74021802e0082279c0170b2d10ae0fa842a83bf35d40ef44ef8cae078a08bc555022d000e0018df689db15447d844eb8f6a2e72092d0fb0249136e38d86d6899f10dc8d144cb93320d9a263c5cd04ce451a070c0e11a0504766d7811d24cd12f638787170f6112a633c86811349056632b815889371bac2ec4491805e046c88b8392859b005c39b873b143d0b2616482cc891305c437c893c88d311a477983c9203911a61e183c11df111961e48fec88c73b9c1e08eec88b70f0c1e78ffe88b30f3c7ea44538dde0c42228c21111cd10d62cf81890b82431210bc53f0969079610b81e4802f163400b443181be078a217c7d1087a1a2a105c7c10842192446588bf041510ae0fb87b0884b0a6c418412391ca2344091441d8b4623aa1fbc65707ed07a60f881e903a1105680683cf1dd5104e07487828823161c2c885f701cd103e3548468881b103420e8a210b0229e2206cb85171a3e8c53b440b8d1245c4204c7d10881101e02d874688071ec428183e687db1db43b487b087cf1a9423743e585722b321f1c43b0d110f763b592d087b710f44ac43b381c210ec08843b18caa230a1d7ca4906250eae30b86190f610ea60af9252868f195c1a3439d85862af21ccd12f0b2e1874154433586120cd21cbc6170c3a46521c8cac114b63e8c563438f910624221c6c6a108dd0e2636386cd0b2d0e1e8348560843f087c19e438584d249da003c7cd000d029e30e80a6859707e415542c985960adc16489b4869f1a240358643068f1f243464345957a0b244cf432b9156032a04dc29101350ca63ca87a50d19029e0d38281014e0aaa173c1611f4a499a16ac0df05550b3e07086550876))) (q (q (ReplayFast.packedGroup 6 0x38646a58e250702046c351801d0e36128c948401d845e014468886271c2e02540d183631a96003c712838519aa009c08a82f3107e211435187ab03fe1e642ac81ef013201f402485c704b2088405e87db0532209c91682f723820b8c00e91330d0e042c34c422f801e38942db86a30346003401e87a103ee0cfc105ca4905c2005411783150e15003e0e480d705de0b9468880511b4e088c00740518076068c3d581ff046244742c4825d05561612007c5570ab2068c1b1820b2636072406b82ef05ca344470c811b0d2a0e0404c859d0092014440d82e919aa009c2e3800f013a22b470b42e98aae15640d1836304164c6c0e480d705de386423f8695070202641348f192326384c2c3843526be3852172c5570ab2068c1b1820b2636072406b82ef1c3211fc08d8695070202642ce804900560b946d382230126014440e881910c61f6c2e38cd504d23c6498a8e13154e388a028c5570ab6183c30a80511c450b960e480d705de0b949538e1285cb155c2ac81a306c6082c98d81c901ae0bbc3138e17012a00ac70c80990b3a0344172885b19a90b960e48099079e171c43287d910c6155c2ac81a306c6082c98d81c901ae0bbc70c811b070202642ce80490ac60884048830104b61632105c1151b960bbc6a241c99362068e0d18e0d039237941778d4901ae07ee2d691d48393072408a8dc90f5607fc2d681fb065a0554118826100260aac13f41fb839216b488d8da31a1a15f466887ab03fe07bc0aa82611afe0aac085829b051603cc4ca41c98aae156408a8dc9263637e40d18e0d0d2a0e042ad8099009216740e481fb01ae446c23f8d0d267a368c111820b1c0e4c3c6f992a70c2a37ac40e88631779082e0d18e0d0092155c2ac81151b924c6c6fc86950702003401e84ad10c62a9c3b88dea83f7155c2ac81151b924c6c6fc81a31c1a4a9c6f5847b001a00f43bb8e070392026402486950702446c6868aa710c612b46d1832d0462004c00a82850b260b920e4c1a30f4e1e643928e0d022a37240e4800d007a1ddc70387410b1202642ce80490aae156498d8df90d2a0e0406b85b908fe37ac0fd847f023616740248695070215542a585570ab60fa46f9860d214a218c4338897103a237401b894d123a256c4a9863109e21bfc10541fb801a00f43bb8e070aae156c29f81cb1a1a0fa45538df3129e157c43141c98b12068c70685570ab204546e4931b1bf2003401e80d70b6616e423f81c9039634346f58e070346383404c859d00921e9c3cc87250aae156408a8dc9263637e434a83810ab60fa46f98bbd0c1a21ac40c895d0d76256a0e4c557001a00f42aa8546834704546e486a30f4e07ec1e9807d04660c4467882e2822b068c17482eb095e072406b8d49001a00f42588114895f35cc25787508393003401e80d70e36128c8a441a383920bb40d18de5170238920d1c1c903460bb4706800d007a1dd452a41a390b60724006803d1ad226c404c82ed05a233ec26d825304ba3674273911b1a7a068c9538e4c846f0a6c3358236834703cc02581a289cf01242cc85b30b72145c726866b079e17bc46a886b0839136e4d8809900920bb41688f192342393428b83cf1af20eb2228c00d1ad200f20e4c45103923524259c9b101ad12be24f8e0c88db003401e85550aae11b2228cde51a96127c06b444d99f639341e18e668843004412643d3801a0f4c01e41c9801a00f40e4879087a7128c08a4383870600bc0148cc0870735440138cd886c7127c3a8436187920f0466c43558cd6391a1a6c5550ab21c8c27141ad9c5e189c6d641ab87e236c20c0c5590aae377498d8e9082f707fc2aa81ef0ab63484088842c824739f46e2866b051a0a6c091414783fe15540f7855b022610b4671413d8b3e00bc1ca4139a14a00bc93941158e324522076c6910d2a1a5c8a28dd281ab0cb46ee40b58e460c82028d30f1c2d00362aa80ed17ba003428887a10f3202d43bc845100a24a9c25a91d50b5a1d42028c00d0f321e8428880b50ef2113402881ef03ee03549b181ce81ab1eac3cc911b0b5a1a1a05ac511016a00342aa855701da317c5a9855b028e113455086d325324d241188115002600541f580d51a3e139c69341158356045205ac1ef03ee4a649a481ce801b15540768b5300a214440f781f70aae156c987800d0b5e02d409c8181181a0d3409e85930d42190c3b986cb03a20e0c210413d8aaa05ec09e8c0283031e840fb88fd25f60d020bdc5af0f5e1e840fd87990f4e0c3c18982330aea01f428184da827b15545a98c0d069a0b4c9408dca827302d4006855501da2d4c02887af0f4207ec3cc81f70f4e051c2268aa10d961dcc28183611b960cf42ba8c0d0626165205ad3130aae156498d851d001a155c2ad930f0aaa03b45a9844d15421dcc1b08d4b0ba2385a006c511001a4d3c226400d8aaa03b452187a10f3214443be83430aaa03b4006934f154100362ac855501da315c0b0855718be2d4c028813d030e3de4006867f03fe15540f780b3016a04444ee40ed81da174c2ab817b027218140b081ff03de1f141e98a691f3a0d5420c84231d9246e44bf417ba68227fa076d3190a221e842ab855b01da06045ea84af17c221841a1851281db155c2ad84b30c0603b428a90bb1f3903b625985570c0603b40bd83430ab630fc7558c1882f7) (ReplayFast.packedGroup 6 0x2d488e804123423c6466c8d170132003c3d581ff0f3207bc085868706aa03cc4df4041a23a0dec8d080b501ae0264026805119ea32f40208ce10c4e013c6648cfb04460a3c307807b0d2a058a020c59f005e003c006803d0aaa155c306807b023611f4068886d0ffe052c0cf81a90a8a33543a08775008233ea03dc37b001a00f4673808f09324d1c191822519f603b466f84870869014602680b501ae00bc1bd91a10132171c03d8d370136014473c8181012a089408c91390759026e8d0807b1a6e013405a80d7001e07fc0f7804f1d6e121c08580f31379013e2ab855b24ea013c009859307e101ee1a980b502460262028c02f001e003401e85550aae046c23e88f710da1ffc1f0814a809b02d404c80d7005e003c006803d08e6128c247804d197a4c8c69e8d2711ee21b43ff814b033e03c2026c00d007a123c2518473016a035c017837b23420264028886310da1ffc02686270136171c06a8dc11d22046c03d40d5816a02648d0837b001a00f4251848f08e6014443181150137012467d8ce719ea332434a84ac80a323dc5538cf4809b02d406b836301324684239800d007a128c026809b0236167c017837b0092003c2ac855b0296052410281a101aa33ec67a8ce10d2a2a9c306804110c620743a787430442251c028894481ab003c239802f0236052c0cf8343001a00f4251859f06f6171c1e788f710c621a441c807b119a051c75b8dc10d2a1b143fe87410f6a07741b682d901a9051e239812391ee045643287d9079e012468d40f191ee21a4466859f001e003401e85550aae12ec362409b801a00f42478473234202d404c804919ce3a441e78d7911ed014625c8042809b003401e855703de07dc0e685550f321e8432640278b221b6a007c123034601344d88099001e167c0a380492342094c04d83cf11ee21943ec858c801f01340d1800f034a07fc3d582ab0b6608c4009913313620264024800d007a01440e592a701e202442ad8557261e009c08a8e4d093a38bc6d6859d0d2a0e041458424828f068c02691a10aaa156418a84e28247003c02692a70b6608c4008800d007a1ddc968910702ea190c30581a31362069404882210132216c04d84b3004e045467d8cdf011e336434a8434809b15642ad804d02464da41184123809a15642ad8587076901360d1885b009a16b42cc813f0136003c006803d00a2072c3d581ff0f3215540f7855b0d0e042c22281ef03fe042c04c85550ab610b40a3817b1c62171c0c4404d834626c40d18969001e04fc04d800d007a01440e580270132048c75b8e631a6e33d4723859d009a0626079825b0335048e04c859b0092068c3d5813f02ea026c25981ff0aae156c42d822b0462094c12e801301220aac110812303120724256881d0c16183414181aa8393218c467813d1c520d541b08cda8247009c0918e668313012408a86950d6a127411c808e82c7166c024881d02c505d61bd837d1c51058e46c8d98827f00343b8803c813711cc5e2813e80a3003401e85550aae026c02884730a8504fe0d18363004e04542ac8557027e378498d9152827f068c259811508fe121c24e409b88da003a028c09b034626c404c80430f321eac0d189b10d0e0264953885b03fe07bc09f8cd906aa391c028810b1a2e0a5407989a880a3009c9538e4d022a127434a8381034626c404c859d009200ec02891891b5a38bc1468424827f07fc3d582330556068c4d8809900920d8c42d92a707061e643438027027e02f467a866b02c600ec02891891992338414692de82c7068c42d81ff03de042c17840bd84ae08ba04dc1a301360d3404c409b801e003401e81750f56026c3cc85db0d0a01241d081a3096607fc2aa81ef0ab6216c95381130afe10b40a38e85017a38c2091c0490742068c259802710b64a9c67d844d1c9a02f668d92010311026e007846d0bb618d2047c5590aae333498d8ce680a7014c110811b00920df42ab855b031210d44318d230c16225c2b18457011e0f641f88ce0804f003c22881a2803b0034251803c801f0454006803d001e007424c93471bc1007600781a3022a003401e801d1bc2374c1c28ccd0392026403e802702c6373a013c2590092068c1b181151a8a009c172401d834626c43d081f7003a0cfc00780bd254e035c01581230132068c1b1809b1d2e371467d8e4d22a60e0408d82230126171c89c88f68247216c0d140bd81321e840fb801d067e003c0d1855b017a09a41c2803523264c5469e85610b32162475b809121d6048a05ec7a103ee007419f800f254e026402481a306c6026c74b8d3d1b8a33ec7269153070200ec6ba88f70ac23adc4318d9d20f612b412c922d0d220bdc170409b8346003401e86a30b6e082a00ec01d001e068c1b181ef03ee01440e681c90132035c02480bd070a16dc03e822b04a6026c65e8d27004e01b468b82e58b3e11f4117c3cf1a4623da04dc1ff034607bc1c280510216035c04c8627001a00f41178ce719c2025404d87f910da0b94068c59f01a10b960b18cd8845f035c0d4829101e625f205ec05104e6068c0d78d3d017a216c67d40bd835200ac04a8e9702360e040d183630b8e02f412e8d9d04420a443f940bd8b8e00ac04a8e9702360e0478c8e4d22a6167c47b83cf10c621b424885630ff21f8448c401d801e068c1b1800d007a)) (q (ReplayFast.packedGroup 6 0x3d240518ebc84b73bec81880a384b60762030c03b01be08cc12490f50b0e162400088ab232a032c14280a300c201b20eec5b303b9093e80b900f090a3dca10fc2c31395080615f82008147093c2988169005501561ba80df047a015411d829f0146032c2988533005607448ce8181082e087c7a542e58036153216cc729054d0b06160802a859b132401742c78f3a1e4c39242b386ba0d6c54b41f781be0e5c0fb42b1858a277a12cc7a50f2e000403586170c7a0e24392415182a20aaa11cc35b152908be0d582c7104108960b9802a84470afc2b642218b5e047c321420ba04a0f3c77a4207873a26320cfc1db0a05047e31c87c9023e1d8c0cf42018586262a0ffc2c5184d07de57a82aa83df408c77b83c32035010e292804283bb0e5c31f41c9860a05d20d7c07d0c8506b61628cb8810b013c04241ab8096170c12d80290b3e1f5c2f782b30ce106961588b9a833719dc0cd404980920942050c0a1018d068e3e687330c721494017803d0343194c293419f809213ca0cdc5f90b4e19f402884f280cf0dcc10c80c1017e041407f816900ce14c4015418f89f61de20c4c7ed162905ee0bd899e830304ac0b9417b830205ec59d41818916107c5af417b88462d0a0bac07b05c5059631183f082c70dc4166802e823b04741e390a082c30244921414b80461a248c08d7d021d008e9ab85b10045052621391ca828f1f343009170827f0ea41e48e1e827b086403641398aa614aa02ec06100ba00aa098c13102723e2c2408f7c827311d423b8f8482631f747c740638ed6190a006c00d00c5048e00685a0823f0034254411b801a12f208cc00d07550456006840281e300341f340ef801a0fb2076c00d0669035e00691fa81ab003484940d1801a063a05ec00d13c502e600685768143003405040a5801a1a9204ec00d1349026e0068a0a810f00340434099801a244a048c00d0b79023e00688fe80fb0034662407b801a1aaa036c00d24750156006850480a700340984051801a4762027c00d00a90136006872e809300348a14043801a13fa020c00d0e1900f600690a2806f003486e402f801a1ec2015c00d0401007600686a51d9d003e006806307710036006805301ad0036020857d005600bc00e84190132059443388dd00860f543139311115a003c243800c801f00ac2cf801d008200dc01e800f1d6e0e14703403d808234341c28d3c806f01040d783851b45003e33490b8801b010c45693110c4e007420c802b005e02640b2886711ba013c01b800d00864c4400e8419005600bc04c816510ca1f642cf8049009a003c2f5856b0cd21a5c0c0400d8056167c006803d0dfa179c8a4848f1a4e36cc85c8e90806f010c1ea801d083200ac017809902ca21a4466886d0ffe218c44b859f009a0104034800f006d010e00e8419005600bc04c816510ca1f6443488cd10da1ffc43188970b3e0124026804100d2003c006803d00a2010c73c86690bd61bf4036807d06a639f48a4848f1cda00de08d86950e2a00dc36288250b2e08148cd8161233101b604c8257009d010e00e8419005600bc04c816510ca2234027804d008219cc12b804301220fd421980eb229901460278253262a0102027c02b005e007420c8051009e059404c4051809a014443287d9009a00ac04c80490b3e17bc00e86730131013e020804d009d0146020804f84da2b72026c02b003a01042ac855b077e0f2c9848099069a37c200ec0530ab2155426e802b003a02642ad855900824c241e0859f01ae00bc034800f001a00f423984a3091e04f47338e5710c621b443486950236225c3ff88cd0272165c38a80510d85007699b801d0dfa00ac007800d007a15542ac804d09ba11cc252848f00da356c6af8d73009e1a54680802d213101b6015800f1c1a1ff434a8df8809b1bf401585550ab2137439184730132035c024859f005e0e4c43287d90bd60104034800f0aaa15645e58bcf1c822892022c05904ce469a015c13f0056003c5e3402b80824d647148175008a39342da800f001a00f42aa85590ab6138c26e86fd08e612942478d511c6e046c02980990b3a0f143618e3111d2013c44b8d1708aa013401583a3074a25142b140538afa0102027c0b90081013604a8093035901160368b811bd5010600e804101de3344706800f001a00f43cc85550ab21e9c24784a509c637e46a484a10dfa1c9434a8deb014a1ff41e18df0803b15542ac801d09b90106006803d008a128c006803d008a1264020825304d6035c12e8091009a02642cf802f06f6088402481ff0f560aac00785590aae013c673847d08962fbc5f68b93089e0a6c664862719c20f5c8628394809f003401e84990b3e00bc02483cf017a348c23e871d251e1074748404581de010413580d704ba024402680990b3e00bc0248473017a33ec026804104d602642cf825d0122094c06b802f009211cc05e838b03fe1eac155800d007a1e642ac855b091e339c08d805306c2047c66f85cf076e4d14343804500323384899804f1991014e34a811b0b3e00bc02480bd001e0e4c0298fad0ffa218c43688970ffe165c38a8051840a0b9a026c13f0099013e1bf8221013a081a026c04103fe1eac12e82ab04d6024404c800f0f3201346ba868706aa2e5414d8dad0b0a162488d404d99b207fc00781ef0216345c07989ba8083) (q (ReplayFast.packedGroup 6 0x14400b8f1902a2028c90b80830392425c111820b00be161c87a819a8393005c051808302a2014478c81c906a60e4c42a41c9802e4472051c15100a2005c78c8ad501460d4c1c982bf15b9028e00b8ad50146014432b8689007622ac03080c68147054400b8f1910aa080c40480a300c3041c030415180a2005c0e4921701060544344917122ca1022041c035045a00042a882ab0036020a0a8c1c900a2005c78c88550406054406f90f503bb000415541c9802e243c0ee805122e21f240e4801704020acc06f8d8f043201820eec01710aa2b540e4c051002e3c6488e8150836307bc0d88ef5077e3bca0d8c3c7079a4062095c5b3072e190a02ac5b30c8501468d0801780aa0144095805500a2005c13482e6802f005c0288055254e06be0a8819b87260d4a0a8c29305223d4476283cf1eb1005e00b81a480a3015400b85b30462004c899805104d6096a028c0170b6608c40099133006a0154953825300a20eb419a83ab079e06ac19f81510cca26bc075810f08760e841d4415180a2015400b85b30462004c89992a7075a0eac01a8335079e2102028c0170b6608c40099133006a0154953828905223ae47968f31079e0ad412e825a802f015400b8051025709ac173405180aa005c1738051002e45c43e8868904ba485c8b2844080a3005c02a82e7002e014402a92a704ba09a490b835307260abc06f82a4802f16cc1188013025609840cd812b0b6608c40088261242e44dc00b803500a24a9c0fb83d9126104ae00b85b3046200d4009801100a24a9c138823f0256195c0a8820b0772467487d84c90c3a06bc0d3415180aa005c12d80550b6608c40098035002e09c411f812b0cae19940288375254e094c30e81a709e61cdc79a81510d02076c8ce8fe31fce3b8c7f080f307410546477834e8257005c2d98231006a09c411f801100a24a9c0d8820b07724be487d40178b6608c400a837504ba054412e921704d616cc11880350022014495381f7055e082c40487450772111c15380a7002e2492028c05502560b9c2d982310026014413081c90337243484b861d034e07cc0cd41c980a216cc118801104c2485c89b812b006a0a4402a92a703ee0f5c498405182560a4402a8051254e16cc118803506fd01460e48657025616cc118803504e208ec11f801500264c4c148837500aa4a9c4948637068e1f2408f84fb0a0605d43be81db233a077412d8375014a0a740d38051094e1e0c78f8f43030a11041778539179107768ca8e83227e069a0e4c12b0b6608c401a829100aa4a9c1bf81b183ba24c2095c29105260154953826b04ba09a40958f511eb208bc1e78ec4825709741ba85b30462005409581518cae243484b861d014e07cc32187c9039201f2095c5b304620044134825d04d60a441448055025606c490b87451b7a0a840a841b18b66097497c82a682574a9c02a8293052209ac12e826912620a6407580df22ca05447a88f591e4a20847624055a23635d42c480550b0a04ac0d84195a15e138a0c0c18106c20d541be83cb020a350a0c0c28905263f647e983cb079e350c0828ede8257446c2c480550b0a16b46ba92a704ba09a4095836106aa0d341be81ab06b504ae1448293042a0d7202ad11b000200ec45580c72236000445583750b5a16242c38d7500764a9c16a919501be08cc12e825f047608f424b8021032a015411c812b24821a1c408810709fa41ac0c0802a847320241058107058104ae88d85890002465424b819501be0dd42d693491aea08e41c08107005604ac163833c87030e1c06683df17a22ffc51c8c35152a1f144d542399fd23f9c3358bff186e1a3c51c40558076446c00088ab05aa08f4010825d04be16b46ba823912520c0402a42398526446c2c48001232a125c0ca80df11560dd42d68d7500764a9c0e184c102de00ac083821923120e0202ad11b0b1200048ca8497007622ac16a823d0042065412e825f01be0dd42d6858b269235d44948733227e1dec093812b0f8e01540158239020e3bfa1eccee31fc20f0c7f143d79d763cdc1e18f3887ab3f9477183cd1fc1044e0f681fd02250f4e48184e2878b07c40cc80d0876b046432143a980ca0ea21d6cf4505163f121d5cf4905163f2a1d4cf4705163f1a1c5c79b0f5a1a1a1bec35b06aa0e2c1e7837c874b36944218e1c83872b0c0e18f0707823c3a1d0c0290b3e3dc21cec9fb073a116476d439d87820f0c76e43958c861cb4279439387160a547a483cf1e890e2e81883cf203d0e1622f87d2837b14cc2714055847a14c414e88ab047608fc1ba83df043214cc0de80550df63b4c2b7802e87071494392420b88d2082c80c438190ea01942bf437f90a63cfa1bec28d1f950dee08c80ef0c850d8e7418db686c33f2c146903086bb0a241498f971fb23b7c0d58fd286b73bec1468ed686ab3f14146901e86a73bec14a8ebc856b0a241488f211e623ae40d58f2c8393072489f422f85260a447628f591e4a3d440d5c22f056a06aa158c2c305610d367ca828d1f510cfe7ca828b1e45096632f8258866b3b5c1458ebc864715948eb43018f921a1c000806b02fa1b1c2b242e785ce0a4c1488f4084b7096c14482911e510bde162897a85e708cc124807b0616046427942e9858640f20ecc2bf03b10b9e79a82951fd1096e79a828b1f75028e0ee825b052a) (ReplayFast.packedGroup 6 0x7dc06d838b00261a2421e84190432038401a80170686022c12d8511148a42aa000c1f701b60e2c3448013043200d400b80bf018206fc0c3911b223a05a42c380010136475c19740db83ee004c01a80171aea043c741888501b2363c34080db226616cc11381e5045608c4321837b002a18640ba834106d105d60ec8174802707dc00b8013052622d414640d983da07f4085401383ee199401a801704a60a44087816d1d0610f4149828d0f4a1e7c000806b0ca6194437e836f06ce1d04953823102fa0c041c4801100261a4412e8315080a0fcc13d80d9068206ac2ae81d70b3a234c26888cd09ba11cc360429383ee0a447418017006a221498985b303be08c40098015226608be1b78367045e18dc111807c8523005c0fb8d7505fa0a3634387c906dd09fe13f828100260a2e2c48230811747540dd808a851309c42d992ce81b30a2406c8f5885130a2c14a8fd8801b00341dd4283802200648f9823084f7070c14a808684b708640e7420180ca0c4a0fbc03503590766185830504e1061e08380ff0055011e9458e831b1e086483a858f013500d602381d9006a24348c8914c808f00d402381f7006a011c42a8203232a361c000865b0c7e061a0fbd191040200d487d890d00ca011c0c38f19230a0e741458086830f00d487d804700ca3c640fb4143844600ba092c019030d022e2c3800e810f049442783cf0f0900d612d81d9028645c43e687950cae011c01a827b008e096c045829d008e096c0a181d90d1245c43e680350f921f441ba80170212138c0b88283005500d632b8375002e458c01a83bd055645940f5808684f70aac0fc815a84b7011c12d827a85070cc41b4427b857e081a12dc25b03b2050c8b887c9002e037c6c7836e84b7011c88e4143808e050c0ec824f8c7208aa0ecc04703b108e637c84e283bb195c1ba87cd0a4a00ba092cf4d1e9e0f2475f4047808e07748b881250fa21a248c890fb088107760ee8047024a441400b836906ce089e3bb81e483ff120c09841ef8262121c82c41e583d607cc9a641dd808e0494486823f220a07cc32b837503ba1f244cc917100f6140a0eec1dd008e0494486823b220a07cc8b887930682075c3e887950cae475c0fc90fb00ca1f4a0eec12521f6011c4868065047608fc88281f903d607cc32b8375002e0dbc2d993131aea08c40e481cf002a0d0417181750d4e1f343e8893c839318640dec73709e5061e00882e482df076c37a84f2824b0494023803504be485c8b282310b66102a092c047002e05bc0924139830e04e20b7c7c922e216cc30e865706ea1dac017852504460d1c118831b0022004c00a8271034e08fc14e839903de076c2b884e2824b011c00b81250cae0dd48eb87cd0b661874292802f02770ccc1b44125808e005c0a191710fa24a9c1b78369065a09f413d812504e2483c119823d053a06f40b7813a837b0dd46c78219037904ee0e48135802e0d0c16189d112e604d44ea813b138105464f089750d1e270a0a1c5b325f504d65f089b70d1e25ba092c25d0636425c09a81f90b660c4c3ca91708243195c1ba8639008503160f28836808f048402380c5044e08e40ee8271047e4a9c0ff825b124e4a9c87d80172692072c0e282f7028624ac26c84d50c2210b4092857f02a1050e0a1824f051a3d9a12dd2a700d60aa407181ff0076031a113c04701be465417e8d8e83ef0e7414681c2808f00d412f8047054d031695381210472005c1b781dd04e208fc0fb91950552038c06281ff839224c20fbc06b0cb60e242b241dd824209746c382b0835707fc0d5829503ba41720d5cf531eb606ac76341dd9f72412c0d58f1c83930dfc14a8eca82df00ec750412182420ac209ac5e1044601ac16583128243005c06f816f024204d41b28d8f03ee446a09ac12101be05bc1ba801706ce09f409a803b044e042c087821d03ba09c4119823f04760a7c02184190391077606f816f04ba061690b82a4826b005c1b3827b0242037c0b78239046216dc00082d50466097411d823d00420614085821d002e0d9c198816d065a043c12d813508320ccc141848f03b90a0e00b8367066205b4196810f04b604d422f84dd0f8e286212dc419002e0d9c199916b03bb1de43e381c8830b0004195412181be04840b7c03504be0774118412181be005c1b7821906d209ec13e92a704720dd46c7803b05fa4d240e581c502de0b5412e823d0042014c25a919d030a04820ffcfb9052a3c9a090c1ff038604841628c8e84b3096424184851ff109667f98487202108e600b93130b660dd488d8231002a08b411c8259240e0aa40f981eb045e43040e74239845a16cc12e82d8845f0d9c1b7876f02ea2662116c5b325f1088e37b86f309e50856311802e8393005c1a182c5036e07220fbc589092d07be1ba827d066213cc01581db02e5072652b84f91945014630c8050835f1dac028419b814e0a9a0c0c4cd09c505be1ba828502de06020c1c3310156069a0c0c331005505461628f9d1869028e33a8f9081071dac3b7802e80a31c4c390802e802f005c0288083014616b487e90f50026060c1f9828304fe18944f8837101a9028e0418051002e028c0c18151006a08b42c4924705050546041801700a22b240518f19035d028e0418051002e3c640518ac903023f22051c5850b1243d2041c01702aa))))) (q (q (q (ReplayFast.packedGroup 6 0xb8e095868885830adc12982c0858b0a541b782670dae1032160cad31f46297a15fc27b00da000414c823484f701b400082c103e3106421e8b5314d22d641af81b6832f1f340cb91910cae26141cb917f20ee058c07141d9859e34cc84d406d800201b41fb9054835b094c15f868880db00040d6829504a607641a1821904f6106403582b70596464406f9165058a139403691590bae037c1299269024a43d46c7412584320414092913b0c4207540f8893c80db161c2c489ed212201b4142427b84a6086413d81ad00020a5445782b70596037c8b283df058a044409188c8857f16cc24641ad8002094c0d6843d057e0b663e682b2835b1f340ec800104a60b0420c801f06ee0adc165919101be4594162841122e2451c0d68d8e858b4b4416242cb95f62bb45048af100ee365a162c2192322037c8b289ed212201b40d342c18f9a094c15a82bf8bf61232091c4c702450ad600082b3803e1a3213dc3b314e2101c07041d9800209ec15983f703b10ace13d82b3046909ee1298001062e1f3415a843d24da0fdc0a58197057e243c13d42bf84a6072c487810e856b000415a42358002286c5c28b250d1e08cc11a916515f50ad615a82b38002417c42c880514260acc59c42b594362c945c3815f0f723b2403b8b428567205458e42b1813a4a42157ca7706be2e32150cb4709d62cf214fc15d02be01b449d8b2a853b2c4c1ab8a72853342045c342958f7e1ee45c642938efe27f2148c34b16590a3e510835f13f90a365a4835f14cd0a2e1ac835714f10a062bd831284f70f5445c8f9884e72d8c7bb8b84845f2d1c11786e3167d099e58b8fa314c1099609b80f884b7132c1b741d995e62d5c58e81d9142508be5a3860914cd089e5a38693163508965098b531d562d2a10fc1b71685053e233814f016105a60e981d5006614c2058c1f1016205a202fc05f001e06fc08540078f9a0ca400385af0e4907de027822483d72b9c5038adb249a2b8a0b1c52502c507961c4877a83bb20340ebc1d707a20f347fa41d9846a1a3a0ebcee507963bb20e4c48909c5071e11582290b0e10820dec625050106b638887cd1986058c06a8625092d069619083d2810f021c1ce828f038506161b981710df200ac19c802e80270dcc14080d10c4a004a076c0ed0309067e2e486fa8317090c086413b8f921dea09acd75021d048e19d8233049208641ef8122813f18dc0da809f09c1043631b863909f6050a07ec91f03b1039608c8220808f364c02340c389ea1224235404982e21be413c818700fa15ea01ac233049209441ee8048802f099c4644001806a0ac40cf80c3000219dc33e85a7002e03f409a9105121a07e407285cd22b226b417989b1021904d630e81350ed604ea09ac3750cfa169c0ee808f22b503f600085f90c02067c06186770cfa19fc2d3801704c2066c84b890d04fa00dc0f584f3013e03f42b984e28207169c32140fd8b26169c96e40ab81561002071c285138e17344f640c38186055400040c3818600d415840c3800215f40cf83750002180403581350fa2005c07e8265121a425c07189f9005e07ac1de85fd0186040c37c822304fa0d9c1b4853d039e14d42704103800203f4064c6010635030e1ba806b0fa2005c486909701c627e401786e121a210dc8468273019e00d400091810192030c77e8a0d0eb60c6c37c82230de61384238827d096a1ac408180350002176c00b8343148e1c1c479884d058625e43958970820700d400085db002e0d0c161853b13ea27bc4e4820f0a9e1cac0c587de81fb04d40cf87d121a210dc00092a7020626cc01a80fd043d04d6000826b033e0004300806b09c604d437c9208826b000430084e3096e040c0cf82990bf2094c01a8261212e485c02f92a701fa04d44379001052a3ce20cfc03505d106160e384e2806b000401a8154830322c488d41238b9a026a081c0010bfa446a05ec4811ed100d601a8001020602f406f857d04c20612081c001020617fc88d4103817a0004035826105a902f601a81ac811716b488d4063839649b427181bf038a02fc060821908c215040b080bd09ca0084281845f011612d201ec67d248620442fe8601007a018c936836b06f613340914063a486204494d867d02460604031403d8cfe490c40885fd02260cec01e82d5239208ba01bc371005e00dc0de403d8cfa17f42fc803d06da14040cf403d839200f404f86f904a209f48c84035800217f488d8034819715f4089833b08c2058401d8541043244dc00480ca81b71e7406d4063807a04640314035800200d41309164806b069401a810f087600042fe8103257644da081c0350002043c33f89b1254e03f61eb82951fee3bbc1e19000806b15f4000c001121e00d417481e500d6000403f81f7002e075c081810501fa1a343cd87d10f92138c0ba836e83af0794035800103ee00d40eb868907161a1c20c8109020210f43d98227078a00ac0ae800100d200d485591bd2159089e0f2806b03ee075c00b828d03ae079400081f70d1210f427284e300d61a1c3c9810102120f8c1c5808100fe142427e88a701620a2c1f441e583ee000404082691e6607668f8832283af47c400041aba2d21c94377825082eb02fc29940db8c52088a045c09d245d004e183802e800300d4174800101b64a9c01a801304f60692009c0011d06) (ReplayFast.packedGroup 6 0x190c06c8050818322dc44188bb11ea201459b8b1915de2cb459880ad827e242203fc689026a015e02b821d02120864000807f01331f24159407f80660004134839080af01a4000805706e6026420c843b087a041408080ad011a0c54509807f170a2d0c5af8b13041e1efc7d3858116ea29cc0b88509005501fe040807f06e601a400080c1248a05740158069248a05743e4800100d601d431c86370446066414040c1968e2f8413987c50b020d0c6a0826514ed02b61b980690066000455e83151426027c3df800b16262e1c2c0835914e6360c284815d0055002e04f87bf1426020403f8069248a35040ae81370056038c07c8199001601841a880c480730d6401c409f968e2f845c6835904e5026613483210f9a0ad2046c03300022af203dc07b02be2c9449c8b2a80f705fc4028859052a3d7c14c837880ef023438e837b028a04c2036cb5b16d624b47bb405784d2015a030c2671625015e03480330002280c55b815f00ae106421e8f5f1581015e00082d90639015657d8aff0bd22bb2024c0ad07d500ce12980330cae071c13d40338092018421e843b00aa00cc03682530002015c2ed867f22b216a40328b5716a6284c5a58b390f7a0fec7bb8b4f068612243c04057809200cc3e4806d06e60004343810d048e4152024c061087a015401987c900da0dcc02b804909c5015e036805500ae018421e816d04a601da030c25300ae4474087405780661f2402a806d06e6094c02b843d07ee14bc0da806110460ec4270817904f10186936843d0f921a343459077013e03ba02bc05500da094c02b803100f61e9432b882300c101ee02b803104a6000492388c50a9a415202bc05504a601b402b86571046069202bc05708760154129806d0066491c3e4827b00f61a1c4f88045232208e403e828480f7094c03286390c6e088c03e84e30642078202bc00100aa094c03680330f920c9c02b868d20ee45641044033800200cc32b905480c30c84480405786420562019c25300ae015403089f1087a01b41b9803301fe041c04c807b232203b424b409984a60692019c061087a00cc000807b01be093a03dc00120a901de11c815a80c3015c129805513e2040c2178033000201841ef823480c3015402b825313e2040c2178033021e11840368373067605848d381a4804302fc06080208067015c02a806d06e6094c000827b008a46441fb80610d06041492389f11bb608e41428033005e08d419c83331b6d018602b827b008a037c1fb805904a600043a38111043208d202bc05500da094c00083db00ee015c03d84190876019406a868712420264083816315be3c6487a803b0b0e16240308585049a2b4c73a9067024a070410581c30eb21d541fc416381fe015403684e302e2038a04cc06500aa01b4000809909c6139441a849506c608d204cc00106860262092cb490522087a06ac05704a64b440958421113d01ee129807701aa1a2203bc3db00aa01b4129800100d201dc20c843b0212041402b805900ca01ec8d485870b2202641a181c902d22d4c19082c480f70f6c03b805700f649a4129843b00ca015420c800101320d0c2728125028329a41af8b588133089410f407b84a6491c02a8101021201b434092d1235246441cb8285030a138a02bc25300aa0f6c0d2806c80ab01b41b982530f9a1bbc02a85fb0bee01ec026805701321e7c32b86770cf6221c0f2833b10560e240be90cb03960d9c16e8998813301b4377837300f6013402a85f70bf6010a02bc6ef06e601342fb85fb0f9a491c02b8043071214a40be81e50cae208c1d883f32196055c45e83670a7e050426e407b80aa17dc2fd806d0dde1f34000807b087a19ec04c8197006e058c8c880df0c4a125c127cd8f046b2d4c110cb591f4629a20b1c06d00aa01ec33d82210f9a094c2fb86ef0bf600dc1b991a70036058a110c19704a601b402a86ef0e460c4487b816c835b0f643aa86e6834f1f9410f419780da1f3402a807b0cf602642fb85fb0dde094c9238037032e01149149190832f01b403d80550f9a094c2fb86ef0bf619ec01b88c506e645940b1c7230172265a03dc7cd04a601b402a807b0bee43440b1810f0b560154036816308c21c8c229416384a601b402a807b0f9a1a2c86886ef248e208c391831111f2146a03dc5fb0dde1f341b983b480af1f343778373023219dc33f85f70bf6491c287816300f6069c02b9191049a1d1c32340558f9a000403a805504a6093a09ec219021603fc837410b821600ac060853080ab1f34000807500da1bbc3e6837302320152071c36f027a0da206ad185021d01de3448253262901b6129800100da035403b8419087a065c33f89f1056e0a3c8c8916501c6456439985a902760d0c0db8234832f0354129831f00da093c180407784a6035403687c9000206b42ed82b7141e45648b28aff15da282457880770b4903560368001032e106421e82210cf60adc147852906ea0352110d2b9032e10f420c806d0f92000415b8301051e18e431b837522ca08841c1428f85961f1457d419784a6065c13dc0010413459482a406d800201b413d82950412106421e85e3057e159c0db88bb051e0abc7de8b1c8413094c13d806d00020b041fb81ad0bb60adc5698aff14be2bb410487088583094c0368001057e0b048b282e3135a131c172d243021d)) (q (ReplayFast.packedGroup 6 0x1e1718002800b018400187cd0cae04ac3434003806e49b400380130016000c21e821d0fa200e403380550366079c2ed803300021994075803d1fde3fec00f842f020618747df80251f36001402283c31dd100f6009800b006e000c21e821d0fa200e4033803d00ab0dcc3e8821d087a240c37c90af09a620d42e6905102661ab42fe80d302fa00ba01ec001006e284c1078007052a2d5c00585db0366001408e8b4e800b0a341174003806e10f43e88039043a002c009803300021994075806700063fec00f842f02064b4430e8fbf004a3e6c01e8250800700040038037087a1f4401c8b5700160874033801324da079c50980030bb6083c00284d300aa2c7403785a480ab0a545788b4916762c6c02a82a10c9e1b9455588f30e4e2d02033d1371ba246b2002c001002600dc21e926d0016079c3e88039000e284c107829516ae176c0d9800500aa019c037c3cd078e3fb2033c20f0b4a42845914055851a089a01cc655127d00de0008b530002015421d8a13041e001c0058039011a17f42e686830cf610642ed81b7006e027a01cc039000e004c1e940558072001c005801309c6240c2e68045021e09842d54039800e002c2ed8013006600045098039083210ec33f8abd254e0a54107805500ce2bec5c28b43170e2c945af86e51c3e169434985530c9e23cc1e188c70e963fda033cb5700cb0bec58e4055852a015457d8b85164a2d7c70f8e5f121101568e58b5700aa22dc17d888312122c7a02cc067036d00e600580590b9a00e202cc059029600040038013001600cc0758065115e3fbc55e90091f3613942d185f9003e11cc2be810f1dd2012c06585bb2151019600080070016176c509806500d22d5c2d28b1c80cb002c53885cb0caa032c08740598002001c009800b00661994075867d02064b442d381d90c3a22bc7df8df50232138c2648ffb004a3e6c01cc04502460b94128402585361712005c03900160004003843d00b201bc0128b53000200cc20c843b087a2af41208065046609240db834300ea39a4021906b03920c2409e406f80b2001c01c80250876019421e84190466004c0198001157a002c50992a7052a01bc57d8b8516862e1c5928b5f03861b9434792590aa6193c3a5921c80df4a9c0db8343002e070c5ab82fb165606b43ac8e51082a3fca00bcb4705f62c6a005c001006600e420c843d0876001c55e8059004a08cc1248017021204040054059800e00e4012843d00261a0433c92d100b216cc179819480b3004c01292d100b2092a01cc689026a00e412f802480731a240128039021e4b442d540398d12009496891a8804b0094344801308320f8c0468271020204244648007087a0e2c000800b80162d4a012c01300c618ac00380330002280c5638ac5041e00e455a40078066000400386011579001e03787cd00260234003843b087a019403b926923ae10441918651004a137403f90af0d46266a048c109020200aa03fc3a709a21a844cd4077800e0234037823304921f3400992d100b2090437780e50355016612880590511001e00986890fea001a037c0610026023407e827080cf0a7c8de4063a3e209c2030c6010119017e3e482330492062a028c16f005d004e009825d0119010e1458060807b08cc124805906760172010c2cf07660384097918a802700843e4804300a217e4300826f06360dcc009843d24da08740da852f0a7a043c2a084e1102220d40ab846e8027010c0288601063600843e4826f007a19fc009852d00af16fc09d40138086014413780210c020c6c01e867b087610641b987c90bb600041a1821f04e614b401786e10026178c0dc4013808619ec21d837300421f2402885f904de459410c836500be004c0338e831b1e19fc33d83730f9217f4296802f0df2036c10d8537126a073a01ec5fd0bf2118401e852d00ae1e9433b817d06261a8c09d405786e61f24086868a807b0dcc30085f900ae043c3e4860100d6138c01e868a80af043c3e4814b00d6018c34540218086014430085f904de176c000805706e601bc21e926d043a043c8c0854101ba3c440108077028206c203bca11168e2d243a68b06804306cc01085ed04f101be02880430c0217f42fc85db000201bc20c843b0d0619ec04f8a1316a608440db803785ae1b8401b8e6880df014402b8373008618042fc826f0bb600040378a1300c208845c3874d170901be230833b021e000410c809101c215044578a13013e2d4c10882d70dc20e14010405780860324028c0b50087000402b804300a21f2403f80750f920dcc33c86390c6e35d40868231044605b42c8801500fa01ba036cd7526263a0c4a1405180ae000402881f103390146021805722ca00040ce8419087a2d4c0db834301aa24840ce821906e6000403a8e69032248dc835828306060b6c0c3810b06c600fc28340438636015c02887c9018a038c000805100ae03b403f843d254e10ec20c87c90cf235d431c863701b208c42928043002201f424d83b7034e130c26a807700d902b607787c5239606dc45d88b701822a3c40288f511060d245318a6b015a297a077c293036d03b602887c900ae0c6c06280d501c70e2c4909269082201340f240d59aea4c4c1b140c580fe1f2400080750cf24c4c0ef81ae80ff137c087405180fe015c18d80010f9a01d433c85b31aea) (ReplayFast.packedGroup 6 0xd0c0e2806b001a0174343804e80bb36540a6803f00ba09741898551037a02c202ec08d061a08ec13f404f907604dc18d80d50016013c0fb8101244d00d601f91a30ae21f2c29e810d26761e8c06b8035099e03a406d403582161f2c29e933b0f46468c2b8803f01ae07e402e836525324c4c235806b23aa161c0fd8d95038a0d0c41d8137006a038c4908442806b07e429e8fb308d6468c2b887cb0e4a0c3c343803480bb468c4af8091013d00d60fc82710466026c02e80df07720544268803500e23cf48368076806b313c51e8c01006904360859299234615c429e81d31aea1e02085d2990a7a06ec9898780809343cc02481ce8213142448741078f0227e44a541038a7e085c0e88365121501d603a843e81fb1bbc90440418cf6010415840fb84c209b400440a5814a014423840f98ad201d497440f79a0e21243f440d581aa28c401a8c1c81e3026427040358f8600d2077cb4d16a214645ac4081810212d406440ed80061172072c0130191038e12e80e18006007c16a80da81bb00040018a1c81b7000446b8b5481ab12fc51a81671455032600080c881a719c42f840cb80020622064c7ef16d9009e2c38026818f47d41f840c5818a0ebc3c040c58f2a1e741cf91de81872e5c15d8bf8808f16c431f8729008e274c30d80112461030600f81e305e102e611d9216816b007c1788375005d02c60fc814e811b023418740ad9c422d52051c23b120501c60388f14813f00545dc409989a6486a047c233014502062b4801280ff2ea415d8c6680f7110c8d140798e62103a038c84b1e0211dc784406f8c36098a033c06700f101ae09380b880130024001827104aa081a005c09908b6118a004c0090cfe000c6ba806e8013002c00485db000613844818071000201aa038c001167101ae4cf8a1316ae2c7403985a480cb000417a4057898a045201bc9cb05722e6a004c037001210dc00184d300022d3c59c899f14262d5c3168b4a806f00243e8806b0d15002602b8271000200243e68003003e00dc34684191f92008c1ba890d033607e413e81a308a6095455b807114062b043b08ac680af0024005c5fb0c0208aa004c003001209c412a800b03ba075c22084e3242e240c02b837f00ca03cc0f54065801209c412a80031319015e00180b300f626244c9896b013e263a005c00904e2095456e400980ca19fc0588065010219dc33f80030002002c2718903011e17e401d80c7003200241dc817b0cc5002e000867d0cee000c4ce800b121a0ae4578400b8b4e472414b921700ae05ec00590f680cb000c03282710d12110490b8fc880f701fc03d80fb07c9019605684190002010c271890300c9010e0018042815b02b4058c00300df01bc000899e815b060487b408f811e2aec56084291305027e4fb898680cb2d5c5a98065142502667fa84651dc9023e038885c811b07e4058408184a6461202bc27d00ae088c19b830c80ff0ae4502407b85722b4203bc0f31e6d01d6001844080df449c3ae406d8cc203a415640678ece023a030c0030546007c16a405f8f4a036a011c203212e3f22009c01302621214011405987de187c10a405786e6050a02ac01f2329011e2c380f6808b00046b3404380020d1201ec637024100e63df83fc806f000403a4035841e160a019c0030549009629b8934803f000400f402388f207fc82140218f9a1c9200bc2df02d60b82009d05903de4104098400780a603c2001c025000e000c3e4808d00260dcc010843d0cf608e4296802e8027001c012808d0bb6000c00980330002008420c843b087a19fc00b8a130a5a083c011834304e606dc3498b2480471f2402b402180061f240008021003e1a2a010c025011a17e40038003002619dc011803524da08740da853d0eee008403384e100860dc46f18df5011237b41df87e4806b000c0128677000e02342fc8013000200d44578df5007900d60128677000e02342fc80030042138c0f68042804b001c00187c9002600940468035087610f401b92690d0e177c20284e30186139201bc3730f9218e431b8679021a088c02f827112064c242ec4035806e000a012c00700061f240128039087a00d41ba865722ca45c411f803d8086138a01ac00300021f2403a80070006009401c843d002600040198419002e00f494684e30466092421d87c90cf2010c2ea824500fa00d48b1806d254e02b414e83d8808718e43e4850309f6076a01ec003004a000400987c904e247c403a40398f92004c1a3868d0d12194c8f88288804b001c0018013006600045018ac5156e083c0af86e5006e106421d843d002e009455f8ac11ebe08cc16b8e9d0792459445b838f156500de0008098800f0004019801300062af4002c601006e001c0028062800f1f241c58006806f1f2434681a10d11001e9348411064601341c44005846609243e486390c6e047c1c14003800645940198001000e000c002915f22c90016001916500660004002800784762af2002c0050006459411980df07ee004c0198001000e10642eb84e3002e1394012823d007a00e401b403da2ca08f41fb865723220004953803d00860dbc105403d81be0dd410c8047115614ca01cc20f052a10640348109020a020403d80590a622e14592862106861a3a01bc001142500965018ac515823e4455b40179576002e50880171685))) (q (q (ReplayFast.packedGroup 6 0xdd401340098016176c124823306ea09c400480d905910036005808906ea216c0068cc7079e009a006c2490536003400585db01120924119837500760044687826919a603cc01a400d80020dc41ba80ae801702240058037004636e46618d2d06ea0dc49568e711c3a00045438ea7007e1d0400b800c807f002c01b802306e2054c70e4023808e330c01f8375049208cc0fe8023002a0bc201bc24906ea000414d8af2801700dc020803f0015011e0238da08017092411983750022002c1784041806e011c02083430112092411987a30f361ea41ba8cc3269200442be800b016a044c20c8d4706ea1e6c3d487a3016a0374000824906e638246d08ccf090e0a6c0bb80c915da1a4c0db8aff09b201fa023c26b25b501060fd8036807f15f406c4037806e02cc6ff803b8f460dc43d681fd0f361ea442d809706ce363c34380b4806f0004124837106ea0a1c6968dd7198636e414d80bb15dd00a602580290b3e170c1e780d2806b0e941244033800608b2018c21902e9009e076803680371f0c3dc8c6e803303d400d837505e2006466180b310760a1c00d929901d6009c0458089049200c46eb8dc71b3e210c18c826919950066059883b050e0062018c0890f461e6c3be803300621d5c3ac93131d6500ce1248da51c3a378c421831904d2334a018c3750062370c17580c2806309241b8837505360c945cc402790760224013849f1bf5009e1248cc31b6a0a6c0758e99104233a448782691bf5006e3d6879b003600766ba868680370054124823306e615f469f92d70011006666181f5038a096a00bc34906ae2efa009c5af0026046a00ad2a70015004e30c8394802301847e4400f921620d400b400d812a2edc46f91d0801709ac07d40078f9600640058007001a1c6436686c701cd003600c800b0a7a0032003c53d00160064003800d8f961de4490852d02a9001e007800b000617048d186df002a138429e8571001a004c5548007099e00643e58027003a0ee48758905071a20d418d82510011003e00a91a30016138429e8571001a000c0098aa9000e003c26780190f9607540e784670ece07d40c98a4900820e34008831b0df2080441a4011804e1a1c48f8f330f4a00240088906802b14f48d18571001a002c0018013000e003c00c87cb09a6142c3658015269207540e784670ece07d4068842b0036067c343401b8016133c006853d234615c42498a5d00921b4c00c850b001e1f2c02f802f0ece13ec0f482430189005600586d30032142c3e58aa9121e0c8400491590d0d001e00393492346002c003865706ea006400685710f9614f40ea81cf0ece07cc00a81170cae0dd404e84ef0d0e0104269819e802b019c3434013802a006c5068578801f00643e5853d0e661912003c0190a7a1e041b2800b06ea3ecc026800f0f961de42a4872d0e62195c8d184cf001a15c4953911d045616b4114890f039e161c008801503e60ee404c8007002630540438b4c8017468c0058439004b0004056400ba54e002a007c00d234615c429e800e803b163c2c491f5031d003e24b804e8017003429e800b00321e049a481d48017468c221800b003200348d1853d001e03fc05f801d01c60c8200ec7cb09b2135c38e846b0ef2041c154807901c9003e8d1800d0ae214f401281ce801700348d185710a7a002c01981ce80174d2429e91a3001a0064005808b08321f2c01a8047182a00643e5853d0ef21cb43988fb3003a06fc0058365001a468c2b884d3013212d4081803f089204b4187892f058627044dc89cf09ee2712005c00d234615c429e803b039e007400780310116002a018c57100620414042400fa5b2003a01dc1bf006701ec012c1f3021200ca00ec0190f9614f43d18606803300742f9803b001a14f42d98231002a00943b98019120a0264237803b003e009400e877306ca00348d185710a7a085c009808112560e5c8ca8297009f02ac0e7404784b220a405e8f74807f15c427080f1096a488c07f8052804b007401d8025234615c429e8a01115206fc7418442803b4a9c01d80970c7200ec3b591a30cf21f2c31b87730032241400685710a7a020c0288525008e073c0f9801d007d011e8d1803b0ed61f2c31b86790c72000c02880830a4a1dcc00c8905001a2834052803f842e138201dc53d001a35d40ea4025801a468c2b8853d004a07440fa81d503d210e401d80a0804b468c21c84cf0032241400687cb0a7a1dac3b985f3004a07cc0fa818d030600fc02784d3008e0262027c5f3234a11bc0098c4f13ae0af45d1403f882601b433082cd233900962b8934a803300348d185710a7a186c838934a801b4c4c0068019004a00ae001805501b500660068019004b1f2c51490e906ca3d2a00cc02514ba006400687cb0a7a007c032837521f60aa4015802f01521de438780c6805743ec15480a902c9009600c87cb0a7a0094549914b0e5a1de2012c01f0252006400687cb0a7a1cc4012877909ae131402b8277071602d200cc14d0a7a0034255849514ba00fc3e593130ef21e8c7d9804f0376134c8d185711246086c02c84cf087200ac00c817301823652027d1a30ae214f43c0806f03a500fe94481c50f0100d61638778801b00fc006927b006900360859299234615c43e5853d09a613640a6931323aa4cec0fd878108d63ecc2c387a30e66) (ReplayFast.packedGroup 5 0x14340288a6916a204e45a7400b803e004400680b90476038415582a7004a07e400983130016006c2fc85fd136620d4007827d1b19006e00f800d002208ec15581f900260c4c168800501c200940008a13041e2c2418a8b57002e2d641ac923d0d76423a00bc2a70f9201f4053917080170014008800d04760384000899f062a2d5c50980b900162d2a009c0050022003411d80e10002267c18a8b57142602e45a586f900172d3c3168b38800b007c008800d003603f400d80011426007c008800d0016180400288ef028e4b4420c80130dda2d3c00e80170466018a00ec0010006267c106896116961e3459c40178036003400f800b002218040a3800525a2004c37080011426000c4cf820d11de10645ac8b1d02be2d4c3db85671176211c17f40138012004c010400b8002284c58e815f0036007c006800b004a2d5400b8a6905aa081411987c30bba2164423925f169e135c5a9903509aa2d3200dc0011426007c008800d16ae006c0128b5505aa08cc11d8b1d103e2ce200dc00116ae0044006801b003a2c7411d91c704e247c4934401d8002284c0af8b570dca1efc001899f041a2ce403980f71b063c141758b08803700045098003133e08342ed8b3900e600045098011001a1efc2d290a1163a028c5a74017802e006600880e30049005e000800b14d20d5c584400b804a0064005800d002200045aa8a1316a6038458e8233047a2ce4004815f0432003406f80011e5e052403488bb10be211c018925f169d002e01280170032004400680eb0002001c00d8b5501c2002c58e8233047a08fc00e80cd0afa3bfa00ec00716b22ce421c929d1696192426b80f9169e0e8c27690010e923ff200cc011001a08ec0704017804a005c003801b002200340008b5514262d5c59c80e10bca08cc11d90951639005e0128011001a007c218800d0002007c5aa8a13163a2d4c5ab808f05a9005600a801180860112006c0db00060192005c001133e00cc0154009a54e1eb43cd800b0bb600240598019001a35d4343885b050e092412b80890f460dcc3d48375016a032c9a480eb06361bf40148ccb197e0bb467b400d8012002c2ed87a30f5a1e6c3d4800d003a02d2006c0030012330c000800b0bb609241198375002209c46d08105053637d43398afc8013002c2ed87ad0f360dd40048a870d0e036a004c009000603ac006800b0492095c0448da11a1600b400b8097046e381200bcd0b0126092414d800106e20dd46f180172562371c13a8325105e2e3c3fb8357016d005e6f18d0b06e207b40fa83751a8e07340d483ff083629ea004c00d0012002c044801707820e6c02d8dec802f)) (q (ReplayFast.packedGroup 2 0x3e002800b0635001e000800f000e2d5a007c0010006267c006921716723f6c00a801111de284c03a801d0e01001e0008003133e084c584800716b248f442c88f500162c7435d8038800f00240008b39001a485c00f82a7211a0aac0f980cf169600540058b1d0f920d1c00b917100ea1e7430e8639000e) (q (ReplayFast.packedGroup 1 0x8cc11f8213001e1f340a3803d14262c243158b5902be1ee41ac923d10b2215c42388e124be0bfc17c8b4f0dc21e24169802f0ebe2cbc26a873d01dd) (ReplayFast.packedGroup 0 0x100320012000c0090002002c58e801f00220034001899f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32404 : (runProg 6 (evenMask 217) (s32404,get4 s32404 0) p32404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s32404 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R Z7658 u28 28),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),(R Z4917 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2006,(R (R Z5619 u38 38) u102 102),Z2006,Z2006⟩,⟨Z2691,(R Z6483 u28 28),Z2691,Z2691⟩⟩,⟨⟨Z179,Z3668,Z179,Z179⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5103 u90 90),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2153,Z5834,Z2153,Z2153⟩,⟨Z2899,Z6640,Z2899,Z2899⟩⟩,⟨⟨Z386,Z3868,Z386,Z386⟩,⟨Z1369,(R Z5326 u86 86),Z1369,Z1369⟩,⟨Z2330,Z6032,Z2330,Z2330⟩,⟨Z3082,Z6842,Z3082,Z3082⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4763,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5411 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2518 49),Z6250,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3228,Z7134,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3500,Z7696,(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4951 u76 76) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2038,(R (R (R Z5760 u38 38) u100 100) u102 102),Z2038,Z2038⟩,⟨(R u113 Z2739 113),Z6527,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3713,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,(R (R Z5161 u38 38) u102 102),Z1171,Z1171⟩,⟨(R u108 Z2173 108),Z5867,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2946 113),Z6696,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4180,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5345 u86 86),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2361,Z6076,Z2361,Z2361⟩,⟨(R u108 Z3116 108),Z6917,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z676,(R Z4791 u86 86),Z676,Z676⟩,⟨Z1765,(R (R Z5473 u38 38) u102 102),Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R Z6302 u28 28),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3255 127),Z7343,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,Z7755,(R u65 Z70 65)⟩,⟨Z951,(R (R (R Z5024 u38 38) u76 76) u102 102),Z951,Z951⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z5792 u38 38) u102 102),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6560,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨Z284,Z3763,Z284,Z284⟩,⟨(R u24 Z1194 24),(R Z5204 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R Z2214 u44 44),Z5960,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2986,Z6722,Z2986,Z2986⟩⟩,⟨⟨Z474,(R Z4312 u86 86),Z474,Z474⟩,⟨Z1499,(R (R Z5377 u86 86) u100 100),Z1499,Z1499⟩,⟨(R Z2395 u102 102),Z6108,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3177,(R Z6980 u28 28),Z3177,Z3177⟩⟩,⟨⟨Z706,(R Z4828 u100 100),Z706,Z706⟩,⟨Z1821,(R Z5525 u90 90),Z1821,Z1821⟩,⟨(R u49 Z2597 49),Z6344,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3272 63),(R Z7431 u28 28),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3620,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u82 Z1000 82),(R (R Z5074 u86 86) u90 90),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2115,(R (R Z5808 u38 38) u102 102),Z2115,Z2115⟩,⟨(R u127 Z2852 127),Z6595,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3823,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5277 u38 38) u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6000,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3018,Z6816,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),Z4640,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1517,(R Z5394 u86 86),Z1517,Z1517⟩,⟨(R Z2476 u44 44),Z6155,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3203,Z7062,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4874 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1896 u38 38),(R (R (R Z5557 u38 38) u90 90) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2658,Z6448,Z2658,Z2658⟩,⟨Z3326,(R Z7633 u28 28),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3439,(R Z7671 u28 28),(R u1 Z7 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R (R Z4937 u76 76) u86 86),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z2016,Z5644,Z2016,Z2016⟩,⟨(R Z2699 u100 100),(R Z6490 u28 28),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3686,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u24 Z1078 24),Z5124,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R Z2157 u44 44),Z5843,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2908 u88 88),Z6660,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z397,Z3880,Z397,Z397⟩,⟨Z1381,(R (R (R (R Z5331 u38 38) u86 86) u90 90) u102 102),Z1381,Z1381⟩,⟨Z2343,Z6052,Z2343,Z2343⟩,⟨(R (R Z3096 u28 28) u44 44),Z6847,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z633 15),Z4771,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5415 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2526 113),Z6264,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3237 63),Z7159,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z7709,(R u1 Z39 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R Z4976 u76 76) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z2048,(R Z5772 u100 100),Z2048,Z2048⟩,⟨Z2750,Z6536,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z233 65),Z3724,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),Z5167,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2177 108),Z5879,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2955 113),Z6703,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4273 u86 86) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1470 u31 31),(R Z5350 u86 86),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R Z2370 u38 38),Z6087,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3128 63),(R Z6934 u28 28),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z688,(R Z4796 u86 86),Z688,Z688⟩,⟨Z1786,(R (R Z5477 u38 38) u102 102),Z1786,Z1786⟩,⟨(R u113 Z2569 113),Z6310,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3259 127),Z7351,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,Z7767,(R u1 Z90 1)⟩,⟨(R Z964 u81 81),(R (R (R Z5028 u38 38) u76 76) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2083,(R (R Z5796 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u63 Z2814 63),Z6566,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3769,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5212 u100 100),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u108 Z2223 108),Z5972,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2994,Z6738,Z2994,Z2994⟩⟩,⟨⟨Z483,(R (R (R Z4553 u38 38) u100 100) u102 102),Z483,Z483⟩,⟨(R u32 Z1503 32),(R (R Z5381 u86 86) u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2400 u102 102),(R Z6124 u28 28),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3185,Z6989,Z3185,Z3185⟩⟩,⟨⟨Z716,Z4847,Z716,Z716⟩,⟨Z1828,(R (R Z5544 u90 90) u100 100),Z1828,Z1828⟩,⟨(R u113 Z2622 113),(R Z6404 u28 28),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),Z7437,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,⟨(R u82 Z1010 82),(R (R (R Z5079 u38 38) u86 86) u102 102),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2130,(R (R Z5812 u38 38) u102 102),Z2130,Z2130⟩,⟨Z2871,Z6604,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z346 79),Z3842,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1294,Z5307,Z1294,Z1294⟩,⟨Z2301,Z6014,Z2301,Z2301⟩,⟨(R u127 Z3045 127),(R Z6822 u28 28),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4733 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5398 u86 86),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u108 Z2491 108),Z6162,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3211,(R Z7108 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z743 79),Z4886,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1918 u102 102),(R Z5561 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2667,(R Z6455 u28 28),Z2667,Z2667⟩,⟨Z3352,(R Z7641 u28 28),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R Z7684 u28 28),(R u65 Z19 65)⟩,⟨(R u15 Z765 15),(R (R (R Z4942 u76 76) u86 86) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2025,Z5693,Z2025,Z2025⟩,⟨(R u49 Z2712 49),Z6495,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3692,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1090 24),(R (R (R Z5148 u38 38) u100 100) u102 102),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u108 Z2164 108),Z5853,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2912,Z6668,Z2912,Z2912⟩⟩,⟨⟨(R Z403 u88 88),Z3886,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1392,(R (R Z5335 u86 86) u90 90),Z1392,Z1392⟩,⟨Z2348,Z6060,Z2348,Z2348⟩,⟨(R u108 Z3105 108),Z6866,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z647 79),Z4781,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1735 u38 38),(R (R (R Z5422 u38 38) u90 90) u102 102),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2531 113),Z6282,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z7170,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3525,Z7730,(R u65 Z62 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R Z2052 u38 38),(R Z5780 u100 100),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z2774 u38 38),Z6544,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z244,Z3745,Z244,Z244⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5184,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2181,Z5931,Z2181,Z2181⟩,⟨Z2965,Z6708,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),(R Z4284 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1481,(R Z5355 u86 86),Z1481,Z1481⟩,⟨Z2378,Z6092,Z2378,Z2378⟩,⟨(R u127 Z3153 127),Z6943,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z692,(R (R Z4804 u38 38) u102 102),Z692,Z692⟩,⟨Z1808,Z5486,Z1808,Z1808⟩,⟨(R u113 Z2573 113),Z6320,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3263 127),Z7381,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3596,Z7794,(R u1 Z103 1)⟩,⟨(R Z969 u81 81),(R Z5047 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2104,(R (R Z5800 u38 38) u102 102),Z2104,Z2104⟩,⟨(R u127 Z2834 127),Z6572,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3794,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1235,Z5220,Z1235,Z1235⟩,⟨Z2241,(R Z5984 u28 28),Z2241,Z2241⟩,⟨Z3005,Z6777,Z3005,Z3005⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4604 u38 38) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1507,(R (R (R Z5385 u38 38) u86 86) u102 102),Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6132,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3189,Z6999,Z3189,Z3189⟩⟩,⟨⟨Z720,(R Z4864 u100 100),Z720,Z720⟩,⟨Z1837,(R (R Z5548 u90 90) u100 100),Z1837,Z1837⟩,⟨(R u113 Z2633 113),Z6416,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3298 127),Z7450,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z158,Z3644,Z158,Z158⟩,⟨(R Z1021 u88 88),(R Z5083 u86 86),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2135,(R (R Z5816 u38 38) u102 102),Z2135,Z2135⟩,⟨(R u24 Z2877 24),Z6618,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z364,Z3854,Z364,Z364⟩,⟨(R (R Z1309 u18 18) u28 28),(R (R Z5317 u86 86) u100 100),(R (R Z1309 u18 18) u28 28),(R (R Z1309 u18 18) u28 28)⟩,⟨Z2312,Z6020,Z2312,Z2312⟩,⟨(R u127 Z3056 127),(R Z6828 u28 28),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4739 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5402 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u108 Z2498 108),Z6167,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3220,(R Z7115 u28 28),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z747 79),Z4893,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1923,(R Z5569 u90 90),Z1923,Z1923⟩,⟨Z2671,(R Z6460 u28 28),Z2671,Z2671⟩,⟨Z3359,(R Z7646 u28 28),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z7688,(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R (R Z4946 u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2030,(R (R (R Z5756 u38 38) u100 100) u102 102),Z2030,Z2030⟩,⟨(R u113 Z2731 113),Z6512,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3699,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1129,(R (R Z5157 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2168,Z5861,Z2168,Z2168⟩,⟨(R u49 Z2930 49),Z6690,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4121,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5340 u86 86),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2354,Z6067,Z2354,Z2354⟩,⟨(R u108 Z3111 108),Z6880,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4786 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5453,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2541,Z6290,Z2541,Z2541⟩,⟨(R u127 Z3251 127),(R Z7332 u28 28),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3553,Z7738,(R u65 Z66 65)⟩,⟨Z941,(R (R Z5018 u76 76) u100 100),Z941,Z941⟩,⟨Z2065,(R Z5787 u100 100),Z2065,Z2065⟩,⟨Z2790,Z6555,Z2790,Z2790⟩⟩,⟨⟨(R Z269 u38 38),Z3759,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u32 (R u24 Z1190 24) 32),(R Z5196 u86 86),(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2203,Z5954,Z2203,Z2203⟩,⟨Z2977,Z6716,Z2977,Z2977⟩⟩,⟨⟨Z462,(R Z4300 u86 86),Z462,Z462⟩,⟨Z1493,(R (R (R (R Z5373 u38 38) u86 86) u100 100) u102 102),Z1493,Z1493⟩,⟨Z2386,Z6098,Z2386,Z2386⟩,⟨(R u127 Z3164 127),(R Z6973 u28 28),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z697,(R (R Z4816 u90 90) u100 100),Z697,Z697⟩,⟨(R Z1814 u100 100),Z5503,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6338,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7397,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3616,Z7839,(R u65 Z117 65)⟩,⟨Z980,(R Z5052 u76 76),Z980,Z980⟩,⟨Z2109,(R (R Z5804 u38 38) u102 102),Z2109,Z2109⟩,⟨(R u127 Z2846 127),Z6587,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3810,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1260,(R Z5231 u90 90),Z1260,Z1260⟩,⟨(R u108 Z2280 108),Z5992,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3014 u90 90),Z6783,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4612 u38 38) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 Z1513 32),(R (R (R Z5389 u38 38) u86 86) u102 102),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6140,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3197,Z7034,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4870 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1891,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1891,Z1891⟩,⟨Z2645,Z6439,Z2645,Z2645⟩,⟨Z3320,Z7486,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z164,Z3661,Z164,Z164⟩,⟨Z1048,(R Z5087 u86 86),Z1048,Z1048⟩,⟨Z2143,Z5824,Z2143,Z2143⟩,⟨Z2888,Z6624,Z2888,Z2888⟩⟩,⟨⟨(R u24 Z372 24),Z3862,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5321 u86 86),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2319,Z6027,Z2319,Z2319⟩,⟨(R u127 Z3063 127),Z6836,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4746 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),(R Z5406 u86 86),(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R u49 Z2514 49),Z6242,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3224,Z7126,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z751 79),Z4901,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1990,(R Z5585 u90 90),Z1990,Z1990⟩,⟨Z2680,(R Z6472 u28 28),Z2680,Z2680⟩,⟨Z3380,(R Z7651 u28 28),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3433,(R Z7659 u28 28),(R u1 Z4 1)⟩,⟨Z758,(R (R Z4921 u76 76) u86 86),Z758,Z758⟩,⟨Z2007,(R (R Z5621 u38 38) u102 102),Z2007,Z2007⟩,⟨(R Z2694 u100 100),(R Z6484 u28 28),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z188 u76 76),Z3680,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R (R Z5106 u38 38) u90 90) u102 102),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2154,Z5836,Z2154,Z2154⟩,⟨Z2902,Z6644,Z2902,Z2902⟩⟩,⟨⟨Z390,Z3873,Z390,Z390⟩,⟨Z1370,(R (R Z5327 u86 86) u90 90),Z1370,Z1370⟩,⟨Z2338,Z6038,Z2338,Z2338⟩,⟨(R Z3092 u44 44),Z6844,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z618,(R Z4768 u86 86),Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5412 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2520 49),Z6252,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3229,Z7135,Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z7698,Z35⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2039,(R Z5761 u100 100),Z2039,Z2039⟩,⟨(R u113 Z2743 113),Z6528,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1174,(R (R Z5162 u38 38) u102 102),Z1174,Z1174⟩,⟨(R u108 Z2174 108),Z5869,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2947 113),Z6699,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4256 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,(R Z5346 u86 86),Z1447,Z1447⟩,⟨Z2364,Z6078,Z2364,Z2364⟩,⟨(R u108 Z3117 108),Z6921,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z678,(R Z4792 u86 86),Z678,Z678⟩,⟨Z1770,(R (R Z5474 u38 38) u102 102),Z1770,Z1770⟩,⟨(R u49 Z2547 49),(R Z6304 u28 28),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3256 127),Z7344,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3566,Z7758,(R u82 (R u65 Z71 65) 82)⟩,⟨Z952,(R (R (R Z5025 u38 38) u76 76) u102 102),Z952,Z952⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5793 u38 38) u102 102),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6562,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z294 u86 86),Z3764,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5205 u86 86),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u108 Z2217 108),Z5966,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2989,Z6728,Z2989,Z2989⟩⟩,⟨⟨Z475,Z4352,Z475,Z475⟩,⟨Z1500,(R (R Z5378 u86 86) u100 100),Z1500,Z1500⟩,⟨(R Z2396 u102 102),Z6112,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3182,(R Z6981 u28 28),Z3182,Z3182⟩⟩,⟨⟨Z711,(R (R Z4829 u38 38) u102 102),Z711,Z711⟩,⟨Z1822,(R Z5529 u90 90),Z1822,Z1822⟩,⟨(R u49 Z2598 49),Z6346,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7432 u28 28),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3632,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1004,(R Z5075 u86 86),Z1004,Z1004⟩,⟨Z2121,(R (R Z5809 u38 38) u102 102),Z2121,Z2121⟩,⟨Z2855,Z6596,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),Z3829,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5281 u38 38) u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6004,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u63 Z3024 63),(R Z6818 u28 28),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4684,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1518,(R Z5395 u86 86),Z1518,Z1518⟩,⟨(R Z2477 u44 44),Z6156,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3208,Z7066,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z737 15),Z4880,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1897,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1897,Z1897⟩,⟨Z2661,(R Z6450 u28 28),Z2661,Z2661⟩,⟨Z3327,(R Z7634 u28 28),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3451,(R Z7677 u28 28),(R u1 Z12 1)⟩,⟨(R u15 Z762 15),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2019,Z5647,Z2019,Z2019⟩,⟨Z2700,(R Z6491 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3689,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u24 Z1079 24),(R Z5128 u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2158 u44 44),Z5844,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z2909 u88 88),Z6663,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z400 u88 88),Z3881,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1382,(R (R Z5332 u86 86) u90 90),Z1382,Z1382⟩,⟨Z2344,(R Z6054 u28 28),Z2344,Z2344⟩,⟨(R (R Z3097 u28 28) u44 44),Z6849,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4774 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1712,(R Z5416 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2527 113),Z6268,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3239 63),Z7162,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,Z7715,(R u1 Z40 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R Z4981 u76 76) u100 100),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z2049,(R Z5774 u100 100),Z2049,Z2049⟩,⟨Z2753,Z6538,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z237 65),Z3733,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),Z5174,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2178 108),Z5883,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2956 113),Z6704,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4275 u86 86) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1471 u31 31),(R Z5351 u86 86),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2373 u38 38),Z6088,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3140 63),Z6935,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,(R Z4797 u86 86),Z689,Z689⟩,⟨Z1787,(R (R Z5478 u38 38) u102 102),Z1787,Z1787⟩,⟨(R u113 Z2570 113),Z6311,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3260 127),Z7356,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,Z7768,(R u1 Z91 1)⟩,⟨(R Z965 u81 81),(R Z5033 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2084,(R (R Z5797 u38 38) u102 102),Z2084,Z2084⟩,⟨(R u63 Z2815 63),Z6567,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3773,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z5213 u38 38) u102 102),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u108 Z2224 108),Z5978,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2997,Z6746,Z2997,Z2997⟩⟩,⟨⟨Z484,(R Z4580 u100 100),Z484,Z484⟩,⟨(R u32 Z1504 32),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2401,Z6128,Z2401,Z2401⟩,⟨Z3186,Z6990,Z3186,Z3186⟩⟩,⟨⟨Z717,(R (R (R Z4859 u38 38) u100 100) u102 102),Z717,Z717⟩,⟨Z1830,(R (R Z5545 u90 90) u100 100),Z1830,Z1830⟩,⟨(R u113 Z2623 113),Z6408,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3293 127),Z7441,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z146,Z3639,Z146,Z146⟩,⟨(R u82 Z1011 82),(R Z5080 u86 86),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2131,(R (R Z5813 u38 38) u102 102),Z2131,Z2131⟩,⟨(R u24 Z2872 24),Z6607,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z353,Z3847,Z353,Z353⟩,⟨Z1295,(R (R Z5313 u86 86) u90 90),Z1295,Z1295⟩,⟨Z2302,Z6015,Z2302,Z2302⟩,⟨(R u127 Z3049 127),(R Z6825 u28 28),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4734 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5399 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u108 Z2492 108),Z6163,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3212,(R Z7111 u28 28),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z744 79),Z4889,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1919 u102 102),(R Z5562 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2668,(R Z6456 u28 28),Z2668,Z2668⟩,⟨Z3353,(R Z7642 u28 28),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R Z7685 u28 28),(R u65 Z20 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R (R (R (R Z4943 u38 38) u76 76) u86 86) u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2027,(R (R (R Z5753 u38 38) u100 100) u102 102),Z2027,Z2027⟩,⟨(R u49 Z2717 49),Z6496,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3694,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1091 24),(R Z5152 u100 100),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u108 Z2165 108),Z5855,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u49 Z2917 49),Z6670,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z404 u88 88),(R Z3987 u86 86),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1393,(R (R Z5336 u86 86) u90 90),Z1393,Z1393⟩,⟨Z2349,Z6062,Z2349,Z2349⟩,⟨(R u108 Z3107 108),Z6867,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4782,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1736,(R Z5424 u90 90),Z1736,Z1736⟩,⟨(R u113 Z2534 113),Z6284,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3248 127),Z7171,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,Z7731,(R u65 Z63 65)⟩,⟨Z917,(R (R Z5014 u76 76) u100 100),Z917,Z917⟩,⟨(R Z2053 u38 38),(R Z5781 u100 100),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z2776 u38 38),Z6546,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z247,Z3746,Z247,Z247⟩,⟨(R u24 Z1185 24),(R Z5193 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2182,Z5939,Z2182,Z2182⟩,⟨Z2966,Z6710,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z452 65),(R Z4288 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1482,(R Z5356 u86 86),Z1482,Z1482⟩,⟨Z2380,Z6094,Z2380,Z2380⟩,⟨(R u127 Z3154 127),Z6944,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4807,Z693,Z693⟩,⟨Z1809,Z5492,Z1809,Z1809⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6328,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3264,Z7387,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,Z7795,(R u1 Z104 1)⟩,⟨Z970,(R Z5048 u76 76),Z970,Z970⟩,⟨Z2105,(R (R Z5801 u38 38) u102 102),Z2105,Z2105⟩,⟨(R u127 Z2837 127),Z6576,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3797,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1236,Z5221,Z1236,Z1236⟩,⟨(R u108 Z2269 108),Z5986,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3008,Z6778,Z3008,Z3008⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4605 u38 38) u102 102),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1510,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6135,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3194,Z7000,Z3194,Z3194⟩⟩,⟨⟨Z721,(R Z4865 u100 100),Z721,Z721⟩,⟨(R Z1843 u44 44),(R (R Z5550 u90 90) u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2634 113),Z6428,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,Z7451,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z159,Z3645,Z159,Z159⟩,⟨Z1023,(R Z5084 u86 86),Z1023,Z1023⟩,⟨Z2136,Z5818,Z2136,Z2136⟩,⟨(R u24 Z2878 24),Z6619,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u24 Z365 24),Z3858,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R Z1310 u18 18) u28 28),(R (R (R Z5318 u38 38) u86 86) u102 102),(R (R Z1310 u18 18) u28 28),(R (R Z1310 u18 18) u28 28)⟩,⟨Z2313,Z6022,Z2313,Z2313⟩,⟨(R u127 Z3057 127),Z6829,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4741 u76 76) u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5403 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2504,Z6168,Z2504,Z2504⟩,⟨Z3221,(R Z7116 u28 28),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z748 79),Z4894,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R Z5574 u90 90),Z1977,Z1977⟩,⟨Z2672,(R Z6464 u28 28),Z2672,Z2672⟩,⟨Z3372,(R Z7648 u28 28),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z7690,(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R (R Z4948 u76 76) u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2035,(R (R (R Z5757 u38 38) u100 100) u102 102),Z2035,Z2035⟩,⟨(R u113 Z2732 113),Z6520,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3701,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1130 24),(R (R Z5158 u38 38) u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2169,Z5863,Z2169,Z2169⟩,⟨(R u49 Z2932 49),Z6691,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4128 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5342 u86 86) u100 100),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2355,Z6068,Z2355,Z2355⟩,⟨Z3112,Z6881,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z659 79),(R Z4787 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R (R Z5464 u38 38) u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2542 49),Z6291,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3252 127),(R Z7336 u28 28),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3555,Z7739,(R u82 (R u65 Z67 65) 82)⟩,⟨Z948,(R (R (R Z5021 u38 38) u76 76) u102 102),Z948,Z948⟩,⟨Z2066,(R (R Z5789 u38 38) u102 102),Z2066,Z2066⟩,⟨(R Z2800 u102 102),Z6556,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3760,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R Z5198 u86 86) u100 100),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2204,Z5955,Z2204,Z2204⟩,⟨Z2978,(R Z6719 u28 28),Z2978,Z2978⟩⟩,⟨⟨Z463,(R Z4301 u86 86),Z463,Z463⟩,⟨Z1495,(R (R Z5374 u86 86) u100 100),Z1495,Z1495⟩,⟨Z2387,Z6099,Z2387,Z2387⟩,⟨(R u127 Z3165 127),(R Z6975 u28 28),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z703,(R (R (R Z4817 u38 38) u90 90) u102 102),Z703,Z703⟩,⟨(R Z1815 u100 100),Z5504,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2594,Z6339,Z2594,Z2594⟩,⟨(R u63 Z3269 63),(R Z7423 u28 28),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3617,Z7850,(R u65 Z118 65)⟩,⟨(R u24 Z989 24),(R Z5057 u86 86),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2110,(R (R Z5805 u38 38) u102 102),Z2110,Z2110⟩,⟨(R u127 Z2847 127),Z6588,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3811,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,(R (R Z5238 u38 38) u102 102),Z1273,Z1273⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5994,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3015 u90 90),Z6784,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4613 u38 38) u102 102),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R u32 Z1514 32),(R Z5390 u86 86),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6144,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3199,Z7035,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4871 u38 38) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),(R (R (R Z5554 u38 38) u90 90) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2647,Z6440,Z2647,Z2647⟩,⟨Z3323,(R Z7575 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z165,Z3663,Z165,Z165⟩,⟨Z1063,(R Z5088 u90 90),Z1063,Z1063⟩,⟨Z2144,Z5828,Z2144,Z2144⟩,⟨Z2891,Z6627,Z2891,Z2891⟩⟩,⟨⟨Z375,Z3863,Z375,Z375⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5323 u86 86),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2326,Z6028,Z2326,Z2326⟩,⟨Z3068,Z6837,Z3068,Z3068⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4748 u76 76),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5407 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2515 49),Z6244,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3225,Z7127,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z753 79),Z4902,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1998,Z5595,Z1998,Z1998⟩,⟨Z2684,(R Z6478 u28 28),Z2684,Z2684⟩,⟨Z3395,(R Z7653 u28 28),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R Z7664 u28 28),(R u1 Z5 1)⟩,⟨(R u15 Z759 15),(R Z4922 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2009,(R (R Z5622 u38 38) u102 102),Z2009,Z2009⟩,⟨(R Z2697 u100 100),(R Z6486 u28 28),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3683,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5112 u90 90),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2155,Z5838,Z2155,Z2155⟩,⟨Z2906,Z6648,Z2906,Z2906⟩⟩,⟨⟨Z392,Z3874,Z392,Z392⟩,⟨Z1371,(R (R Z5328 u86 86) u90 90),Z1371,Z1371⟩,⟨Z2339,Z6040,Z2339,Z2339⟩,⟨(R (R Z3094 u28 28) u44 44),Z6845,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z621 15),Z4769,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5413 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6256,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3233 63),Z7136,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3503,Z7702,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2040,(R Z5769 u100 100),Z2040,Z2040⟩,⟨(R u113 Z2744 113),Z6532,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),(R (R Z5164 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2175 108),Z5870,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2952 113),Z6700,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4260 u86 86) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1452,(R Z5348 u86 86),Z1452,Z1452⟩,⟨Z2367,Z6079,Z2367,Z2367⟩,⟨Z3119,Z6930,Z3119,Z3119⟩⟩,⟨⟨Z684,(R Z4793 u86 86),Z684,Z684⟩,⟨Z1774,(R (R Z5475 u38 38) u102 102),Z1774,Z1774⟩,⟨(R u49 Z2549 49),Z6306,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3257 127),Z7346,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z88,Z3572,Z7765,Z88⟩,⟨Z953,(R (R (R Z5026 u38 38) u76 76) u102 102),Z953,Z953⟩,⟨(R Z2080 u102 102),(R (R Z5794 u38 38) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6563,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z3765,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5206 u86 86),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u108 Z2218 108),Z5968,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2990,Z6729,Z2990,Z2990⟩⟩,⟨⟨Z478,(R Z4389 u90 90),Z478,Z478⟩,⟨(R u32 Z1501 32),(R (R Z5379 u86 86) u100 100),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2397,Z6120,Z2397,Z2397⟩,⟨Z3183,Z6982,Z3183,Z3183⟩⟩,⟨⟨Z714,(R Z4839 u100 100),Z714,Z714⟩,⟨Z1824,(R Z5531 u90 90),Z1824,Z1824⟩,⟨(R u49 Z2610 49),Z6348,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7434,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1005,(R Z5076 u86 86),Z1005,Z1005⟩,⟨Z2122,(R (R Z5810 u38 38) u102 102),Z2122,Z2122⟩,⟨Z2859,Z6599,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3830,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5282 u38 38) u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6007,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u63 Z3025 63),(R Z6819 u28 28),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4712,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1536,(R Z5396 u86 86),Z1536,Z1536⟩,⟨Z2478,Z6159,Z2478,Z2478⟩,⟨Z3209,Z7067,Z3209,Z3209⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4883,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1911,(R Z5559 u90 90),Z1911,Z1911⟩,⟨Z2664,(R Z6452 u28 28),Z2664,Z2664⟩,⟨Z3328,(R Z7636 u28 28),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3452,(R Z7682 u28 28),(R u1 Z15 1)⟩,⟨(R u15 Z763 15),(R (R Z4939 u76 76) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2022,(R (R Z5676 u38 38) u102 102),Z2022,Z2022⟩,⟨(R u49 Z2706 49),(R Z6492 u28 28),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3690,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u24 Z1080 24),Z5135,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R Z2159 u44 44),Z5845,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2910 u88 88),Z6664,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z401,Z3883,Z401,Z401⟩,⟨Z1389,(R (R Z5333 u86 86) u90 90),Z1389,Z1389⟩,⟨Z2345,(R Z6056 u28 28),Z2345,Z2345⟩,⟨Z3099,Z6853,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4775 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1733 u38 38),(R Z5417 u86 86),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2528 113),Z6272,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3241 63),Z7167,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3519,Z7716,(R u1 Z42 1)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z4988 u76 76),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z2050,(R Z5776 u100 100),Z2050,Z2050⟩,⟨Z2762,Z6539,Z2762,Z2762⟩⟩,⟨⟨(R u65 Z238 65),Z3737,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,Z5175,Z1181,Z1181⟩,⟨Z2179,(R Z5907 u28 28),Z2179,Z2179⟩,⟨(R u113 Z2958 113),Z6706,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4276 u86 86) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1478,(R (R Z5353 u86 86) u100 100),Z1478,Z1478⟩,⟨Z2375,Z6090,Z2375,Z2375⟩,⟨(R u127 Z3151 127),Z6936,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,(R Z4798 u86 86),Z690,Z690⟩,⟨Z1788,(R (R Z5479 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6312,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3261 127),Z7361,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,Z7779,(R u1 Z92 1)⟩,⟨(R Z966 u81 81),(R Z5037 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2089,(R (R Z5798 u38 38) u102 102),Z2089,Z2089⟩,⟨(R u63 Z2821 63),Z6568,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3774,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5218,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u108 Z2225 108),Z5980,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3002,(R Z6767 u28 28),Z3002,Z3002⟩⟩,⟨⟨Z492,(R (R Z4589 u38 38) u102 102),Z492,Z492⟩,⟨Z1505,(R (R (R Z5383 u38 38) u86 86) u102 102),Z1505,Z1505⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6130,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3187,Z6992,Z3187,Z3187⟩⟩,⟨⟨Z718,(R Z4861 u100 100),Z718,Z718⟩,⟨Z1831,(R (R Z5546 u90 90) u100 100),Z1831,Z1831⟩,⟨(R u113 Z2624 113),Z6410,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3295 127),Z7442,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z149,Z3641,Z149,Z149⟩,⟨(R u82 Z1012 82),(R Z5081 u86 86),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2133,(R (R Z5814 u38 38) u102 102),Z2133,Z2133⟩,⟨(R u24 Z2874 24),Z6608,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z354,Z3848,Z354,Z354⟩,⟨Z1298,(R Z5314 u86 86),Z1298,Z1298⟩,⟨Z2303,Z6016,Z2303,Z2303⟩,⟨(R u127 Z3050 127),(R Z6826 u28 28),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4735 u76 76) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5400 u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u108 Z2493 108),Z6164,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3217,(R Z7112 u28 28),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z745 79),Z4891,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1920 u102 102),(R Z5566 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2669,(R Z6458 u28 28),Z2669,Z2669⟩,⟨Z3355,(R Z7643 u28 28),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R Z7686 u28 28),(R u65 Z21 65)⟩,⟨(R u15 Z767 15),(R (R Z4944 u76 76) u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2028,(R (R (R Z5754 u38 38) u100 100) u102 102),Z2028,Z2028⟩,⟨(R u49 Z2719 49),Z6500,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3696,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1092 24),(R Z5154 u100 100),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u108 Z2166 108),Z5856,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u49 Z2920 49),Z6671,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z405 u88 88),(R Z3988 u86 86),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1429,(R (R Z5337 u86 86) u90 90),Z1429,Z1429⟩,⟨Z2351,Z6063,Z2351,Z2351⟩,⟨Z3108,Z6870,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z656 79),(R Z4784 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1737 u38 38),(R Z5428 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2537 113),Z6286,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3249 127),Z7296,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3547,Z7732,(R u82 (R u65 Z64 65) 82)⟩,⟨Z922,(R (R Z5015 u76 76) u100 100),Z922,Z922⟩,⟨(R Z2054 u38 38),(R Z5783 u100 100),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2778 u38 38),Z6547,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,⟨(R u24 Z1186 24),(R (R Z5194 u86 86) u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2187,Z5943,Z2187,Z2187⟩,⟨Z2969,Z6711,Z2969,Z2969⟩⟩,⟨⟨Z455,(R Z4292 u86 86),Z455,Z455⟩,⟨Z1490,(R Z5360 u86 86),Z1490,Z1490⟩,⟨Z2381,Z6095,Z2381,Z2381⟩,⟨(R u127 Z3162 127),(R Z6971 u28 28),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,Z4810,Z694,Z694⟩,⟨(R Z1812 u100 100),Z5496,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2575 113),Z6334,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3265 63),Z7395,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3614,Z7830,(R u65 Z115 65)⟩,⟨(R u24 Z976 24),(R Z5050 u76 76),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2107,(R (R Z5802 u38 38) u102 102),Z2107,Z2107⟩,⟨(R u127 Z2840 127),Z6579,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3799,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1248,(R Z5222 u90 90),Z1248,Z1248⟩,⟨(R u108 Z2271 108),Z5988,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3012,(R Z6781 u28 28),Z3012,Z3012⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4609 u38 38) u102 102),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 Z1511 32),(R (R (R Z5387 u38 38) u86 86) u102 102),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6136,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3195,Z7006,Z3195,Z3195⟩⟩,⟨⟨Z722,(R Z4866 u100 100),Z722,Z722⟩,⟨Z1871,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2635 113),Z6436,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,Z7458,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z160,Z3649,Z160,Z160⟩,⟨Z1044,(R Z5085 u86 86),Z1044,Z1044⟩,⟨Z2141,Z5819,Z2141,Z2141⟩,⟨Z2880,Z6620,Z2880,Z2880⟩⟩,⟨⟨Z366,Z3860,Z366,Z366⟩,⟨(R (R Z1314 u18 18) u28 28),(R Z5319 u86 86),(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨Z2314,Z6024,Z2314,Z2314⟩,⟨(R u127 Z3061 127),Z6830,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z567,(R (R (R Z4742 u38 38) u76 76) u102 102),Z567,Z567⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5404 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2509 49),Z6234,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3222,(R Z7117 u28 28),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z749 79),Z4896,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1978,(R Z5577 u90 90),Z1978,Z1978⟩,⟨Z2673,(R Z6466 u28 28),Z2673,Z2673⟩,⟨Z3375,(R Z7649 u28 28),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,Z7694,(R u65 Z28 65)⟩,⟨(R u79 Z793 79),(R (R Z4949 u76 76) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2036,(R (R (R Z5758 u38 38) u100 100) u102 102),Z2036,Z2036⟩,⟨(R u113 Z2733 113),Z6522,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3703,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,(R (R Z5159 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2170,Z5864,Z2170,Z2170⟩,⟨(R u113 Z2940 113),Z6692,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4153 u38 38) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5343 u38 38) u86 86) u102 102),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2358,Z6071,Z2358,Z2358⟩,⟨(R u108 Z3113 108),Z6883,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4789 u86 86) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1762 u100 100),(R Z5470 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2543 49),Z6292,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3253 127),(R Z7340 u28 28),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,Z7751,(R u65 Z68 65)⟩,⟨Z949,(R (R (R Z5022 u38 38) u76 76) u102 102),Z949,Z949⟩,⟨Z2076,(R (R Z5790 u38 38) u102 102),Z2076,Z2076⟩,⟨(R Z2801 u86 86),Z6558,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z272 u38 38),Z3761,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1192 24),(R (R (R Z5199 u38 38) u86 86) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2210 u44 44),Z5956,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2981,Z6720,Z2981,Z2981⟩⟩,⟨⟨Z471,(R Z4303 u86 86),Z471,Z471⟩,⟨Z1496,(R (R Z5375 u86 86) u100 100),Z1496,Z1496⟩,⟨Z2390,Z6100,Z2390,Z2390⟩,⟨(R u127 Z3166 127),(R Z6978 u28 28),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z704,(R Z4819 u90 90),Z704,Z704⟩,⟨Z1817,Z5507,Z1817,Z1817⟩,⟨(R u49 Z2595 49),Z6340,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3270 63),(R Z7424 u28 28),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3618,Z7852,(R u65 Z126 65)⟩,⟨(R u82 Z998 82),Z5069,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2112,(R (R Z5806 u38 38) u102 102),Z2112,Z2112⟩,⟨(R u127 Z2849 127),Z6591,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3813,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1274,(R (R (R Z5268 u38 38) u100 100) u102 102),Z1274,Z1274⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z5995,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R Z3016 u90 90),Z6790,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z512,(R (R Z4617 u38 38) u102 102),Z512,Z512⟩,⟨(R u32 Z1515 32),(R Z5391 u86 86),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2454,Z6147,Z2454,Z2454⟩,⟨Z3200,Z7036,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4872 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),(R (R (R Z5555 u38 38) u90 90) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2652,Z6444,Z2652,Z2652⟩,⟨Z3324,Z7586,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z167,Z3665,Z167,Z167⟩,⟨Z1064,Z5090,Z1064,Z1064⟩,⟨Z2145,Z5832,Z2145,Z2145⟩,⟨Z2896,Z6628,Z2896,Z2896⟩⟩,⟨⟨Z380,Z3864,Z380,Z380⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5324 u86 86),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2327,Z6030,Z2327,Z2327⟩,⟨Z3071,Z6839,Z3071,Z3071⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4752 u86 86),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5408 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2516 49),(R Z6246 u28 28),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3226,Z7131,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4905 u76 76) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2001,(R Z5611 u100 100),Z2001,Z2001⟩,⟨Z2686,(R Z6480 u28 28),Z2686,Z2686⟩,⟨Z3397,(R Z7656 u28 28),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3437,(R Z7670 u28 28),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2015,Z5635,Z2015,Z2015⟩,⟨(R Z2698 u100 100),(R Z6488 u28 28),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R Z190 u100 100),Z3684,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1075 u81 81),(R Z5114 u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2156,Z5840,Z2156,Z2156⟩,⟨(R Z2907 u88 88),Z6659,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z394,Z3875,Z394,Z394⟩,⟨Z1377,(R (R (R Z5330 u86 86) u90 90) u100 100),Z1377,Z1377⟩,⟨Z2342,Z6042,Z2342,Z2342⟩,⟨(R (R Z3095 u28 28) u44 44),Z6846,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4770 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5414 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2525 113),Z6260,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3235 63),Z7141,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3505,Z7703,(R u1 Z37 1)⟩,⟨(R u82 Z906 82),(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2047,(R Z5771 u100 100),Z2047,Z2047⟩,⟨(R u113 Z2745 113),Z6535,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3722,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),Z5166,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2176 108),Z5875,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2953 113),Z6702,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4264 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1454,(R Z5349 u86 86),Z1454,Z1454⟩,⟨(R Z2369 u38 38),Z6080,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3127 63),Z6931,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z686,(R Z4795 u86 86),Z686,Z686⟩,⟨Z1783,(R (R Z5476 u38 38) u102 102),Z1783,Z1783⟩,⟨(R u113 Z2568 113),Z6308,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3258 127),Z7350,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,Z7766,(R u1 Z89 1)⟩,⟨Z961,(R (R (R Z5027 u38 38) u76 76) u102 102),Z961,Z961⟩,⟨(R Z2081 u100 100),(R (R Z5795 u38 38) u102 102),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2806,Z6564,Z2806,Z2806⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3767,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 Z1198 24),(R Z5207 u86 86),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u108 Z2219 108),Z5970,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2992,Z6730,Z2992,Z2992⟩⟩,⟨⟨Z481,(R Z4397 u90 90),Z481,Z481⟩,⟨(R u32 Z1502 32),(R (R Z5380 u86 86) u100 100),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2398 u102 102),(R Z6122 u28 28),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3184,Z6983,Z3184,Z3184⟩⟩,⟨⟨Z715,Z4843,Z715,Z715⟩,⟨Z1825,(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),Z1825,Z1825⟩,⟨(R u113 Z2621 113),(R Z6402 u28 28),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),Z7435,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z139,Z139⟩,⟨Z1006,(R (R Z5078 u86 86) u100 100),Z1006,Z1006⟩,⟨Z2125,(R (R Z5811 u38 38) u102 102),Z2125,Z2125⟩,⟨Z2870,Z6600,Z2870,Z2870⟩⟩,⟨⟨(R u79 Z344 79),Z3832,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1287 u81 81),(R (R Z5283 u38 38) u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2300,Z6008,Z2300,Z2300⟩,⟨(R u63 Z3037 63),(R Z6820 u28 28),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4724,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z5397 u86 86),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R Z2479 u44 44),Z6160,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3210,(R Z7070 u28 28),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z742 79),Z4884,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,(R Z5560 u90 90),Z1912,Z1912⟩,⟨Z2665,(R Z6454 u28 28),Z2665,Z2665⟩,⟨Z3351,(R Z7640 u28 28),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,(R Z7683 u28 28),(R u1 Z18 1)⟩,⟨(R u32 (R u15 Z764 15) 32),(R (R Z4940 u76 76) u86 86),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z2024,(R (R Z5679 u38 38) u102 102),Z2024,Z2024⟩,⟨(R u49 Z2707 49),Z6494,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z194,Z3691,Z194,Z194⟩,⟨Z1086,Z5136,Z1086,Z1086⟩,⟨(R u108 Z2163 108),Z5851,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z2911 u88 88),Z6667,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z402 u88 88),Z3885,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1390,(R (R Z5334 u86 86) u90 90),Z1390,Z1390⟩,⟨Z2347,Z6058,Z2347,Z2347⟩,⟨(R u108 Z3100 108),Z6854,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4780,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1734 u38 38),(R Z5419 u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2530 113),Z6280,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3242 63),Z7169,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,Z7727,(R u1 Z44 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R (R Z4993 u38 38) u76 76) u102 102),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z2051 u38 38),(R Z5779 u100 100),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2768,Z6540,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z239 65),Z3741,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1183 24),Z5178,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2180,Z5915,Z2180,Z2180⟩,⟨Z2961,Z6707,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4280 u38 38) u86 86) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1479,(R (R (R Z5354 u38 38) u86 86) u102 102),Z1479,Z1479⟩,⟨Z2377,Z6091,Z2377,Z2377⟩,⟨(R u127 Z3152 127),Z6937,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,(R Z4803 u100 100),Z691,Z691⟩,⟨Z1789,(R (R Z5480 u38 38) u102 102),Z1789,Z1789⟩,⟨(R u113 Z2572 113),Z6316,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3262 127),Z7368,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z7793,(R u1 Z100 1)⟩,⟨(R Z967 u81 81),(R Z5042 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2095,(R (R Z5799 u38 38) u102 102),Z2095,Z2095⟩,⟨(R u63 Z2826 63),Z6571,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z3793,Z300,Z300⟩,⟨(R u24 Z1205 24),Z5219,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2229,(R Z5982 u28 28),Z2229,Z2229⟩,⟨Z3003,Z6768,Z3003,Z3003⟩⟩,⟨⟨Z503,(R (R Z4593 u38 38) u102 102),Z503,Z503⟩,⟨Z1506,(R (R (R Z5384 u38 38) u86 86) u102 102),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3188,Z6998,Z3188,Z3188⟩⟩,⟨⟨Z719,(R Z4862 u100 100),Z719,Z719⟩,⟨Z1834,(R (R Z5547 u90 90) u100 100),Z1834,Z1834⟩,⟨(R u113 Z2632 113),Z6412,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3296 127),Z7444,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z150,Z3642,Z150,Z150⟩,⟨Z1016,(R Z5082 u86 86),Z1016,Z1016⟩,⟨Z2134,(R (R Z5815 u38 38) u102 102),Z2134,Z2134⟩,⟨(R u24 Z2875 24),Z6615,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z357,Z3849,Z357,Z357⟩,⟨Z1307,(R Z5315 u86 86),Z1307,Z1307⟩,⟨Z2304,Z6019,Z2304,Z2304⟩,⟨(R u127 Z3051 127),(R Z6827 u28 28),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4737 u76 76) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5401 u86 86),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨Z2494,Z6166,Z2494,Z2494⟩,⟨Z3218,(R Z7114 u28 28),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z746 79),Z4892,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1922 u102 102),(R Z5567 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2670,(R Z6459 u28 28),Z2670,Z2670⟩,⟨Z3357,(R Z7645 u28 28),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3462,(R Z7687 u28 28),(R u65 Z23 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R Z4945 u76 76) u86 86),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2029,(R (R (R Z5755 u38 38) u100 100) u102 102),Z2029,Z2029⟩,⟨(R u113 Z2727 113),Z6504,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3697,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1096,(R Z5156 u100 100),Z1096,Z1096⟩,⟨Z2167,Z5857,Z2167,Z2167⟩,⟨(R u49 Z2921 49),Z6672,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z406,(R (R Z4060 u76 76) u86 86),Z406,Z406⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5339 u86 86) u90 90),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2352,Z6064,Z2352,Z2352⟩,⟨(R u108 Z3109 108),Z6873,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4785 u86 86) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5430 u90 90),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6288,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3250 127),Z7305,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3551,Z7734,(R u65 Z65 65)⟩,⟨Z940,(R (R Z5016 u76 76) u100 100),Z940,Z940⟩,⟨Z2064,(R Z5786 u100 100),Z2064,Z2064⟩,⟨Z2781,Z6548,Z2781,Z2781⟩⟩,⟨⟨Z268,Z3758,Z268,Z268⟩,⟨(R u32 (R u24 Z1187 24) 32),(R Z5195 u86 86),(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2189,Z5951,Z2189,Z2189⟩,⟨Z2972,Z6712,Z2972,Z2972⟩⟩,⟨⟨Z459,(R Z4296 u86 86),Z459,Z459⟩,⟨Z1491,(R Z5361 u86 86),Z1491,Z1491⟩,⟨Z2384,Z6096,Z2384,Z2384⟩,⟨(R u127 Z3163 127),(R Z6972 u28 28),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,(R Z4813 u90 90),Z695,Z695⟩,⟨(R Z1813 u100 100),Z5502,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6336,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3267 63),Z7396,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3615,Z7831,(R u65 Z116 65)⟩,⟨(R u24 Z977 24),(R Z5051 u76 76),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2108,(R (R Z5803 u38 38) u102 102),Z2108,Z2108⟩,⟨(R u127 Z2841 127),Z6580,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3800,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1259,(R Z5230 u90 90),Z1259,Z1259⟩,⟨(R u108 Z2274 108),Z5991,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3013 u90 90),Z6782,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4611 u38 38) u102 102),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 Z1512 32),(R (R (R Z5388 u38 38) u86 86) u102 102),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6139,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3196,Z7020,Z3196,Z3196⟩⟩,⟨⟨Z723,(R (R Z4869 u38 38) u102 102),Z723,Z723⟩,⟨Z1885,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1885,Z1885⟩,⟨(R u113 Z2636 113),Z6438,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3319,Z7472,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z161,Z3654,Z161,Z161⟩,⟨Z1046,(R Z5086 u86 86),Z1046,Z1046⟩,⟨Z2142,Z5820,Z2142,Z2142⟩,⟨Z2886,Z6623,Z2886,Z2886⟩⟩,⟨⟨(R u24 Z369 24),Z3861,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1341,(R Z5320 u86 86),Z1341,Z1341⟩,⟨Z2318,Z6026,Z2318,Z2318⟩,⟨(R u127 Z3062 127),Z6832,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z576,(R Z4745 u76 76),Z576,Z576⟩,⟨(R u32 (R u24 Z1621 24) 32),(R Z5405 u86 86),(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,⟨(R u49 Z2510 49),Z6236,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3223,Z7125,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z750 79),Z4898,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1989,(R Z5581 u90 90),Z1989,Z1989⟩,⟨Z2678,(R Z6467 u28 28),Z2678,Z2678⟩,⟨Z3378,(R Z7650 u28 28),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3498,Z7695,(R u65 Z30 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4950 u76 76) u86 86),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2037,(R (R (R Z5759 u38 38) u100 100) u102 102),Z2037,Z2037⟩,⟨(R u113 Z2738 113),Z6524,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3710,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,(R (R Z5160 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2172,Z5866,Z2172,Z2172⟩,⟨(R u113 Z2943 113),Z6695,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4169,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5344 u86 86),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2360,Z6072,Z2360,Z2360⟩,⟨(R u108 Z3114 108),(R Z6889 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z671,(R (R (R Z4790 u38 38) u86 86) u102 102),Z671,Z671⟩,⟨(R Z1763 u102 102),(R Z5471 u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2544 49),Z6298,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3254 127),(R Z7341 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3563,Z7752,(R u82 (R u65 Z69 65) 82)⟩,⟨Z950,(R (R (R Z5023 u38 38) u76 76) u102 102),Z950,Z950⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z5791 u38 38) u102 102),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6559,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z275,Z3762,Z275,Z275⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5200 u86 86),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R Z2212 u44 44),Z5958,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2984,Z6721,Z2984,Z2984⟩⟩,⟨⟨Z472,(R Z4308 u86 86),Z472,Z472⟩,⟨Z1497,(R (R Z5376 u86 86) u100 100),Z1497,Z1497⟩,⟨Z2393,Z6106,Z2393,Z2393⟩,⟨Z3175,(R Z6979 u28 28),Z3175,Z3175⟩⟩,⟨⟨Z705,(R Z4823 u90 90),Z705,Z705⟩,⟨Z1819,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1819,Z1819⟩,⟨(R u49 Z2596 49),Z6342,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7427 u28 28),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3619,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z999 82),(R Z5073 u86 86),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2113,(R (R Z5807 u38 38) u102 102),Z2113,Z2113⟩,⟨(R u127 Z2850 127),Z6592,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3817,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5274 u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5996,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨(R Z3017 u90 90),Z6791,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4620 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1516 32),(R Z5393 u86 86),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2470,Z6148,Z2470,Z2470⟩,⟨Z3201,Z7058,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4873 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1894 u38 38),(R (R (R Z5556 u38 38) u90 90) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2656,Z6447,Z2656,Z2656⟩,⟨Z3325,Z7630,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z173,Z3666,Z173,Z173⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5093 u38 38) u102 102),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2146,Z5833,Z2146,Z2146⟩,⟨Z2897,Z6632,Z2897,Z2897⟩⟩,⟨⟨Z383,Z3866,Z383,Z383⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5325 u86 86),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2329,Z6031,Z2329,Z2329⟩,⟨Z3073,Z6841,Z3073,Z3073⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4759 u38 38) u102 102),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5409 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2517 49),(R Z6248 u28 28),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3227,Z7133,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2002,(R Z5614 u100 100),Z2002,Z2002⟩,⟨Z2688,(R Z6482 u28 28),Z2688,Z2688⟩,⟨Z3420,(R Z7657 u28 28),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32404 ok32404)
