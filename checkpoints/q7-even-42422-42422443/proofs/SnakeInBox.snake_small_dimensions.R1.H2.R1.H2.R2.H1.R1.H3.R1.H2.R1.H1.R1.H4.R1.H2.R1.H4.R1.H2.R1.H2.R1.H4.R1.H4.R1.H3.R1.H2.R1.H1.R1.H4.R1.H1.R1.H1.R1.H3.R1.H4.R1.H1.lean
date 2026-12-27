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
private def s37996 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1056887) (lf 882803388063383602) (lf 57349)) (node (lf 270359) (lf 981863889643962384) (lf 270359) (lf 270359)) (node (lf 614467) (lf 9297996777246626889772) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1004413780866187334) (lf 7047274567) (lf 7047274567))) (node (node (lf 11342520455) (lf 3424537) (lf 1062963874825601098) (lf 11342520455)) (node (lf 1384489) (lf 954848888546885656) (lf 1384489) (lf 1384489)) (node (lf 1495254456089526340) (lf 963886874261880884) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 68727060930605) (lf 8707754990291166740488) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7600842263877932630150) (lf 3375437) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 1135043453861691416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 1004393985495842824) (lf 117112149942421) (lf 117112149942421)) (node (lf 7718199347) (lf 111060607123476) (lf 7718199347) (lf 7718199347))) (node (node (lf 5838675991) (lf 3506557) (lf 5838675991) (lf 5838675991)) (node (lf 35737953443865) (lf 7895981175048344272936) (lf 35737953443865) (lf 35737953443865)) (node (lf 8389369941) (lf 1062972119015325738) (lf 8389369941) (lf 8389369941)) (node (lf 66528306077753) (lf 101167015591986) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1089541) (lf 2023647) (lf 8117450199120411656248) (lf 1089541)) (node (lf 1237135) (lf 9150341744470226436112) (lf 1237135) (lf 1237135)) (node (lf 12027736546106338197510) (lf 819750793317351470) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908841) (lf 127557309030504) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3162411) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 927836086473162776) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 981884780365217846) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135037413930598572) (lf 91268860657676) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 936828446616682632) (lf 3473751) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864371) (lf 774704902110019612) (lf 64325255864371) (lf 64325255864371)) (node (lf 1540295949585891398) (lf 1004393985764278284) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 68727597867093) (lf 114359141892116) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10330428900450345598996) (lf 13086752792) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 94902964506261946789871642) (lf 1134999473396023336) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1135028616763703452) (lf 1704127) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 136905641238713) (lf 127555697705016) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1613957) (lf 1056833) (lf 114362363183164) (lf 1613957)) (node (lf 532513) (lf 954842291477315600) (lf 532513) (lf 532513)) (node (lf 1712325) (lf 1080959575597252654) (lf 1712325) (lf 1712325)) (node (lf 136905372803301) (lf 666607515668217864) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3020136461) (lf 3424567) (lf 3020136461) (lf 3020136461)) (node (lf 1053944579064430763) (lf 117653515960344) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 102158438020455122562727954) (lf 9298140900131284402234) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943791) (lf 7231952416195958210572) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 3195235) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 963856087936040988) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 1004403881905946644) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104933028053) (lf 8707854076080038838292) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14698111123) (lf 95661001654307) (lf 14698111123) (lf 14698111123)) (node (lf 33539064504349) (lf 7896161319033439420456) (lf 33539064504349) (lf 33539064504349)) (node (lf 106994141370981130044981282) (lf 1004413779524010034) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16846315707) (lf 120959433146436) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13356032135) (lf 3178761) (lf 8707773037675025088580) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 981863889644290064) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314800843) (lf 927843783054671924) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846266603) (lf 115457848393736) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140973575) (lf 3473729) (lf 1140973575) (lf 1140973575)) (node (lf 1433647) (lf 116553870213144) (lf 1433647) (lf 1433647)) (node (lf 51132995624981) (lf 1135039055815114816) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303419347177) (lf 936859782563315724) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 83418980840616371656237074) (lf 3506545) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953558581) (lf 1080949679992602652) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675210) (lf 1004411579695415334) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986667575) (lf 891803990382575654) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280076) (lf 138546787147828) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 927836086473228332) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 1062954527768805432) (lf 7852630117) (lf 7852630117)) (node (lf 114852675792889672121417788) (lf 15570960488) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 77978150488493595035746308) (lf 974959) (lf 990906279176929330) (lf 77978150488493595035746308)) (node (lf 188431) (lf 6198808649475800924176) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 981879282807078956) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 1004423676470984774) (lf 7986798631) (lf 7986798631))) (node (node (lf 756683911430455428) (lf 3359007) (lf 8707809069770579001418) (lf 756683911430455428)) (node (lf 57728185999369) (lf 92362466721816) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 1135023662652096564) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 1062963870396416008) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1224996691971784716) (lf 3408207) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 92487031319405306755432466) (lf 6715371533333206204444) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14832803989) (lf 105012487749640) (lf 14832803989) (lf 14832803989)) (node (lf 16443662515) (lf 127553281785876) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642899) (lf 3408255) (lf 14429642899) (lf 14429642899)) (node (lf 94298575369917379513745432) (lf 783718698434543656) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 8389369885) (lf 12819300408) (lf 8389369885) (lf 8389369885)) (node (lf 13872496543863466164280) (lf 115460666966066) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1409392645) (lf 1827007) (lf 936859785516105784) (lf 1409392645)) (node (lf 1826959) (lf 774698305040252944) (lf 1826959) (lf 1826959)) (node (lf 13893165191) (lf 981880382318608430) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642281) (lf 1004423677276291154) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624369291) (lf 3309867) (lf 13624369291) (lf 13624369291)) (node (lf 90068884532267570048622626) (lf 1135001672419213336) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092016033906830) (lf 9150512902146787754038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 9395732492) (lf 7584211047) (lf 7584211047))) (node (node (lf 1204243) (lf 3391835) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 9150359765465805717532) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134471) (lf 882810539720867852) (lf 14430134471) (lf 14430134471)) (node (lf 68727329300565) (lf 8117450179329202356244) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1269787) (lf 136352529055768) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 9150404808059149271080) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 14765514844) (lf 1827023) (lf 1827023)) (node (lf 16712016057) (lf 13288128572) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 2617319431) (lf 141304157634800) (lf 1098986069003108412) (lf 2617319431)) (node (lf 352291) (lf 1134986279256490000) (lf 352291) (lf 352291)) (node (lf 1613961) (lf 9298113871936450363438) (lf 1613961) (lf 1613961)) (node (lf 136904835899561) (lf 9002677715489687502856) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 95118293049483) (lf 3211577) (lf 95118293049483) (lf 95118293049483)) (node (lf 1417261) (lf 138546787024920) (lf 1417261) (lf 1417261)) (node (lf 133605361377491) (lf 1117005965339246656) (lf 133605361377491) (lf 133605361377491)) (node (lf 8855513644349823500462) (lf 8117396131735627300876) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161436819) (lf 3178857) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 1134992876326256668) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694811) (lf 114362028294164) (lf 67626072694811) (lf 67626072694811)) (node (lf 1135043461982863588) (lf 101166210285606) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 8043618171440365453450) (lf 107214597963828) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 8855401018067335692328) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 1062972119552196658) (lf 1876163) (lf 1876163)) (node (lf 9298289549712696230074) (lf 13960265798) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 22541129293831) (lf 3326217) (lf 1098992671441977412) (lf 22541129293831)) (node (lf 127005338443943) (lf 9298086833846011674640) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173196812426) (lf 1116994970222805044) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 134149546344456) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723147) (lf 3178821) (lf 5301723147) (lf 5301723147)) (node (lf 11142328850567594852390) (lf 136347495432216) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045637) (lf 9298140914424935563348) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011731837160) (lf 990906276626792460) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117108525670547) (lf 3277173) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558569) (lf 8043735265026314502172) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 1004423674323501094) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16712130743) (lf 108863060230186) (lf 16712130743) (lf 16712130743))) (node (node (lf 121506572230805) (lf 113262784528448) (lf 121506572230805) (lf 121506572230805)) (node (lf 516143) (lf 1080958476085526572) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 122609103093820) (lf 16443580645) (lf 16443580645)) (node (lf 139105067180253) (lf 127557442535506) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1597573) (lf 2105583) (lf 114361557811256) (lf 1597573)) (node (lf 1319063) (lf 702640711002193936) (lf 1319063) (lf 1319063)) (node (lf 5704818693) (lf 7822347323339725979692) (lf 5704818693) (lf 5704818693)) (node (lf 15638257863) (lf 122609506795594) (lf 15638257863) (lf 15638257863))) (node (node (lf 5033271307) (lf 3490079) (lf 1044956073788506204) (lf 5033271307)) (node (lf 11342766217) (lf 954855485616750616) (lf 11342766217) (lf 11342766217)) (node (lf 1504262753983479822) (lf 1117012562409111604) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 139104396091621) (lf 8707854069482969071624) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 114908697059469) (lf 3195219) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213598867) (lf 7822176177757792567324) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206597) (lf 1004411577682149384) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315699) (lf 801722101559345172) (lf 16846315699) (lf 16846315699))) (node (node (lf 963870385950048390) (lf 13086654499) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16644513974) (lf 819747494782468136) (lf 16644513974) (lf 16644513974)) (node (lf 139103053766869) (lf 1826876) (lf 139103053766869) (lf 139103053766869)) (node (lf 16712130805) (lf 134152364916786) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 10000343173) (lf 8658067569) (lf 990906279579582520) (lf 10000343173)) (node (lf 2214830097) (lf 783705503489703952) (lf 2214830097) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 819750793988456494) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044840) (lf 1062977068226936936) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 1140957195) (lf 3359023) (lf 1140957195) (lf 1140957195)) (node (lf 96218878664843) (lf 1080959575597105176) (lf 96218878664843) (lf 96218878664843)) (node (lf 16174948497) (lf 927843783054721082) (lf 16174948497) (lf 16174948497)) (node (lf 7449960495) (lf 13959790604) (lf 7449960495) (lf 7449960495))) (node (node (lf 5570207763) (lf 3375457) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 7600842270470639566876) (lf 1499191) (lf 1499191)) (node (lf 16577650839) (lf 122609506287628) (lf 16577650839) (lf 16577650839)) (node (lf 112434676557187077582258228) (lf 8117477200926966628372) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 6107127827) (lf 107212853215260) (lf 6107127827) (lf 6107127827)) (node (lf 1126004372998078618) (lf 927833887450071080) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 193522637176864) (lf 15838576703) (lf 193522637176864) (lf 193522637176864)) (node (lf 8389615675) (lf 14764703804) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 1062960569982206012) (lf 9597689991)) (node (lf 11544100996) (lf 9297978747454954586128) (lf 11544100996) (lf 11544100996)) (node (lf 1044949476048404616) (lf 837769590141796404) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16175145129) (lf 8117333079141820743688) (lf 16175145129) (lf 16175145129))) (node (node (lf 95118293049477) (lf 3440955) (lf 95118293049477) (lf 95118293049477)) (node (lf 59927477723149) (lf 954863182198259736) (lf 59927477723149) (lf 59927477723149)) (node (lf 8929206034056162730178) (lf 1080980466318344256) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13577380161132323242088) (lf 882782497342455820) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 46731190509587) (lf 3342697) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968418983) (lf 7822257242551085383708) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 1099000914557960212) (lf 121510733439179) (lf 121510733439179)) (node (lf 1135043461982748884) (lf 111061815083046) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 33537319477269) (lf 13086752820) (lf 33537319477269) (lf 33537319477269)) (node (lf 35738221912093) (lf 9298239969427482083368) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990891) (lf 1004410481391730744) (lf 1990891) (lf 1990891)) (node (lf 70926889558125) (lf 13960298570) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 22541666230281) (lf 3490065) (lf 8707854102468317904964) (lf 22541666230281)) (node (lf 100617059360903) (lf 9298239956233342550032) (lf 100617059360903) (lf 100617059360903)) (node (lf 5033730061) (lf 117653516058676) (lf 5033730061) (lf 5033730061)) (node (lf 9224444023324234301610) (lf 936849886690082824) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956871) (lf 3293509) (lf 9731956871) (lf 9731956871)) (node (lf 96218744414351) (lf 1135020364117164056) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509764628) (lf 122604673818632) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1153054011597586640) (lf 8707908114877520871436) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 116558702747794) (lf 3449251) (lf 116558702747794) (lf 116558702747794)) (node (lf 66524279136297) (lf 9150666010240467468316) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369947) (lf 12819185706) (lf 8389369947) (lf 8389369947)) (node (lf 16577781943) (lf 120957688315946) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506840682637) (lf 131954482479168) (lf 121506840682637) (lf 121506840682637)) (node (lf 70922862567481) (lf 819749694476828716) (lf 70922862567481) (lf 70922862567481)) (node (lf 15906676933) (lf 1004411581708681284) (lf 15906676933) (lf 15906676933)) (node (lf 139104664527069) (lf 129757136912476) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1204363) (lf 2056431) (lf 7305793459875714990136) (lf 1204363)) (node (lf 1269911) (lf 6346436645261274316816) (lf 1269911) (lf 1269911)) (node (lf 1630279) (lf 9298113870836938735660) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1099000918181838922) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033517067) (lf 3227943) (lf 9003002015344788996178) (lf 5033517067)) (node (lf 12416524425) (lf 783720896249823256) (lf 12416524425) (lf 12416524425)) (node (lf 114912858300559) (lf 1135043453861691444) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135039063399416036) (lf 7231790286609372577804) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 114909770817677) (lf 3424597) (lf 114909770817677) (lf 114909770817677)) (node (lf 133053390676114) (lf 9150341751067296202780) (lf 133053390676114) (lf 133053390676114)) (node (lf 9003002017000365523092) (lf 1004418174752014344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306159701) (lf 936849887495389204) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 18143619751945) (lf 13086654488) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 954855485616848936) (lf 1531963) (lf 1531963)) (node (lf 138553297944788) (lf 14966898758) (lf 138553297944788) (lf 138553297944788)) (node (lf 141303956283625) (lf 111063023042616) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1155205) (lf 1056889) (lf 8560280143281303289912) (lf 1155205)) (node (lf 4362346521) (lf 9297942718657935556624) (lf 4362346521) (lf 4362346521)) (node (lf 15638077639) (lf 9150422825756193669166) (lf 15638077639) (lf 15638077639)) (node (lf 132506789404841) (lf 7453115184498247565320) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 24740957921293) (lf 3162419) (lf 24740957921293) (lf 24740957921293)) (node (lf 129204227498123) (lf 102258474123288) (lf 129204227498123) (lf 129204227498123)) (node (lf 50033483997203) (lf 1116994970222854202) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194343) (lf 129751768203276) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 3490145) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 819740897712701468) (lf 65424767508503) (lf 65424767508503)) (node (lf 2040023) (lf 1099000914021089292) (lf 2040023) (lf 2040023)) (node (lf 139104933028083) (lf 8117513229723985657876) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10537361547) (lf 954855485616750627) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026797) (lf 1116985074618204200) (lf 35738222026797) (lf 35738222026797)) (node (lf 942183) (lf 16376389748) (lf 942183) (lf 942183)) (node (lf 16980599019) (lf 108864805060676) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208351879) (lf 3326211) (lf 1062970465587003452) (lf 11208351879)) (node (lf 15302230148) (lf 8855274904083629555728) (lf 15302230148) (lf 15302230148)) (node (lf 5302214667) (lf 1080963973643681844) (lf 5302214667) (lf 5302214667)) (node (lf 7449976939) (lf 107761266884616) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907278172292) (lf 3350935) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15906218155) (lf 102258876825624) (lf 15906218155) (lf 15906218155)) (node (lf 8929206034056095482002) (lf 1080983764853276736) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657395039200723048) (lf 7453367388276404027404) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 46731190509573) (lf 3375473) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 927827290380304412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 1004400584578973734) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121147479) (lf 127554489745446) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569869) (lf 119859854393396) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570810925) (lf 7600842279266732589100) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 122609506648120) (lf 1876069) (lf 1876069)) (node (lf 68726792364093) (lf 129755928952906) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9740061028098951421958) (lf 3277077) (lf 9003074065242245660740) (lf 9740061028098951421958)) (node (lf 1035927981531660455) (lf 85765396856856) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 7315628101) (lf 138546787123252) (lf 7315628101) (lf 7315628101)) (node (lf 8389501035) (lf 7453367386077380771848) (lf 8389501035) (lf 8389501035))) (node (node (lf 13892706443) (lf 3260743) (lf 13892706443) (lf 13892706443)) (node (lf 855780147877691534) (lf 1135023662652096536) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916693) (lf 14966980671) (lf 14295916693) (lf 14295916693)) (node (lf 7852679219) (lf 97866467393556) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 66524816023605) (lf 6862963506918730334248) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369947) (lf 1004411579963850794) (lf 8389369947) (lf 8389369947)) (node (lf 66528440393833) (lf 8117450191423830261802) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 990879889489084556) (lf 79168327057424) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705568800) (lf 7600896322462261133356) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876165) (lf 1004423676336767044) (lf 1876165) (lf 1876165)) (node (lf 1153060609606910172) (lf 134156257230956) (lf 1153060609606910172) (lf 1153060609606910172)))))) (node (node (node (node (node (lf 155653) (lf 1056879) (lf 114361155158066) (lf 155653)) (node (lf 270351) (lf 1080943082922508304) (lf 270351) (lf 270351)) (node (lf 680003) (lf 927836086473326636) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 114362498408518) (lf 7047274535) (lf 7047274535))) (node (node (lf 92918464454789) (lf 3391773) (lf 1098992671844630602) (lf 92918464454789)) (node (lf 31338833174537) (lf 1080949679992307736) (lf 31338833174537) (lf 31338833174537)) (node (lf 1495254454881517580) (lf 981901273039798324) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 7584194605) (lf 8117477194329896861704) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 3391821) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 6346436651858344083484) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 12818907144) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577896691) (lf 13959856148) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691175955) (lf 3539325) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023593) (lf 9150359772062875484200) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241820701) (lf 1099000916034355242) (lf 6241820701) (lf 6241820701)) (node (lf 70926621024313) (lf 11945869362) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 872488965) (lf 2023615) (lf 8560172056890246201400) (lf 872488965)) (node (lf 1564823) (lf 9297915697060171284496) (lf 1564823) (lf 1564823)) (node (lf 12027736550504384708614) (lf 837765192095268910) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66527500754985) (lf 129757339058284) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476787339) (lf 3195179) (lf 11476787339) (lf 11476787339)) (node (lf 32438747504683) (lf 954857684640038936) (lf 32438747504683) (lf 32438747504683)) (node (lf 8191291231262545068174) (lf 1080963973643763766) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1135039063399366828) (lf 93467883945996) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 936836693155233932) (lf 3490135) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 33538661834773) (lf 7600833263271384809500) (lf 33538661834773) (lf 33538661834773)) (node (lf 1540278906820018198) (lf 12818939916) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 68727597867061) (lf 1098959680723976212) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330428896601853558792) (lf 116561319460888) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550665770) (lf 6863008542915004121128) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138553297895580) (lf 1827024) (lf 138553297895580) (lf 138553297895580)) (node (lf 16712114361) (lf 129754720993336) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1105927) (lf 17249050873) (lf 945863679390810172) (lf 1105927)) (node (lf 10805813393) (lf 981863889644191760) (lf 10805813393) (lf 10805813393)) (node (lf 15638077637) (lf 1116988373153087534) (lf 15638077637) (lf 15638077637)) (node (lf 16175145189) (lf 7231790284410349322248) (lf 16175145189) (lf 16175145189))) (node (node (lf 80999653353768227677749252) (lf 3506487) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1053937981860438154) (lf 119852807651352) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 102158438020456222074355730) (lf 9298239979323086733370) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911055) (lf 7453313345080875483148) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 3228003) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730988573316399126) (lf 981870486713958428) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 67626206978131) (lf 122605479100436) (lf 67626206978131) (lf 67626206978131)) (node (lf 136905641205973) (lf 9003001981259928535060) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12550627467) (lf 95662008336430) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860085) (lf 8043735271623384268840) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892581) (lf 122609506598962) (lf 1892581) (lf 1892581)) (node (lf 16846250203) (lf 127556503011396) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 7305658333200028598407) (lf 3211529) (lf 945870284111102020) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 1080943082922835984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173398212802) (lf 954865381221548084) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15906726091) (lf 120955406614536) (lf 15906726091) (lf 15906726091))) (node (node (lf 3154255887) (lf 3506497) (lf 3154255887) (lf 3154255887)) (node (lf 61026049810471) (lf 117653516058648) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158341) (lf 1135043453861691456) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507057856721) (lf 8117477196528920117260) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 83418980840614172431630340) (lf 3539313) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813353) (lf 1116978477548437532) (lf 31339772813353) (lf 31339772813353)) (node (lf 8191345281055680184474) (lf 1004413778718703654) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712130803) (lf 101166478721066) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663780156267462668) (lf 138551552344116) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 954857684640104492) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 1099000916973879352) (lf 7315693637) (lf 7315693637)) (node (lf 114852675792886373586534460) (lf 15839395948) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1106053) (lf 14093889000144529899582) (lf 1098992670234017842) (lf 1106053)) (node (lf 516111) (lf 6420169578360718196752) (lf 516111) (lf 516111)) (node (lf 1728707) (lf 1080958476085624876) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1062972120894373958) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3408159) (lf 8707854105766852788298) (lf 1138699)) (node (lf 1333096278779019272) (lf 819747494782369816) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 61028197556295) (lf 1080981565829988404) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091627) (lf 8117513223126915891208) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1224996691971784712) (lf 3457359) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 102816619585683) (lf 6862945485923151052828) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443416773) (lf 122604673794056) (lf 16443416773) (lf 16443416773)) (node (lf 16577880275) (lf 129752305074196) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159239) (lf 3441023) (lf 12282159239) (lf 12282159239)) (node (lf 94300641405253634983526424) (lf 7822203205952626606120) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8389369941) (lf 14966784056) (lf 8389369941) (lf 8389369941)) (node (lf 13872528070710259417144) (lf 120958225186866) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 4630618117) (lf 9445859000902036996286) (lf 8117477220718175928376) (lf 4630618117)) (node (lf 8191210140627507527822) (lf 7600833256674315042832) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15503909063) (lf 1080959575597154350) (lf 15503909063) (lf 15503909063)) (node (lf 13282196226605860044900) (lf 1062972121699680338) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624500363) (lf 3326251) (lf 13624500363) (lf 13624500363)) (node (lf 90068884478223274941366282) (lf 95661001654296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174948559) (lf 9150539923744552026166) (lf 16174948559) (lf 16174948559)) (node (lf 7584211023) (lf 107761535320076) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 3473755) (lf 1543675923) (lf 1543675923)) (node (lf 64325524332597) (lf 9297933718055750565916) (lf 64325524332597) (lf 64325524332597)) (node (lf 16577650899) (lf 1004410478438940684) (lf 16577650899) (lf 16577650899)) (node (lf 68727329169461) (lf 8707745989688981749780) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1946378251) (lf 756690501989851164) (lf 1946378251) (lf 1946378251)) (node (lf 138001260109979) (lf 837761893963087912) (lf 138001260109979) (lf 138001260109979)) (node (lf 23623368796) (lf 14967079004) (lf 23623368796) (lf 23623368796)) (node (lf 9445854497302812360888) (lf 13556596796) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 4764803079) (lf 3162371) (lf 909835981346619452) (lf 4764803079)) (node (lf 417827) (lf 819734301314039824) (lf 417827) (lf 417827)) (node (lf 1908945) (lf 9150666020136072118318) (lf 1908945) (lf 1908945)) (node (lf 15638241449) (lf 91268592222216) (lf 15638241449) (lf 15638241449))) (node (node (lf 86321394720901) (lf 3277113) (lf 86321394720901) (lf 86321394720901)) (node (lf 33538124898317) (lf 837769590141796376) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410953375891) (lf 1135020364117164096) (lf 120410953375891) (lf 120410953375891)) (node (lf 1974385) (lf 8560117989505461846028) (lf 1974385) (lf 1974385))) (node (node (lf 7748434236364146507923) (lf 3211625) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 819740898383806492) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696388745191374922) (lf 122609506353172) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1135043461982863572) (lf 11140562982) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1286173) (lf 107214866432052) (lf 1286173) (lf 1286173)) (node (lf 35738221977645) (lf 9298122875837170237480) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925351) (lf 1099000916571226162) (lf 1925351) (lf 1925351)) (node (lf 2072701) (lf 115462009143366) (lf 2072701) (lf 2072701)))) (node (node (node (lf 22541666164743) (lf 3195149) (lf 8117513256112264724548) (lf 22541666164743)) (node (lf 100616656707719) (lf 8855391997673941401616) (lf 100616656707719) (lf 100616656707719)) (node (lf 8634058124478159274122) (lf 1135009369000722484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 8117369107938839773192) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301723143) (lf 3195205) (lf 5301723143) (lf 5301723143)) (node (lf 11142328850567594852366) (lf 138546787123224) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 9298239993616737894484) (lf 51132995510293) (lf 51132995510293)) (node (lf 1085498367919587536) (lf 1062963870664851468) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 117108525670533) (lf 3309941) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737953558553) (lf 8855392004271011168284) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810525) (lf 1044957720237375526) (lf 1810525) (lf 1810525)) (node (lf 16577880279) (lf 111062083518506) (lf 16577880279) (lf 16577880279))) (node (node (lf 121506572230797) (lf 116561319460928) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 1116987273641361452) (lf 1564859) (lf 1564859)) (node (lf 15638241477) (lf 14966980668) (lf 15638241477) (lf 15638241477)) (node (lf 141304224719085) (lf 129756465823826) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1138823) (lf 2105567) (lf 990893079265771576) (lf 1138823)) (node (lf 1319055) (lf 7822122127965194256400) (lf 1319055) (lf 1319055)) (node (lf 11953940565910645915652) (lf 9298086849239174463532) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 1004418179181199434) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3522847) (lf 1062970472298020956) (lf 2885804043)) (node (lf 15637749927) (lf 1080956277062172696) (lf 15637749927) (lf 15637749927)) (node (lf 1504262753983447054) (lf 1135026961187029044) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 132507057823917) (lf 9003074032256896827400) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114908697059465) (lf 3277139) (lf 114908697059465) (lf 114908697059465)) (node (lf 102266796662930) (lf 7895963154052764991516) (lf 102266796662930) (lf 102266796662930)) (node (lf 121510330671253) (lf 1004413776705437704) (lf 121510330671253) (lf 121510330671253)) (node (lf 16309182643) (lf 936846588960456724) (lf 16309182643) (lf 16309182643))) (node (node (lf 13745439023113) (lf 13086752803) (lf 13745439023113) (lf 13745439023113)) (node (lf 136351858475176) (lf 837761893560385576) (lf 136351858475176) (lf 136351858475176)) (node (lf 121510733455517) (lf 13154902084) (lf 121510733455517) (lf 121510733455517)) (node (lf 136905775554745) (lf 12348522552) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1122437) (lf 1056893) (lf 1062963873617641528) (lf 1122437)) (node (lf 4362346525) (lf 783705504295010320) (lf 4362346525) (lf 4362346525)) (node (lf 14027382981) (lf 837765192497971246) (lf 14027382981) (lf 14027382981)) (node (lf 13282196226605860028456) (lf 1099008066416705644) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1946263563) (lf 3457327) (lf 1946263563) (lf 1946263563)) (node (lf 129204361732267) (lf 1116988373152940056) (lf 129204361732267) (lf 129204361732267)) (node (lf 131955422773392) (lf 954865381221597242) (lf 131955422773392) (lf 131955422773392)) (node (lf 7449731119) (lf 115458116829196) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570224147) (lf 3408225) (lf 5570224147) (lf 5570224147)) (node (lf 31339772796967) (lf 7822203199355556839452) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1004418175020449804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434528969722038816768052) (lf 8707773011286746021908) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 6107127819) (lf 107213658423336) (lf 6107127819) (lf 6107127819)) (node (lf 1126004372998013082) (lf 954855485616947240) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 23623368736) (lf 15839256684) (lf 23623368736) (lf 23623368736)) (node (lf 8255266907) (lf 15570108476) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 120960238452796) (lf 10134560903)) (node (lf 15302230184) (lf 837748699823554576) (lf 15302230184) (lf 15302230184)) (node (lf 1663051) (lf 100059853537332) (lf 1663051) (lf 1663051)) (node (lf 16712016041) (lf 97865662087176) (lf 16712016041) (lf 16712016041))) (node (node (lf 702640716170477700) (lf 3506491) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1351139264859291660) (lf 1080963973643681816) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 8043744303020015894674) (lf 1117009263874179136) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380161132323242088) (lf 909804095509331980) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 29139004497941) (lf 3244397) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 8855274910680699322396) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003542139091) (lf 1004396186532397094) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023543) (lf 13960003622) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 113262784528436) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311917) (lf 9298275998224501112872) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925315) (lf 1004411580903374904) (lf 1925315) (lf 1925315)) (node (lf 68727329366109) (lf 115462277578826) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 9739988966106397196292) (lf 3522833) (lf 9003002007648207601732) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 756690501989793816) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628107) (lf 119852807749684) (lf 7315628107) (lf 7315628107)) (node (lf 1941613) (lf 8117396129536604045320) (lf 1941613) (lf 1941613))) (node (node (lf 11745239183) (lf 3342661) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971431) (lf 981901273039798296) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832804051) (lf 122606687084582) (lf 14832804051) (lf 14832804051)) (node (lf 1990771) (lf 91269397528596) (lf 1990771) (lf 1990771))) (node (node (lf 116558232961156) (lf 3506553) (lf 116558232961156) (lf 116558232961156)) (node (lf 66524279136281) (lf 6420241649148895789096) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869853) (lf 105014769451050) (lf 6241869853) (lf 6241869853)) (node (lf 16577650871) (lf 127554758180906) (lf 16577650871) (lf 16577650871))) (node (node (lf 121506572181645) (lf 136352529055808) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601592) (lf 7896026213243641315372) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1941733) (lf 1004413780731969604) (lf 1941733) (lf 1941733)) (node (lf 9445872513900345131228) (lf 134155183489116) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1597579) (lf 2056415) (lf 7453367412465659838520) (lf 1597579)) (node (lf 1269903) (lf 756683905725431824) (lf 1269903) (lf 1269903)) (node (lf 56630687948871) (lf 9150666019036560490540) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 115462681124946) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 3309863) (lf 9003074085033454960744) (lf 9597722763)) (node (lf 15637881001) (lf 94561490010136) (lf 15637881001) (lf 15637881001)) (node (lf 131405666967695) (lf 837769590544482358) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007368016167084) (lf 7453151215494289850380) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 114909770817673) (lf 3359063) (lf 114909770817673) (lf 114909770817673)) (node (lf 1089973376620322962) (lf 9297915703657241051164) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1761367) (lf 1004423672310235144) (lf 1761367) (lf 1761367)) (node (lf 66528306159669) (lf 7748461254658811691028) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 31338296188949) (lf 107214866432024) (lf 31338296188949) (lf 31338296188949)) (node (lf 33539064487979) (lf 981877083783725096) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510666338460) (lf 13557555274) (lf 121510666338460) (lf 121510666338460)) (node (lf 17249018101) (lf 13960151096) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 13221601413) (lf 8658034753) (lf 8707854095871248138296) (lf 13221601413)) (node (lf 270361) (lf 819734300642934800) (lf 270361) (lf 270361)) (node (lf 14027382921) (lf 9297996778346138517550) (lf 14027382921) (lf 14027382921)) (node (lf 16712016103) (lf 8707493781512778776584) (lf 16712016103) (lf 16712016103))) (node (node (lf 1946296333) (lf 3195187) (lf 1946296333) (lf 1946296333)) (node (lf 102816082649227) (lf 4295393304) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026216531) (lf 1135009369000771642) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194319) (lf 134149814779916) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 837755296490618908) (lf 65424633258023) (lf 65424633258023)) (node (lf 2040021) (lf 1004393986301149204) (lf 2040021) (lf 2040021)) (node (lf 136905641320661) (lf 8707809040083765051412) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12550643867) (lf 94562295316515) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 1134999473396121640) (lf 35738222026781) (lf 35738222026781)) (node (lf 843843) (lf 122607492366386) (lf 843843) (lf 843843)) (node (lf 16980599003) (lf 111063828348996) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 9002902928456405270596) (lf 13355835527)) (node (lf 1368103) (lf 9297996761853464100880) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1116992771199516724) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 108860778528776) (lf 7315742763) (lf 7315742763))) (node (node (lf 774704907479523460) (lf 3375425) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130303739125901) (lf 927843783054671896) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 1117012562409111616) (lf 1744981) (lf 1744981)) (node (lf 1657395039200706664) (lf 936856484028383244) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 46732801187861) (lf 3408241) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 954848888547180572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 1004403883113906214) (lf 138003407855819) (lf 138003407855819)) (node (lf 8121147447) (lf 129753513033766) (lf 8121147447) (lf 8121147447))) (node (node (lf 85835946946058649289785356) (lf 131954482479156) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570810909) (lf 819749693805723692) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315726437) (lf 1004418177973239864) (lf 7315726437) (lf 7315726437)) (node (lf 114852675792889672658419804) (lf 134153975529546) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9740061028098951421956) (lf 3293461) (lf 8117477228414757322822) (lf 9740061028098951421956)) (node (lf 1035923583082487942) (lf 819740897712504856) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 6241689613) (lf 954876376337989684) (lf 6241689613) (lf 6241689613)) (node (lf 68727060930661) (lf 7748515291257270468616) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745222791) (lf 3293511) (lf 11745222791) (lf 11745222791)) (node (lf 1071961176664260774) (lf 1117012562409111576) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206611) (lf 860264503768612872) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896947) (lf 101165002326036) (lf 7986896947) (lf 7986896947))) (node (node (lf 1677910035) (lf 3375485) (lf 1677910035) (lf 1677910035)) (node (lf 31339638497305) (lf 774711499179786280) (lf 31339638497305) (lf 31339638497305)) (node (lf 6241869853) (lf 909832139498405930) (lf 6241869853) (lf 6241869853)) (node (lf 66528440393785) (lf 8117477213021594533930) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 990878240020267148) (lf 819734300642705424) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 7822257251347178405932) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1044942878508122180) (lf 1892455) (lf 1892455)) (node (lf 1139548161054703836) (lf 828760191998033970) (lf 1139548161054703836) (lf 1139548161054703836)))))) (node (node (node (node (node (lf 155655) (lf 1007735) (lf 1098976173398392882) (lf 155655)) (node (lf 221207) (lf 1116971880478343184) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 954857684640202796) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 122609506762822) (lf 7449927751) (lf 7449927751))) (node (node (lf 11342520453) (lf 3490077) (lf 8117513259410799607882) (lf 11342520453)) (node (lf 57728185999399) (lf 1116978477548142616) (lf 57728185999399) (lf 57728185999399)) (node (lf 1495254456089526284) (lf 1080980466318344244) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 8389501029) (lf 8707773004689676255240) (lf 8389501029) (lf 8389501029))) (node (node (lf 10035172900632860393480) (lf 3457357) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 92484965266054652776169490) (lf 6420223628153316507676) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14832804037) (lf 14966390792) (lf 14832804037) (lf 14832804037)) (node (lf 16846332147) (lf 115458653700116) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838921751) (lf 3359103) (lf 5838921751) (lf 5838921751)) (node (lf 66524816023577) (lf 9297933724652820332584) (lf 66524816023577) (lf 66524816023577)) (node (lf 1024093) (lf 12819251250) (lf 1024093) (lf 1024093)) (node (lf 13872528070710259515496) (lf 107764085456946) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1409359877) (lf 1958111) (lf 8707746009480191049784) (lf 1409359877)) (node (lf 1826967) (lf 6420241635954756255760) (lf 1826967) (lf 1826967)) (node (lf 14430101703) (lf 95661807009838) (lf 14430101703) (lf 14430101703)) (node (lf 66528037642341) (lf 134154378797172) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624270987) (lf 3244331) (lf 13624270987) (lf 13624270987)) (node (lf 32438747488267) (lf 1080958476085461016) (lf 32438747488267) (lf 32438747488267)) (node (lf 8781650092566125297806) (lf 1116992771199598646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 97865930522636) (lf 1957999) (lf 1957999))) (node (node (lf 936836693155233928) (lf 3539287) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325524299827) (lf 7822194192156302082076) (lf 64325524299827) (lf 64325524299827)) (node (lf 1540295949585891350) (lf 14966423564) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 66528306045013) (lf 7453367392674450538516) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10330428900450345598984) (lf 117660831105048) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 94905178124558541550665754) (lf 819747495453573160) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 14094426194) (lf 1827035) (lf 1827035)) (node (lf 17249018089) (lf 134152767569976) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 1006706695) (lf 17249050865) (lf 990899676335603772) (lf 1006706695)) (node (lf 10805805200) (lf 1080943082922737680) (lf 10805805200) (lf 10805805200)) (node (lf 14027366537) (lf 1135002771931004974) (lf 14027366537) (lf 14027366537)) (node (lf 132506789388457) (lf 7748299118475156291592) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 86321394720907) (lf 3522871) (lf 86321394720907) (lf 86321394720907)) (node (lf 1053944578930204810) (lf 131948911951896) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 133605361361107) (lf 9298276008120105762874) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040911023) (lf 936849886958518284) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013756563) (lf 3309923) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 1080949679992504348) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278171) (lf 1004410478975811604) (lf 51133398278171) (lf 51133398278171)) (node (lf 139104664461525) (lf 93469628776486) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14698111115) (lf 107214061076526) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 8855392010868080934952) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925349) (lf 1004418177570586674) (lf 1925349) (lf 1925349)) (node (lf 16846250171) (lf 129755526299716) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1122313) (lf 3260681) (lf 990906280384888900) (lf 1122313)) (node (lf 100617059377319) (lf 1116971880478670864) (lf 100617059377319) (lf 100617059377319)) (node (lf 981897982089117834) (lf 963872580610506804) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726059) (lf 127552476479496) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301739535) (lf 3522881) (lf 5301739535) (lf 5301739535)) (node (lf 61026049777679) (lf 119852807749656) (lf 61026049777679) (lf 61026049777679)) (node (lf 46734814781461) (lf 9150548947436481200212) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347153) (lf 8707773006888699510796) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 83418980840616371454885892) (lf 3178869) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772813337) (lf 1134992876326354972) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029675162) (lf 122609506500646) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130791) (lf 11408998442) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663781805736230924) (lf 107214598045750) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 963864884029063212) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 122608700391484) (lf 7852564549) (lf 7852564549)) (node (lf 139105067245805) (lf 16376266868) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1138821) (lf 2105595) (lf 882806686598266936) (lf 1138821)) (node (lf 10551816850932691550222) (lf 702640710196887568) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1613893) (lf 1116987273641459756) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 1099000917913403462) (lf 16040927463) (lf 16040927463))) (node (node (lf 1812045835) (lf 3440927) (lf 8707908148962381332554) (lf 1812045835)) (node (lf 1333122668064743462) (lf 837761893560287256) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 43435743043599) (lf 1117010363385823284) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057873069) (lf 8707809033486695284744) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1224996691971768328) (lf 3490127) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 133603213631667) (lf 756690503600504860) (lf 133603213631667) (lf 133603213631667)) (node (lf 14295802005) (lf 882810539452432392) (lf 14295802005) (lf 14295802005)) (node (lf 16577880243) (lf 134150351650836) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642887) (lf 3506559) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297257) (lf 9150368779262130241576) (lf 136901614297257) (lf 136901614297257)) (node (lf 6241820701) (lf 516156) (lf 6241820701) (lf 6241820701)) (node (lf 13872528070710125199416) (lf 127555295051826) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 4630683653) (lf 2105473) (lf 8707773031077955321912) (lf 4630683653)) (node (lf 1318945) (lf 7822194185559232315408) (lf 1318945) (lf 1318945)) (node (lf 14430036103) (lf 1116988373152989230) (lf 14430036103) (lf 14430036103)) (node (lf 13282160193960349040680) (lf 1099000918718709842) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7453250302387237781643) (lf 3391789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90068884532266470469812234) (lf 95661806960664) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14027448465) (lf 9150666024534118629430) (lf 14027448465) (lf 14027448465)) (node (lf 7584210991) (lf 108861046964236) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812111379) (lf 3490139) (lf 1812111379) (lf 1812111379)) (node (lf 64325255864341) (lf 783712100559470620) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134423) (lf 1004413776973873164) (lf 14430134423) (lf 14430134423)) (node (lf 112434676557187077582389332) (lf 9002893894868871446548) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3959660571) (lf 756690503801831452) (lf 3959660571) (lf 3959660571)) (node (lf 855786745484361882) (lf 7822257249148155150376) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 23623073824) (lf 15570821224) (lf 23623073824) (lf 23623073824)) (node (lf 2056315) (lf 1703996) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 114362765885500) (lf 4764852231)) (node (lf 11611218053) (lf 7822239221555506102288) (lf 11611218053) (lf 11611218053)) (node (lf 1712265) (lf 9298239972726016966702) (lf 1712265) (lf 1712265)) (node (lf 16712081641) (lf 747672308961034248) (lf 16712081641) (lf 16712081641))) (node (node (lf 95117487743109) (lf 3359035) (lf 95117487743109) (lf 95117487743109)) (node (lf 59927477723179) (lf 100059853537304) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605092909203) (lf 963886874261880896) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129856946281) (lf 8707691942095406694412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1220629) (lf 3260777) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 837755296893321244) (lf 135802102669479) (lf 135802102669479)) (node (lf 12765696388745191374874) (lf 945860935041040404) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1117027414004498644) (lf 107763280150566) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 33537051025429) (lf 4295393315) (lf 33537051025429) (lf 33537051025429)) (node (lf 35738221977629) (lf 9298140890235679752232) (lf 35738221977629) (lf 35738221977629)) (node (lf 1990887) (lf 105015708975160) (lf 1990887) (lf 1990887)) (node (lf 68727732084845) (lf 120959567364166) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13745036271621) (lf 3375377) (lf 9002956971651933814852) (lf 13745036271621)) (node (lf 127005875314855) (lf 9298113855443775946768) (lf 127005875314855) (lf 127005875314855)) (node (lf 6241738821) (lf 113254932676660) (lf 6241738821) (lf 6241738821)) (node (lf 16846250155) (lf 828737102253850632) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301985295) (lf 3227973) (lf 5301985295) (lf 5301985295)) (node (lf 11142328850567594819598) (lf 954876376337989656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 9298140915524447191126) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153054011731837136) (lf 8707854071681992327180) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 85771907383428) (lf 3252619) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023607) (lf 9298113862040845713436) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869909) (lf 1062972118746890278) (lf 6241869909) (lf 6241869909)) (node (lf 16577880247) (lf 13960036394) (lf 16577880247) (lf 16577880247))) (node (node (lf 88521223348365) (lf 117660831105088) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 1135001672419278892) (lf 1564855) (lf 1564855)) (node (lf 1908965) (lf 127556167467068) (lf 1908965) (lf 1908965)) (node (lf 141304224719069) (lf 134154512400466) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1204359) (lf 2105535) (lf 1062950674377441336) (lf 1204359)) (node (lf 1564833) (lf 8855139796094808195088) (lf 1564833) (lf 1564833)) (node (lf 15369674949) (lf 8855392013067104190508) (lf 15369674949) (lf 15369674949)) (node (lf 16040911047) (lf 1062960575552520266) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033287691) (lf 3162407) (lf 1098999269317050460) (lf 5033287691)) (node (lf 101716168335497) (lf 1116985074618007576) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858300615) (lf 1117024657037197364) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091565) (lf 81373255860236) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520417976457) (lf 3293523) (lf 88520417976457) (lf 88520417976457)) (node (lf 133053390700723) (lf 8043537106642709839900) (lf 133053390700723) (lf 133053390700723)) (node (lf 134705007206549) (lf 114362028195848) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056519836713138) (lf 828743699323617300) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 31337759301653) (lf 107212047810576) (lf 31337759301653) (lf 31337759301653)) (node (lf 136351858475176) (lf 92363272126504) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766813) (lf 14966882372) (lf 139103053766813) (lf 139103053766813)) (node (lf 16712130793) (lf 107764488110136) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 13221568645) (lf 8658067521) (lf 1098992670636671032) (lf 13221568645)) (node (lf 270365) (lf 8855220860888101011472) (lf 270365) (lf 270365)) (node (lf 1630405) (lf 7822257252446690033710) (lf 1630405) (lf 1630405)) (node (lf 136905372803303) (lf 76974940848136) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 15944059559941) (lf 3506479) (lf 15944059559941) (lf 15944059559941)) (node (lf 102815948431499) (lf 1135002771930857496) (lf 102815948431499) (lf 102815948431499)) (node (lf 1728595) (lf 963872580610555962) (lf 1728595) (lf 1728595)) (node (lf 110620845065368920025317422) (lf 120955675049996) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5570256915) (lf 3440993) (lf 5570256915) (lf 5570256915)) (node (lf 31339772698647) (lf 9150368772665060474908) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761493) (lf 1004423672578670604) (lf 1761493) (lf 1761493)) (node (lf 112434676543674628493180980) (lf 990906277163663380) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6107389979) (lf 92363272028195) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 981877083783823400) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 15839518828) (lf 843877) (lf 843877)) (node (lf 8255135803) (lf 15838576700) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 11208302727) (lf 3293443) (lf 134154378182716) (lf 11208302727)) (node (lf 125355869667460) (lf 7822257235954015617040) (lf 125355869667460) (lf 125355869667460)) (node (lf 6107553867) (lf 954863182198259764) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052579048063144) (lf 101164197019656) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 774698310208405636) (lf 3244349) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1351139265865949196) (lf 1116992771199516696) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 8929188018558074372242) (lf 1135023662652096576) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657386792662171752) (lf 990868890009960460) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 46731190542357) (lf 3211631) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 9150422815860589019164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 12819152934) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147507) (lf 115459861659686) (lf 8121147507) (lf 8121147507))) (node (node (lf 51129237020685) (lf 116561319460916) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723839311901) (lf 783720896652492844) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990851) (lf 909832140437930040) (lf 1990851) (lf 1990851)) (node (lf 68727329366077) (lf 120959835799626) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 9740061023700435124228) (lf 3178773) (lf 8707908145663846449220) (lf 9740061023700435124228)) (node (lf 127005338427527) (lf 774704900767711256) (lf 127005338427527) (lf 127005338427527)) (node (lf 6241738765) (lf 131948912050228) (lf 6241738765) (lf 6241738765)) (node (lf 68727060930667) (lf 891787497708158984) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892722831) (lf 3162439) (lf 13892722831) (lf 13892722831)) (node (lf 131403384971407) (lf 1080980466318344216) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916741) (lf 1826879) (lf 14295916741) (lf 14295916741)) (node (lf 7986913395) (lf 93468420816916) (lf 7986913395) (lf 7986913395))) (node (node (lf 954848892909928580) (lf 3539321) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953542185) (lf 774711498374479912) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241869909) (lf 122606955495466) (lf 6241869909) (lf 6241869909)) (node (lf 9150697582724241866934) (lf 129753781469226) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 720662262378037388) (lf 138551552344128) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96718788228421268288241696) (lf 9150404810258172526636) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547845) (lf 122609506746436) (lf 16443547845) (lf 16443547845)) (node (lf 1153060609606975724) (lf 129757942218856) (lf 1153060609606975724) (lf 1153060609606975724))))) (node (node (node (node (lf 1597587) (lf 2056383) (lf 936856486981173304) (lf 1597587)) (node (lf 1564827) (lf 756683906530738192) (lf 1564827) (lf 1564827)) (node (lf 47834057990151) (lf 9298239971626505338924) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 122609641062482) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403029131) (lf 3326247) (lf 10403029131) (lf 10403029131)) (node (lf 15637749897) (lf 819749693805658136) (lf 15637749897) (lf 15637749897)) (node (lf 131405532717255) (lf 927841584031465526) (lf 131405532717255) (lf 131405532717255)) (node (lf 1080994218402152620) (lf 8117234002149041668108) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 720655664502898824) (lf 3408215) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 33538930286643) (lf 774704901304713244) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426781003847) (lf 1062972116733624328) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329415253) (lf 8117396136133673811988) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 31337759285257) (lf 4295254040) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064422427) (lf 1080956277062271016) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135028616763703452) (lf 14966931530) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141303956283577) (lf 115461069619256) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 1220741) (lf 1056881) (lf 8707908139066776682552) (lf 1220741)) (node (lf 4362346513) (lf 837748699420852240) (lf 4362346513) (lf 4362346513)) (node (lf 1908935) (lf 927837185984954414) (lf 1908935) (lf 1908935)) (node (lf 136904835915945) (lf 81372987424776) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3020038157) (lf 3227955) (lf 3020038157) (lf 3020038157)) (node (lf 129205167022219) (lf 113254932578328) (lf 129205167022219) (lf 129205167022219)) (node (lf 50033618214931) (lf 8855392020763685584954) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194287) (lf 6789203536828359393292) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 3539297) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 85766202359836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16644751572) (lf 12819005460) (lf 16644751572) (lf 16644751572)) (node (lf 139104664576213) (lf 9002956945263654748180) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14698127515) (lf 94562496806956) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 7822347321140702724136) (lf 68723839311931) (lf 68723839311931)) (node (lf 843811) (lf 1004410480989077554) (lf 843811) (lf 843811)) (node (lf 16980598971) (lf 13960249412) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 936859786321412164) (lf 11208417415)) (node (lf 56628540203047) (lf 954842291477413904) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081278475) (lf 1135007169977434164) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 111059801817096) (lf 7181262891) (lf 7181262891))) (node (node (lf 1171471) (lf 3408193) (lf 1171471) (lf 1171471)) (node (lf 15906218125) (lf 1135009369000722456) (lf 15906218125) (lf 15906218125)) (node (lf 51132995625029) (lf 1135026961187029056) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107241) (lf 8117450174931155845132) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 83417800140907063963435012) (lf 3457393) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 963856087936139292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 122606687060006) (lf 120410684874907) (lf 120410684874907)) (node (lf 7986896983) (lf 134151559610406) (lf 7986896983) (lf 7986896983))) (node (node (lf 85837127537679366701088780) (lf 136352529055796) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570745373) (lf 837764092583641132) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 1004423675531460664) (lf 7852597349) (lf 7852597349)) (node (lf 114852675792889672658419772) (lf 14094565458) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 92918464454791) (lf 3326229) (lf 945870284513755210) (lf 92918464454791)) (node (lf 1035927981128999046) (lf 85766202163224) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7315431437) (lf 1080977167783411764) (lf 7315431437) (lf 7315431437)) (node (lf 7584194661) (lf 8707745983091911983112) (lf 7584194661) (lf 7584194661))) (node (node (lf 13892706439) (lf 3342663) (lf 13892706439) (lf 13892706439)) (node (lf 1071961176664260750) (lf 1117024657037197336) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785941) (lf 1004379691844468744) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255332435) (lf 9932603412) (lf 8255332435) (lf 8255332435))) (node (node (lf 1677910023) (lf 3391869) (lf 1677910023) (lf 1677910023)) (node (lf 66524279119913) (lf 7600833269868454576168) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605853) (lf 945860936517435434) (lf 68725718605853) (lf 68725718605853)) (node (lf 66528440295481) (lf 945870282366271530) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 990879889489035404) (lf 79169132363792) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 565315) (lf 8855274919476792344620) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 1062972120760156228) (lf 7449944167) (lf 7449944167)) (node (lf 1153060609204256988) (lf 936849889508655154) (lf 1153060609204256988) (lf 1153060609204256988)))))) (node (node (node (node (node (lf 155659) (lf 1007727) (lf 8117450195821876772914) (lf 155659)) (node (lf 221199) (lf 1134986279256260624) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 963864884029161516) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 1004418178912763974) (lf 7986798663) (lf 7986798663))) (node (node (lf 11342585993) (lf 3522845) (lf 8560235117180634153034) (lf 11342585993)) (node (lf 57727112241161) (lf 774711497837576216) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495254456089477132) (lf 1117009263874179124) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 8389500973) (lf 990906276358357000) (lf 8389500973) (lf 8389500973))) (node (node (lf 1224988445433233416) (lf 3359055) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 92487031301390908245950482) (lf 756690502795198492) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443482325) (lf 1004403881100640264) (lf 16443482325) (lf 16443482325)) (node (lf 16443662547) (lf 120956211920916) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159251) (lf 3383707) (lf 12282159251) (lf 12282159251)) (node (lf 66524279021593) (lf 783718697629237288) (lf 66524279021593) (lf 66524279021593)) (node (lf 761885) (lf 14966734898) (lf 761885) (lf 761885)) (node (lf 13872528070710259515448) (lf 13960101938) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 4630585349) (lf 1958079) (lf 9002893914660080746552) (lf 4630585349)) (node (lf 1564815) (lf 774698304234946576) (lf 1564815) (lf 1564815)) (node (lf 15503843527) (lf 954858784151732270) (lf 15503843527) (lf 15503843527)) (node (lf 62129454227497) (lf 134155385569396) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476885643) (lf 3260715) (lf 11476885643) (lf 11476885643)) (node (lf 58827026554891) (lf 1116987273641295896) (lf 58827026554891) (lf 58827026554891)) (node (lf 8781650092566125265038) (lf 1135007169977516086) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211051) (lf 101164465455116) (lf 7584211051) (lf 7584211051))) (node (node (lf 936836693155217544) (lf 3359067) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 64324987412501) (lf 8855211860285916020764) (lf 64324987412501) (lf 64324987412501)) (node (lf 1540295949585793046) (lf 860288693293219852) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 66528305913909) (lf 7748515297854340235284) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330428900450345582600) (lf 119859854393368) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 94905178124558541550600218) (lf 7822239234749645635624) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 14966997074) (lf 1827031) (lf 1827031)) (node (lf 17249018041) (lf 13153894460) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1543577607) (lf 17249018097) (lf 1062957271447273532) (lf 1543577607)) (node (lf 319523) (lf 1116971880478572560) (lf 319523) (lf 319523)) (node (lf 1908933) (lf 8855392014166615818286) (lf 1908933) (lf 1908933)) (node (lf 16712016101) (lf 8117233999950018412552) (lf 16712016101) (lf 16712016101))) (node (node (lf 95117487743115) (lf 3178809) (lf 95117487743115) (lf 95117487743115)) (node (lf 1053944579064422538) (lf 136347495333912) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410819158163) (lf 954876376337989696) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040714415) (lf 7748461250260765179916) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161240211) (lf 3342691) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 1116978477548339228) (lf 101717107957911) (lf 101717107957911)) (node (lf 50033349713947) (lf 1004411578487455764) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298276040563618513108) (lf 97867675353126) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14698373275) (lf 107214061174830) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 9298113868637915480104) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990885) (lf 1044940128856637490) (lf 1990885) (lf 1990885)) (node (lf 16846119099) (lf 134153572876356) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 13745036271623) (lf 3293449) (lf 1062963874422947908) (lf 13745036271623)) (node (lf 96218610196615) (lf 1134986279256588304) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053955576127045770) (lf 1080966172666970164) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 129751499767816) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239499) (lf 3547567) (lf 3154239499) (lf 3154239499)) (node (lf 11142112669538808283150) (lf 131948912050200) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135158293) (lf 9150566961834990714964) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303419314385) (lf 945870280353005580) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 83418980840616371656237060) (lf 3195253) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279136309) (lf 9150512887853136592924) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 1004418176765280294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712130775) (lf 107763548586026) (lf 16712130775) (lf 16712130775))) (node (node (lf 86322065875085) (lf 107214866481210) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 981879282806980652) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 122608834625596) (lf 15906709733) (lf 15906709733)) (node (lf 139105067245789) (lf 120960372670546) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1204357) (lf 2105591) (lf 909828284765143096) (lf 1204357)) (node (lf 1319067) (lf 6715317483540607893520) (lf 1319067) (lf 1319067)) (node (lf 6778691653) (lf 1135001672419377196) (lf 6778691653) (lf 6778691653)) (node (lf 16577798375) (lf 114362766843978) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885787659) (lf 3473695) (lf 990907380701823058) (lf 2885787659)) (node (lf 12416524455) (lf 92363272028184) (lf 12416524455) (lf 12416524455)) (node (lf 1504245711217672206) (lf 1080983764853276724) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 139104127639725) (lf 9002956938666584981512) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 79724190736521) (lf 3162451) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602945163411) (lf 7600815248872875294748) (lf 133602945163411) (lf 133602945163411)) (node (lf 16443416725) (lf 1004410478170505224) (lf 16443416725) (lf 16443416725)) (node (lf 16846315731) (lf 6789203541226405904404) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429905047) (lf 3539327) (lf 14429905047) (lf 14429905047)) (node (lf 12416630952) (lf 9297942731852075089960) (lf 12416630952) (lf 12416630952)) (node (lf 8389369885) (lf 1564732) (lf 8389369885) (lf 8389369885)) (node (lf 136905775554793) (lf 129754318340146) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 9463472261) (lf 8658067577) (lf 945870283305795640) (lf 9463472261)) (node (lf 2214830105) (lf 9297933711458680799248) (lf 2214830105) (lf 2214830105)) (node (lf 15503777927) (lf 1135002771930906670) (lf 15503777927) (lf 15503777927)) (node (lf 13282196222757368004648) (lf 1099000919389798492) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1155085) (lf 3457325) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 954858784151683096) (lf 102816082665643) (lf 102816082665643)) (node (lf 132505178595473) (lf 9298276005921082507318) (lf 132505178595473) (lf 132505178595473)) (node (lf 7449960527) (lf 111060070252556) (lf 7449960527) (lf 7449960527))) (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299797) (lf 783712101364776988) (lf 64325524299797) (lf 64325524299797)) (node (lf 16577650887) (lf 114362028228620) (lf 16577650887) (lf 16577650887)) (node (lf 112434676557187077582389300) (lf 8117459186528457113620) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 6107144219) (lf 107212853116956) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998078634) (lf 9297996775047603634216) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 193522637176864) (lf 15571083368) (lf 193522637176864) (lf 193522637176864)) (node (lf 8389615707) (lf 14093533244) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4765048839) (lf 3195139) (lf 990902974870536252) (lf 4765048839)) (node (lf 15369347241) (lf 8855256889685120040976) (lf 15369347241) (lf 15369347241)) (node (lf 1908873) (lf 9298276001523035996206) (lf 1908873) (lf 1908873)) (node (lf 136905372803241) (lf 93467615510536) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 95118293082253) (lf 3391803) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926403964941) (lf 927841584031383576) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361344659) (lf 981901273039798336) (lf 133605361344659) (lf 133605361344659)) (node (lf 70926084186217) (lf 9002839847275296391180) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 29138736029715) (lf 3309929) (lf 29138736029715) (lf 29138736029715)) (node (lf 100617327796375) (lf 7600896313666168111132) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765696388745191309338) (lf 1062972117538930708) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1135041812513980628) (lf 108862791794726) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 33537051025421) (lf 4496818228) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723839311925) (lf 9150666016837537234984) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892547) (lf 122607895019576) (lf 1892547) (lf 1892547)) (node (lf 68727732084797) (lf 129755660517446) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 22541129293829) (lf 3457297) (lf 8560280149878373056580) (lf 22541129293829)) (node (lf 127004935774343) (lf 9298140877041540218896) (lf 127004935774343) (lf 127004935774343)) (node (lf 7315480645) (lf 116553870213172) (lf 7315480645) (lf 7315480645)) (node (lf 15772246187) (lf 7231952413996934955016) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956875) (lf 3260741) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943849737030778894) (lf 1117005965339246616) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135043605) (lf 9298276025712291807322) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731804368) (lf 9003001976861882023948) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 954848892909928580) (lf 3424633) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 31339772715033) (lf 9298140883638609985564) (lf 31339772715033) (lf 31339772715033)) (node (lf 761947) (lf 1099000915765919782) (lf 761947) (lf 761947)) (node (lf 16577781975) (lf 115460130095146) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506840682645) (lf 119859854393408) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 6863008545114027376684) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 134155384815676) (lf 16443613413) (lf 16443613413)) (node (lf 141304224653533) (lf 127558113624156) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1597575) (lf 2056439) (lf 1098979471933276216) (lf 1597575)) (node (lf 1826977) (lf 9297861653864642740240) (lf 1826977) (lf 1826977)) (node (lf 1026937276495052932) (lf 9150539918246993887276) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 1062972121162809418) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885902347) (lf 3211559) (lf 1099008065410072684) (lf 2885902347)) (node (lf 128104447402121) (lf 1134999473395925016) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967755) (lf 1135039055815114804) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127590573) (lf 6789068428839538032652) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697043081) (lf 3342675) (lf 114908697043081) (lf 114908697043081)) (node (lf 133053122240658) (lf 8855193845887406506012) (lf 133053122240658) (lf 133053122240658)) (node (lf 134704470204565) (lf 122609506254856) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 7231952420594004721684) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 107212047908880) (lf 31337759301641) (lf 31337759301641)) (node (lf 16644513960) (lf 927833887449972776) (lf 16644513960) (lf 16644513960)) (node (lf 139103053717661) (lf 13289119814) (lf 139103053717661) (lf 139103053717661)) (node (lf 16712130745) (lf 108863999754296) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 10000375941) (lf 8658034801) (lf 9002956965054864048184) (lf 10000375941)) (node (lf 2214797329) (lf 9150368766067990708240) (lf 2214797329) (lf 2214797329)) (node (lf 1712327) (lf 8855274920576303972398) (lf 1712327) (lf 1712327)) (node (lf 16175145191) (lf 7231754255613330292744) (lf 16175145191) (lf 16175145191))) (node (node (lf 1140957189) (lf 3522863) (lf 1140957189) (lf 1140957189)) (node (lf 129205167038635) (lf 100059182432280) (lf 129205167038635) (lf 129205167038635)) (node (lf 50033618231379) (lf 1080966172667019322) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194347) (lf 127552744914956) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570453523) (lf 3473761) (lf 5570453523) (lf 5570453523)) (node (lf 65424767508519) (lf 9297942725255005323292) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711868629) (lf 1062972117002059788) (lf 16711868629) (lf 16711868629)) (node (lf 112434676557187076642734132) (lf 1098992668220751892) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10537361555) (lf 92363473551400) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 1080956277062369320) (lf 35738222026805) (lf 35738222026805)) (node (lf 942181) (lf 16376127604) (lf 942181) (lf 942181)) (node (lf 16980599027) (lf 16375513148) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 1098993765584617532) (lf 13355786375)) (node (lf 15302197380) (lf 8043618164838932889616) (lf 15302197380) (lf 15302197380)) (node (lf 7181295691) (lf 981884780365135924) (lf 7181295691) (lf 7181295691)) (node (lf 1925227) (lf 9127297032) (lf 1925227) (lf 1925227))) (node (node (lf 774704907479523466) (lf 3277117) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11611234445) (lf 1135007169977434136) (lf 11611234445) (lf 11611234445)) (node (lf 8929206032956583854226) (lf 981902372551442496) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1657395039200723052) (lf 1062926485121630220) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 46732801155093) (lf 3285391) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 9297996768450533867548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139083) (lf 14966636582) (lf 138003542139083) (lf 138003542139083)) (node (lf 8121147495) (lf 120957419880486) (lf 8121147495) (lf 8121147495))) (node (node (lf 51131384569877) (lf 117660831105076) (lf 51131384569877) (lf 51131384569877)) (node (lf 33538661785629) (lf 783720897457799212) (lf 33538661785629) (lf 33538661785629)) (node (lf 1089999768121016514) (lf 114362028589112) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 68727329235005) (lf 127556905664586) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 9740061028098481635332) (lf 3195157) (lf 9003056050843736145988) (lf 9740061028098481635332)) (node (lf 819750800968704134) (lf 783712100156669976) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7315480589) (lf 136347495432244) (lf 7315480589) (lf 7315480589)) (node (lf 7584194667) (lf 990866690986704904) (lf 7584194667) (lf 7584194667))) (node (node (lf 11745222795) (lf 3211591) (lf 11745222795) (lf 11745222795)) (node (lf 131403384938639) (lf 1117009263874179096) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443416787) (lf 122608834625599) (lf 16443416787) (lf 16443416787)) (node (lf 7852679251) (lf 936842190913880084) (lf 7852679251) (lf 7852679251))) (node (node (lf 116558702747780) (lf 3187075) (lf 116558702747780) (lf 116558702747780)) (node (lf 35737953542169) (lf 6715389554328785485864) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398294557) (lf 882810541734133802) (lf 51133398294557) (lf 51133398294557)) (node (lf 2039929) (lf 134151828045866) (lf 2039929) (lf 2039929))) (node (node (lf 990879889489084564) (lf 702640708586242064) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705601568) (lf 837764092986343468) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 2007269) (lf 1004418178778546244) (lf 2007269) (lf 2007269)) (node (lf 1153060609606975708) (lf 134155988795496) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 873778601320824964) (lf 2023663) (lf 7748515317645549535288) (lf 873778601320824964)) (node (lf 1826971) (lf 8855193839290336739344) (lf 1826971) (lf 1826971)) (node (lf 12027664488512300269574) (lf 9298276000423524368428) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 120960239263836) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3424553) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962468488) (lf 94562295316504) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717199) (lf 954863182198341686) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399415980) (lf 8707529812508821061644) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7674566190327676371080) (lf 3424599) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 31339638579221) (lf 6862963500321660567580) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 1099000913752653832) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727597867109) (lf 9002839851673342902292) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10330320810210796666888) (lf 4496818200) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 67624059232299) (lf 1116985074618105896) (lf 67624059232299) (lf 67624059232299)) (node (lf 138553297944732) (lf 1703999) (lf 138553297944732) (lf 138553297944732)) (node (lf 16712114409) (lf 120958627840056) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 13221666949) (lf 8657969217) (lf 909834881834975292) (lf 13221666949)) (node (lf 270353) (lf 79169132593168) (lf 270353) (lf 270353)) (node (lf 1630345) (lf 954858784151830574) (lf 1630345) (lf 1630345)) (node (lf 15638257833) (lf 6789068426640514777096) (lf 15638257833) (lf 15638257833))) (node (node (lf 3020005381) (lf 3326259) (lf 3020005381) (lf 3020005381)) (node (lf 837765199746654346) (lf 116553870114840) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 102158438002440724053245970) (lf 9298113878533520130106) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943823) (lf 828739301277106188) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 3162467) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 954848888547082268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 14966489108) (lf 1794139) (lf 1794139)) (node (lf 139104933028069) (lf 8560280123490093989908) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12550627475) (lf 107213926957100) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504365) (lf 9150512894450206359592) (lf 33539064504365) (lf 33539064504365)) (node (lf 942187) (lf 1004411580500721714) (lf 942187) (lf 942187)) (node (lf 16846315739) (lf 115461874925636) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13355901063) (lf 3383707) (lf 8117477227315245695044) (lf 13355901063)) (node (lf 88858040197222780681601030) (lf 963849490866372624) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 102258876825652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040960235) (lf 13959757832) (lf 16040960235) (lf 16040960235))) (node (node (lf 1140973579) (lf 3440961) (lf 1140973579) (lf 1140973579)) (node (lf 129753983303820) (lf 113254932676632) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327672045651) (lf 1117024657037197376) (lf 64327672045651) (lf 64327672045651)) (node (lf 132507192107217) (lf 8707745985290935238668) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 83418980732527781374738436) (lf 3482023) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 981870486714056732) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 1004410480183771174) (lf 138003407790235) (lf 138003407790235)) (node (lf 7986896951) (lf 8117396146029278461990) (lf 7986896951) (lf 7986896951))) (node (node (lf 85837127663781805736280084) (lf 138546787024931) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 95509714816837451367415836) (lf 94562295382060) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7047258181) (lf 1044940129259290680) (lf 7047258181) (lf 7047258181)) (node (lf 114852675792889672658288700) (lf 14765654108) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9731907719) (lf 3375385) (lf 990906280787542090) (lf 9731907719)) (node (lf 1035927981531652230) (lf 927827290380009496) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7315628045) (lf 1117005965339246644) (lf 7315628045) (lf 7315628045)) (node (lf 8389533805) (lf 9002893888271801679880) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892968591) (lf 3260747) (lf 13892968591) (lf 13892968591)) (node (lf 1071961176664227982) (lf 1135039055815114776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 1004384089891045384) (lf 134704470319301) (lf 134704470319301)) (node (lf 8255332403) (lf 107762072190996) (lf 8255332403) (lf 8255332403))) (node (node (lf 3691192343) (lf 3416479) (lf 3691192343) (lf 3691192343)) (node (lf 66524279119897) (lf 7822194198753371848744) (lf 66524279119897) (lf 66524279119897)) (node (lf 761941) (lf 1044940128319766570) (lf 761941) (lf 761941)) (node (lf 70926621122665) (lf 990906278640058410) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 270363) (lf 954842291477086224) (lf 270363) (lf 270363)) (node (lf 581699) (lf 9150422824656682041388) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 1099000917779185732) (lf 7986815079) (lf 7986815079)) (node (lf 1056891) (lf 9002839868166017318962) (lf 1056891) (lf 1056891)))))))
set_option maxRecDepth 524288 in
private def p37996 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135638984d495ab2ea456a4b2997fe2d8c5aa83b9165147060dc80c903e946fe42286950fe946f66a88e2d09ca37fa82bcf2320ae139482451bb9f8e3c342728fec89ab052426a51b9908216bc892885ca347102433785d697ff468c60683bb17fd46de01c82dd04a946d62e7801704f90ec61f583b0994b00cc02a8088915723644554ba9994a0e041b58ba8994b2ee41b78ca4a367010420b4ad595aa2a541b48ae8a36304fc26b51af802a02228d6c5a70a7946ae02a827ca35316942d384d0a34f186c30b882aa34b0abc1d7430784960c1a8d1c3c507a232e28d0c40b027e13528cfc7bd0761447e422911ea33b102c26a519b8c02012c317919980ee465e4a78867925e219a875c61304f122c636c86fba1d622c2304c0e305d90cee30486fb06761704131885b128d0ece1f583b2a32b0fac3de83b2a32706ec0fc51918cde02ac162518f905e1c8c3ef518d8486033c09142ff87de0bfa8c5c5f704b146267518ea9059a3ae28c3c5df0c5d3b8e17d8edf8d8a1b042eb4edd8492023c1564ed99db23b7c76e846f1dd93b7e76c8ee308da3b7a8c2c5df0825460e147835904fd3b8e2398ed99dca3b8c23c8ed8a30342fc8c0918318a60e1462d518386d60dcc63b5181a17e2b1c55b836d157545fe01e816ca2fb3d341438fc2a0e311d42389070a2f70fac3828709075d45e61248099055923c649788f0a2ef17e40208256a2eb17dc3a4487b925e21ea8b9c03904a145c601c8258a2df141c3a5516d91e621f646c887c914b010412a48998b8a171c3e4486f82b6077a0c1c23f107a1ab41f480e3073224c449b898712be2224458898510de25748b582ed0212042c36b86d90542180c024808f0046196c2ed82ad11522294497896d10aa250c44c80090b82098c0c1875f041a202c0d487ad076545ae35683e901c60baa4adc97d12fe256a1fbc83307c609041e983f6a2d320d41fa5167907a16c28b2c0cf01921ff402c801ea2c7049c43a5161a286210c415515f880e16a42d38430a12f026415548b985620acc234412792ee22e2090c12704260482834c03d04ad419e83490670bca425a834c5e10bc641a28aec14909b10cfe1f3833ea2b7218c47551598bda0952891c3e32245455e203805b01fe10c2860c3452181455600f90cb061e0d628a9c03904a945460508464a29f169c351801f036e08aa8a6c8db2297261c45851498b6207748a3c933228b25fc44151438f721edc2eb514181e6049206dc6670d91035e06b800d01b544de0508466a1033f8c2378fd09dd73bac833913720b93bae840847108de3baa840d08108fa3b8289fc66b08c61efc2eb513d840e042289dc7bb0b2a1fe289cc1af0a9d44de23b846f1db544d635686d8894b16a407f84a4a267028423451318f7e13142b2512f8b2a1fea896c5e70cc61a72895c0f3024144a61209123224f16c4892c8e3127324ec49c512384820fe2890c03721ea007a88fc6b7105544762d283eb0f8e20aa88dc71302920c5a0fec7030bae1d943a641fb83f6083c0fe5119864e13bc0978164a22f182c027842290c725e443151158d7a1bb2889c7bd1055444642287f2a21f2134474495392da254a886c7d50e69214e42989690e69442e3b9818f06b1442637086dd1055441e38887c706314416273813102c9440e11a820d0b5e22244c3893090f3255c43c51018f1e1e6441550ff8a1e05c287ec21304220bfc40f835aa1f71af417f48578f7615920bbc5ed04a505c60bb800f02e11e963ca87a510551bc620488568dd71bac40886f090af19bc055846690a31774431886710a2215c4b3894f0e6616e431750f98f8a0eba87bc5d70d921c1441550f5827604e411550f3851e0942874c5f304b122568748894894b1b1c25250f187de0bf2851c5a90d8e12a23fec1e703da0324115813921451fee3fd880d0ff9428e069801f03ce07b4851489d8b52129242dc85b113943be44d88fb925e23ea876d0e51f7543ae4c3895891eb17e412c484d909a23d2874c9771291439e42287fc920b257c48250df880a437a450c977114143962398fc09227214c48950e38c021082870c62f129721444a548f790a223da44bc979112d437e2fa8517082d0be61f782f8a1bb25dc44a48c7912a25dc46350db917a43664b688a4a1af180c31750d5827e13e40ba50d3847601c42d890d1821a433e49b90cd92be21ba351c189031a007a34fc6a30b8a1a7a865c18b030e007a864c7bb037a1592863c0e30215431634380bd0909430e37685e70ddd4306030827c8417082c10387b1074e1f8442fc8cd130e25ea42ec3e307ed1d46356883d01c608fc2d88931126e217c42e892710de25742a7810908ee1b5a041c13d062d01f603e8083003d1d2e3a885c70e9542fe85f90c106fe0d9c56650c1a17e32941b28ae8a17f0de41b0837715a942f61df8cb2a17704f485cc709062d42de108821903f142d685a902108e240aa85ac47508f6406a859c1b9037a11a2858d0b1205a11f480d50b188ee11c481250af88fa40fa7fed0af21623ff41929034a1630cac18e900aa15f400c808832120a942b600b85cf04fd42ae109821b03f13b5676a8ed708f6416276ac47d08f23b52854c3450721429e40a880d056a0eca4d4c37706f226a2852c0592147017411550a18076105a84fc03702e9427616882cd1d45) (ReplayFast.packedGroup 6 0x49d60d7857d24e71ebc2a75271887e049292cc23524b149be563839707023e6a936c23f0d5625ee92286d684171ec43f0820b12f6452c17546db838e1f1c2b346d58db6200c36a526b846a16c2934c23324c1499e92e926591c6498e49c85b2a4c320fc42e525f90e2238a457c0f321e10b5642e82d5115e238292ec84110b9496e0198256a4b3488c8a381e0a4af16c449c88b4a4ab03cc91e525381ca1242928c95d0db1493e05080d8a49b07848a385b0a49723944b15249909623a2923c0332451491691f85b2a39b06bc3d791cca487239c0858c2d01ba039415790f10d8e31fa920c6ab0db148fe49c8960a47b1af4878523b8d8e43c291cc6b305d948de2d792358fc248ce4ab8932a463488c867810aa45f238c49c91dea45b23c4447522b807a48a62f68256a44f3e8c7ca847d1d4d48960de8c90a40310c422851a580a2014c115518590aa223a8c1c5e70ca943468689222a2d308344a2487382121b5c4398962a2cb1aec2535155802602228a4c5e523f144fe3d79138a2531aec377511f8066094288cc4e31dfd43f675b8ff5059e3dca871c0f705f1431e25886eaa133257436b50978d7a0bea838c1490e260c620c1c3eb03053b8e01b916495ab460c13d498f87da45523a8c56f0ea10cee123833a931b0fbc771498b846a45224c4c8390b5d261e1f19128930b0fac900497f88ee41c24bec027230925e63dc911e882f102420b460987d218224bbc3ef234925c684c8ad492db0f8c8b449698cba425a45cc4091171257e10a90fc92770ffc871492f881244fa496c02d22310c16125830487f30f8c1fc42eb87d20baa154c24905510ab612482ac85570924155445f8802117a473c23d218d108e1ff842286830f9c1a04263848e098a130c24704c1097e123825e85db0fa417642e787d20b9a1a1c3e706850cf61f3833c87470f941d142ef87d20bba174c3e905d10c26125830887eb0f8c1fa43f387c60fca25fc403097d107e1ff841e88430ffc21044c38806130a444c8e71111239647388e4918b239c46248b791ce22da439c8e710e5083649d820c910b24ec442490d9276243246cc93b125921c649d887080132364004486991b221a245fc8d9117d21564978854922b24bc48a495d92be2572485c95f121522ce4af88b2915f257c457491992e2246248fc971123d255e4bf897c925325fc494490392fe240a467c97f119d22b64bf88ac9283261c4a04859930e2162493c987124d246e4c3891a920f261c48348cd930e23324aac95712d1235e4ab88d69197255c46548d592da235235ac9790d6923264bc88c8912725dc449484b92ee212a487c977121d202e4c7880a928f26244054945931a202a4a1c98b101525064c2880a8d6b255435a45c19286170249fc9410b81224e49f85c09123251c2e0488f928a1702106c89104192236447820c9113224c1064883911a083242cc8890419002642c800890ab2154004484f909e0022425c84b00110e9611a85b1126625fc44181ad03be25f43d887df1262261c46683270749144e01f8513243d0e861f283a0874b0f941d243a787ca0e9a260c403098147ae20291eaa3cf16948f351df8482477a8e5c3eb2395215e2d28856994b0a4465250a1880a42828d9c4052365467e1f5919ea363102c8d850c18c3a4302911c23f22cd448e4209122a2f319748bc5151881245428aec71322b944ce2049132a26f102489b511787fe445a898c5a5226143ee1f790faa1f30fac87c50c98b2a4322879c03d21e50bee1f782fa86030fbc18044a98b5212a2910c409214115862d28560a43f101420b446b881211aa232c40908c9118e2048462894716a425144a18b521282253c5a9094d0d5e1f6835686b70fb41ad435d87da0d72268c40b09a10ed61f583b4875f0fac1d743ad87d60eb226cc40b09b1134e20584d28a67169c299435587da0d521acc3ed06b110c6203843088cf10242334469881211a226bc40b09ad15a62d285688acb16942b245638b4a158a2b3c5a50acd42ce20490b2a3cb101c8f251b78be646da8d4c40b235148762fb9068a2170fb488550df807e437a90dc44102414866092805904f5485e0d09215926a22064b8888085fb09dc13e861705f9222e445820ca42716048e85211805a104a907c165241b45b4209520b8a1e1d2a904c13116a9481e2e68748913f25c444f49239276248a460c9711181481602c822aa4071af43745201855e0eb28ffc0711ca947f60dd81f4a3f709dc13c800b0b86095a8fcc73323ef104c8fac8f112d547ce0978b54a3e314240b851ef90f625aa8f6c61b0c261eaa8f5c5f1082d47a634586910bad479e0e28856a3cb018430e8430a3c703ec07b801e88270ff420951e18022172412a51df908216ba8ebcf071f62074c75a50a78386429a8e1c8410b0605548e1914723ad135620584d4a3bb0f442c191d0a3b70fbc07990faa3b3170c12a51d784660eec0d681dea3ab139c83551d3846a24f40ef888791ce221a8e8c2412371473e0da87b5239b12dc2a651cb8f7a0eba89ed13d03b9472635c86b70bad471e41c85af0f0a471649a896f92e225ba8e1c2350b0616ba84cd09923862a3c1b68a8aa3870e141b98ba4a1330e1c1b88383159941ce3098654914b17e44524bff824e23a25d4cf4320e6139484c4b5587fa00b40b1916d0825)) (q (ReplayFast.packedGroup 6 0x47a407f91a721f54b361f7884518ee210497289dd1b563ec42d883b9126e31a486681bb0f7a467c08487f90fee037438490fb234e47a262dc84517d630b494983b918d206ec3de91950ff2027c34582c28ea716141e98fb087ef291c5f5834318ee2104972856b03d616c48dc893707720f4c8668c691932042496983eb0f7a467c422919501ba0394616809f21f631fc35e80d50b5220ac00783510e1a0c5a1a1cc7710824b946928d231d520fdc1dc8c9918d221140dd87bd233e0c0c966856b0b6224d449b88c1219a042496980dd041230b487d86bd04b620ac3a983510686316a3fec6e7259622e463b8841148e4b944ee92cf01a2032497492ef1b5236ac2d88987126e4334084810d25a6037461690fb0ffa4bca977c5850ade326464888450d2a44ea974cc77108227742b581eb03e216c44c38937219a042496980dd01ca30b463f83ef0b5208ac8659180a59f1b9c96588b918ee210452392e51a4a4b342b585b1126e43349678108a59b4ba475a858519311b9e52386e725dd0fde42083f68dcf02bc96588b918ee291c97286e7185a1af496681fb21564a2c87d8c6925fa326442286950ff61ba497fc29324394bf62c283bd1f614b3635e80af18ee21042b585b1130e46e44988927259a326442285970b2a1a5464882df0dd20abc2f68c6923661ed40da854f08ee4bde2388fc4a59b1af463b89dd077a31a40dd82af130a0b7c17d83b30e221a3434985d704e64602373c0af11724b2c4ee92cd03f61b9c64c88450d2a1fec3fc921d0bee20648a186390dd11b9e05792cb259a291c07188b918ee210497285851f6216c44c383bd126224dc1af8c69229643340dd92430dce01943718693158e46041c08b9f0956110414f92e305b209b449783b2a59b291c07192cb117231dc42092e50ad616c4498890725ee32642ca92cca5f71dac41552f7948e4b9407192cb117231dc420856b0b6224dc866810b1262241c8a5898723720ef463481bb0dce4bdc3e392f985b20eca97bca4701c64b3664892cd25eb1154973c6b309211b9e1f5806506be277416f82a1056e323417382eb18fe096c14186a50b522e7c127829f0dce18e42eb92dd8f820ec48c8c70d1055323635982ea9173291c97292cb192a4b7441e8c8d11722fac25985a90d8e03fc87882ff05424b9c2b585850ade326464890c9037a1eec2b39191158e0ec488d85b304ca24dc5cf90cd00e20432973c683244624cc45682d2a34719942f9869c9173323452392e525ba0fbc64a92cb13ba4b9c64c8c77096616a436380ff05fe4b0c8788c69056222e497480d105b61ff43fd92f50afe15bc6438c910e8a1cf486481bd0f76159c8d184c704ea007a97ac83d25ca43444c392f39e0e4bc60ce8ac6a5d33ad497481faa5cf325452392e525ba4b2c25980ff25864b9c6344c8d948e3234977c0bd17d54bb616786d6a5d700f412c43f7a4ca0fda646c0af148e4b9496e8c95259612cc2d486c701fe43c49458c6925ce326445c81fb191a4ba62bf856f190e324427c90c8991b323416c8ff0991b19cc23e87fb21be3f0245cc0ff0d8e15ac2cb85952446321c64888b9126212a4493842519194b9e2c2867f0f624acc1de8c76a58706ec96152e5847a31da96ed2dd18594b8e971847b08ea3eea971cfc108e23f52970c66d058d4b7e3e283b2a5bb32543568a4701c64b2c4ee883d18ee453408492db252621b48668871229624dc470896122d6182491191230db20b3412d87d906be18841428beb19322e7c96e824d053e0324259856f0afe16a40408c91190e007c26390c8a29b31dc41e86ad015e4b745f5914d0dae25644b1914b11ca45ac165925ca29b0b44167925d229a45aa96ec83d25ba16ca912d22503f14b763568931126e452c4ae916b0dae0a8433982dea5b7038c3568872a5b30abc945821b23294b5e0d683bb03c14b561ea883510b94a5611892c907924a52965cb470b0e291c05d8231259631dc42085b1126e43349698c2d0d7a08c442085b1126e43349698c2d237204241e883bb01ba2fac9458c68a5a7038c08452d190b224c42d652cf81ca4b362558c7ea5972d1c2c38a47017608c464a84b3244624dc8668c77237204241e883bb01ba038c5f58c69185a1b1c94552c98b124b1e41985b0a58b0abc40688110766086c9455135926e257486689312296038c35691350c120a1c08552c3855e4a2c960c81907654afe3d883a6a57b199416052b98d7a03cc37792b902494aee12088410b6523764ab88dca5730a5c87d52b784ca0d6c11090faa56b16cc90a81a4a56720f491a9222a563081c92f52afa28a24cc2d652ada19e16ca955d14b10d94aa63da84550a9d4a9e1598670a54b03cc126835f2302099417c82ff0562207c951d0cb06b54a860768492a53f1f1c2b4529d8d7a4a6e32886eea4b308d405c922324b224dc10390cd02114a6634985d6a52f0334063801ea52b06b42c482351266451405d81e0a4a71aac929529381c6497a948c03701a5497e42e925f02114a3e3e081bf06220ed2946c0f325170abc8784983a4961b5a443c7e1110e260a894cc7f0ca244a2944c08702414a1e32886eaa50b03d40925283836a153a940c0f3231949fe02a827a991b473c646527d906616143439236a4df31dc9378b9ea4f717cc1295279837a159a93bc21b023d) (q (ReplayFast.packedGroup 6 0x51c0a1822a96df16142c3856f16dd4d56554867f15494d4e343868315fd4d4625686f0a69f3b54822534d8b0a161c2bf8b6ca69720e495ac23b25694d26005801301b14d1e11c83cf106a0ddc1fa534587d606ec115525781fa1aec92b534383760eca861c80d0f821f1486185d6a6831b1c07f84a6a3eb47d4396530d830a4c3299fc09f267b199416152838f6a4a0a99dc1bb233d4ce6384874ca66f08c441880bb07ed4b0e4a092c2a5934b2499ad0cf02114cce0dd925c990f20f411f8c8684e306143b0820d11860cfa07dc0fb04e20bfa446c88d02114cc611f932fa55a042a98ed31d03820c4a996c5ef0e914cae0248262a61f1b1c987532984420d7298ed11b263a0c52993c43709514c960a9822f03bd4c8e11a92c8a64344d40c1531f8632441c3898564a63b1c442b2531b830e0d5298cc491262f242c49b5315827a0c4a3efc5af24661f7a105c2a3041548de4199236a627478c17f5311881610242b1530f81fe0bfa986c761067d4c2e00a816ca60f070411552b38d5a096c3044887835a1ec444381e0a1331a044199223256624dc4039098a60b01243019184874b16241d25303856243c2979c94b127d4bbe13282fb05f2207c97752f184ca0bfc977c22106b54b96157923b81fe48ea96ec62f129623aa937c06504b6188414f4c9983f642ac0fc811f006201fc9764c95a3023e4a63bc03b23d531a61f592dc985b00c48d2801e97d746940444b47a46616ba4eec21b02491bb634a86ec930f089c44e4343a28a078213ac275130e090c1a189dd1b4636847d68b4717d631dc1e983b9193231a40dd87bd0762465461680c5019631fc16180f3024a08ac8d28141003d30b63de81bb0762090c090919303ea165c0188b9f827a05ca5a3c275130e0d0c0678b470241261e4c392f2968f021c9374987868649bc13a92f118ee21045a392ef0b0e16c449b895d12664514498914b130e0d7c9729303018e0eec63487bd068627745cf8c2d260e4c1464a8695250d4c268408fbca60b1ab436c862126094c1e03e9181037e0c2c1d85305853e096c16b82ed232a03741078124a6072d1c1a18eb103b2074c781834323e23f7a979d2f317d54c062e285d10e994bf62fb8252a5f30944129800d0b8a0b0a979cb4706863eb41e88c76a5e32d1c9788c98a57f0ad495f52f186863eb41ea8c76a5df08cc63b52e9806643a2972c3431f594b5e48f8934a4af10a4253524385420eca0eec15503b9489686792d2a29b24a44994a4780e2042a442c85d03c22214471475381ca042213ac34304ea2fac63b8a471f5a0f445a383b918d206ec1e98c99232a1d4c894c09f192300e406a4c878d5603944394c7f8b8a45c23a9c34317d602f47584275948e09d43a943f78cfe4b6a13ac3f7019203440578c7725ca0d0c4ee884125d23f7c2c292ef0afe15bc64c8c95190e32440de88572262131c00f8c7f1fc64b6c34b868f05b630b42eb8275131931fe7ef867308f21fec27f8fbc87ef0d0c7588fad18ee27748948c2d07ee31a41de8c99259e325463f856b0afe15bc912847b03f6321c648820f1f7a140442b4c7f86863f7c91185951262324449387b5036a4aa42a78c7f08a61292894cc7710820d0c75892e501c6453464a9129108a1a5437682df0d4a206415087f905d615ac92b512986863ac4972914d192a31dc4208fad19320ef463485851fbe16c44c38931126e241c866924325e249bc0dd83431d624a1c34992d722514bc61a192f11e0544a607183430a263ef423892e722514b5e40692f8a59f211434a91148ea72d1c63b83431f5a0f541dd8c9918d21d4c61682af232a086c0e381c321e2324436086c708d631fc22a8fd08ea7291c5a38c770ea602bc97292d3219a24dc42085870b614b3640c928a8ea70d0c5a380bb1d610d0e1a184b10ea5246e48d89310b654b1613892bf8616007a952c1b7037201f292ec2af23292e7e07989dd015e4b5c634928d055e206417c83b304ce06fc94b4ac7835a4afa4b1c06503491d4e3a9824118ed1d4e1a18c95258a2d1c63b883d158e2fac341875319324b3c1a1824313ba25844b1893911ca16c492e856f244a0ee464880c50196044463485a5037a43243dd83eb04560ec4865911a958f0d0c64a92c5168e090c63b883d13ba033c9128987259a30b49528b9f07022b1a976c1b70372007a966c343259a1ab441e83430b62261c49889372296257436b86d90ce64bb2962cc77107a161c2d891b9126224dc1dd83d507a2452c4ae8c6919322fac3de8c77107a261c1a189dd25fa30b4962928d055e1a9436b86d90ce618843fa82df0bee03349798256a5fb31dc41e898706861ab436b86d90ce64bb4966c0ed25994bce1af8117053e0b5c8ca81bf252e09ac8c052ed8c420d7c17582ed0542096c14282df173e045c14f52258ad615bc91252cf8dae1aac966c4ad18fd4afe1e492be911b433444652cb92522422961c9590dad316e0dd9194930b06dc0b481f691731ab40718931126e452c866895d22d64bb408447fd901e205c3fc43f7a586084c1fb47538f960f4c34f8fb48dcf3ad4755846d1d5d0fde0dd8985258607d409e803d23c50d0e52392e52596277445c8c7710821b9c3fe8beb06860fdc3a98c99108a316c1f792cd0afe15bc6438c910b4a43240de87bb2276159c262868b226e) (ReplayFast.packedGroup 6 0xb1c3798129274a500495e93e527a6364c6d284ef07fa19cc1378247103a20543fa8d151b9a35cc14c829b0cb634246f6897d0c0648b268ac4ef005a0fac19787d51c6231ac63c896b0776345295ec3eb07da4af2a00d4011b654f3616b93cca8034f2469153fb87d60fb498a53eb8f022ca29f4c19d16a94f969f285e51b254f961f583ed1b6e4af63848314a3f7004c06a51d9801e0064069515b89ca3692886c7a9072942b602489109c63139c37b910c9c0714240b748738cfe21ca694c7810e65343603a91970c5933ee67d8027004634a267dcd0d005633ea6cbc6010c593556383919c84df35541f683ef1b2e09ba6e3c6e32259365e14990ea9af7456c2094911804e104c8ad807484df24446aa826f1af60a3c6c44d7f89ee46726bdc3ed07de47ea6a6c8fb111d09be1f683ef04de47ea414c289004e23cc4758869129601dc1b9918684df503c68193e91b2e4fac6c28d93004e35fc6d682811b8e476420984db0096180412783fd1c3e092c71882dd05ae20a4137810300ea21844348d7b12a21d343bb918690530d7c40a83ed10464af2137c24b004e0a048ec841309b6012c30093eb07fa50043bb93af233625240ce884d0842108c244851b1af61d3c1378829011600644258173233a04dc6a64829902a20743fc83ed07de42b4111821d003e034c0f9913b09a2052a137c3ed07de42b440e88271052004c00a826f01a646742eb90c927ca19c26bdc601109a108424483ed07de173437985d104fe224c89b801308ae380c6bd4e319c62348a8ecc60107da23ac4a591d89c6318041f68e3123b3461c3bb91809c63012c01383fd1292253c43388f1280601d4209819d0162136c69e884b025205ca70fc3ed07de002c12682769b8f36b46c98e1f051e36246e38e1f051e38c48ec93faa8230dcc1c28bf0a7f720541f6882323164af63d59180a3b3009c9f48e1f051e0a0401e8d891a7a4fb46cb4e1f87da0fbc13b800b1c3d38c6a078d029c3f0fb41f791d904f1371e7188dc7051e36246e3828110d2254470f93af0eee5002718c81507da208c1f785c30bee09e414787ab1bf746046c44ddf8b961a826e3c3ed07de09dc00582549aff50446fd85e31c62377c6e38d7f05b24af26efc3ed07de0a3c8fd4dc7a822377c9f58dc727f637b2a08c5df1b254fee18e93faa81f0a449ca540d8b961a62a05c5ef0e8e174434c46fba7221bec304540986d232aaa03c5ef0fe21d1aa02c55109a14e769ce8b90a3e713bc8f95403809601daa00c3ed23014ffe3c08274a7fb1fc48b753fb87d60fb41cd8c5f18a20dac55c53f98ba21d229fbc4db08254fd600593f3802a05ca9f8d22d08254fb6025819d00ed4fae1f583ed07de0c5418985cd25e7005413f4e25813e0b1a710c5cb0bf644dc24484209c3f4fa46cb4e1b8b3215442994e158eee14f2707c66f01560b1a488c5f91221380e30083ff109a224c49d865d0cb612242338e149a934bcc3174d2f8cb6224a68ac87b02c9244e1479068922335548d993ed0892110448848f9897e244c47c4afb8ade2bea3a8c1b50f6a1d42488c3ed122214ec4b883951bad24469f48e031a2a012c1138827094e34bc26d8281088e13d428685050a164fac7108e1b1a92387c71291510c0204c437b80250bba383c2a084730982245c488886911ee252c03b8075127618b4317819901ca122c41b8872a7db35549f691b2a7df23dc42753eda7d2209c11384410a0a4fac2538e1f27ca11d470753eb903a087427a85050ac94fa61f683ef27cf1874030827ea7cb0fb41f7846308ca172c9f1c01304fd4f863319132a7bf004c06945eb8bd6144a9eec551226500d62fa8034a7b713bc20953d58bea4f529ecc50523d54f5e3838746a7ab144485053d387d60fb49e8c1490e260c6a9e7c6630d314f361f583ef276d2fd6606836b17e94af61f583ef25794f2e0b191ef0e654f262f982dd22e14f1e1dd8c6aa78b0fb49e1c7a307214f062f4874ca13f07cc84f53bf8fe21d2a9dec5f100694eee29d8390a7732cf459d83bd16914ede04f82bea76b1ddc1c853b38c024ec60258422a75f18048c353ad8a5246829d5c701026e12fa281c503275304fc0b953a78bea142c01a53a587d60fb418a83132747171c0078256806b00d490f53a18df21cca9cfcb9906d231ba9ced39d06d20dbc55d539d95120dac5ca539b902a0fb4411838f0f554e6601993978bee095a9cac3ed07de4e4e02a8276a7231ab436b5165895e45929c7c3e50f62250292fc83f047a497a9c6c8e5101513362668532a717211c32786e8a3231c448c853898f621f82981c01f23c64c0a9c3d0f105fe0acc13485d6a5cf03b49735385901e207c37453838eb206042935319847e039498c85b2a703060441c937f84764df60d08881126a16ca9bdc1c70f8e15923efc8330fbd4de607780f1003d4dde3b8835ca6eb20cc2b885b0a6e715bc22a907ea6e308fc3a9536f83021d64292536d8b12221a9b5d2330fc5221e1e48886a6d324d449b896f12ba1e2c40486d0918b16cc9b288c51279448604f9120a6cf027c06c535986e64d629b2c37302fe1d6c1a051c78e42471a920c62924814d8e34087e2a6c3063c299535f8f5e48da9aec23b03494d6e3ac878697e705fc0c08bf2a6b305fc9a55357836e07d2845ced912fe417c23e908a8287)))) (q (q (ReplayFast.packedGroup 6 0x47947034195832a066ea6c8d3e832b180c3008dd31c1a1e0440988210c421eac01a94db0512169c012819d0a7a136ca70800510a201da01acd0128f2180c3008dd30b6a16e421f8e0729b234ec6888035032a38343c0844923f237c20cacd010c02536469d86031ba611246f894790c0210fc70380351a2204c467b85ff0b6a16e42dd85bd08262d5447488f303360654487887d098212fc0b28527035e249444480eb29bf16a463d85070ae6382201ac6010c06136c27284e71be200d47064d11805a11246f84d018c0618046e985fb044a20841ac94d91a7634046b094df004a538c68854df8c0618046e994d91a7634046b0822510420d642fd94df29c70a448d554dfa9b234ec30086031ba634046df812f29b6537ca70c19d0c02180c2da85b909b64fa40b18df110f6142c4b58d291c19537e30186011ba6536469d94db033a340440988210c4246b43d58abf29ab1804a308e0709ca53546f84d018c0616d42fd85a70b4a16a48f2915f087e35646808435002a04bc0ce8df116aa139426d84d31acd53768af804300ed536e2d385a91a22479468054d98c4234b60a68d2ca9af10d4a6ac4411c09374e2d385a91ba647946ad54d3852a46aaa68c5d10b8e1a82a67c09f0585532e3d194caa99b21a447e54cb8a1e46b2a64c345062953162858c76a1a334fc696cd2d21a207cc2d2859b0a1234b2a48c7f50b3d43466a78d249b6b08fc8684d2f8492176c6974d2d9a5a353c2d285a91a4a36d46d5847322a2367269acd9d08e636d2696cd4f1a5a4f2469a4d2d9a5a11b49e48d2b291f11046984d2da8aa4f24696547f89ee5182700c1370e0222fa6a7ce0128aa353c69f4edd89f651826a7d4c51a9d35e66bc91e51aa536063e9872c9a9f38046d78d4f1b02177ca3f8dfc9b0336bc7008d4f292238aca458d811c1602bc2d285a908c6195c2e2947f1bfa00ac76e88e90826138ca478e329dbb092476e82c925d551fe286947e9c17169c2d486030c02382aa63c01902d93b7620188a111263b7438086f707323724a598e32a98b38042d285a908c6171423f847d1b56144c6ca54c388ee36d2a60c13d02d952fe2fc91b29c0352fc6da8e011a7e52546ca84711b3952fe23b8d9ca97b072c2cd54b5a96a23aaa5dc60300920a1c1304e0b9c1647946b654658cca0b12a2fc4fd28c948be1208841245e0fe26a3c51128bd34ee2d385a90c06180469d91e51a8d38066d58e0108ea11047084e019b5611ec6ca44bd8b4e16a430186011ac64794700441d897a107442554b981ca4cc26f8c5a70b52180c3008d5f23ca37c2706c5a70b5235bc8f28e0c807f00fc8f54e098b4e16a430186011ad2479470454b7a47e1b5aa5ac94b0c5552ce38494b1827a0c62a57c29924b552b62fb94ab80660962a54c96f1285517e9ea8217043e169486f945ea94f074c59f51ef809e182c21051058dee47bc88254a5807614148f59498a94708ec41c85af294347143c554858b4a441439a81cb2909527e48f8882a93b14248d6549ba42e16ba02bc05722bd526640d88130b4a1fd42cc44ff89fe5182429c85311dd377e2e18ddea92f17945aa54678b4a519aa4ac5f10a25524e10b821f0b4a517aa48c5a70b4a16a423284630032174426c548f85be51c2a46c5a50b31522e2d285a9291302ac337846aa90f1c2418c54858f96167aa41c131241a057aa40c5070fe951fe2d285a908ca118c00685c5243d51f640185b081d703a4075884aa8f717dc8b854798b4e1694a2d547786ba0e42a3ac03f0a1a05ca8f7d1ef0e6932360768c8ca8e7516c28c5471807a462aa37d46b0b61461609886f72309238647083f8a8db20f4911946ba47e1b62928c83f07e5238692888e0a8d317cc83454678fe21662a32c5a70b4a5172a31c13d22fd34ce26d84ef09ca34e469994618e0e46a2a2fc1f50b35517609f84d2a83b1be4097841311d223cc477812710fa5072a2dc40b22b951662f9925aa8af17cc97554558b4a16a4958c66308c51f8e41987e2910b163c05d823110620f549588884a5c71f1c0e383b28dcf4b8c37354539d2a3c042388efe931316144c454518956129aa27c5810e4226264c4944da38a1e1a889c8452225458e8b183089aff050c6bf5277841e49daa25c04f04c1512619781d32209511e3dd8560a88b199434e54438cc6119aa20c4410dd550fe2e5827aa87b19bc234543b8b3206f42d154398b32168ca1bc1bd0ad150d6300804b084150ce1978e3103a625ac43d9104a863196c1678edca85f0d1413e542d8f7a1fd2a15c603265550a6300862ea84f225c4275425868a0c5a9b0c77326c1508e15a81c30759508600c80d8a83f15448d8541d92aa506e184892d07921cd2a0cc01901a9505e1198884a82b04dc38084c0a8271fc4a07c5ef0e9d50060038308a7cb0ef45ef4ded8f461d326e6c7a30e9535f64728974917f0c2445f88909aef17142e887469ae70fac1f68c5118a60eec59c4d15825e00b40b19163060d216e42d88f29a1316e4183472f909621d212ed2bd1b6e4fec95e940107da0fac18a85d107de0c4c00c82c71a1234f437981290ce64f949e9881d102a1fd412e8d771afa34546b9425d865a196c12e87d51b1d0976137824707da0fbc6178c7918ba278412e836d112625943974d09a7f634f41f583ed06260c542e883ef0032) (q (ReplayFast.packedGroup 6 0x57e0a7815f1b160a2404a8d0482bf01ac2ef862121a21504016841311e621a46d18d8b27da1134682414f8c424344396814f1ade057c37981950eee17dc3a641958b7a188c6af85df0a8201ac2bd8b5502be053c6b7872d0c4216ec20988eb129606546b385a70b4a4ebc3e78ce50976339a3e7c22510421e8c6ad835b06c62b422bdc14f1ade1cb42a0806b0c46357c31085bb0bbe104c475894b044a208442891ad0eee1e8c9d78d5b06b60dbc62a415f829e35bc396854100d6188c6af86210b76177c20988eb12960894410815f235a1ddc3d193af1ab60d6c140939f18a9057e2a086231abe18842dd85df082623a448785bd032a359c260872d11e621f42d2885102be072c2bd87cf0b3a35a2428c14f1ade1cb42a0806b0c46357c31085bb0bbe104c475894b235a1ddc3d193af06f6356a3e7c5410c46357c31085bb0bbe104c474890f0b7a06546b384c1029e35bc2bd8d690f9e1fc46b1846f1ad9053e39685410c46357c31085bb0bbe104c4778955032a359c37b88c3029e1cca396c5410c46357c31085bb0bbe104c477895511e621f40ca8d670e5a35a42838d6f10a2230e1978d5c90a31bdca4247cf80d60ffc01a948b28aa354c6978d6c8e5b188c6af85a50b5211b46b1945522a235b423f8d20832b06546af8623888235920cac5a70b4a102c8ae8d590a8218842ef85bb032a51848d48d6f0de60c9c70a91f8832b104c477895511e621f42d385a5081645746ac84f309ee35a46b783270df206522dec5a70b4a04c40978d6728b635622ddc02d21a115062a086210b7a16ec26d814d0b4e169431187cf09de46f43968d6e8f9f136c2d385a51abe37dc396c28f09a64e8c8d4462389b60cf22ddc5bd0a82136c03594611bee359c2ef802d0c4602546ed85bb1a31188e26d946109d638a42fb87a3051e1d2c12b87f1007238ac2ffc47d1a6516f62a084db029a01ac4098217043e188427284e109ce357c6ff8df90bee02542de87a3051e17ec3a582570b9a1c243f88de5001600e413d8dbd064634ac0fa920304ea074c5838629168916f62de85db28ce37f22fdc5f71bd916f668780251ba216ee8d68289033a1ddc8cd45418a82136c2e391a90bea16ec2f894988b7716ec71784e71c5116ee27684e11c5915266ee8d1b0a8f00949f6454189b646ca25ec1f50fea167219ec8130b4e20843d5853c83370cbc19e4195925a162439a414f8eee46b2035c5a70b5236648f28d5680af23a420940358c4217ec301860100d6536c02b90d10c06180403594db006a358404a87cf1c190256148939880d7188486886010c061504706819b1be2009c01a8cf30bfe16d42dc85a509de0c9c20988e911e623bc487887d10d225540ca947910a201ac09884bf02be13040e581af15da188c39687cb0afa167c704406b8c0618042a08e0d006a0c9c0ca947910a2066c6f880270b6a13bc20988e9121e16e40a784c103321804301819b1be215047068035065e13bc0a7809519e6064c2ff85b9004e16d420988e9121e0c9c0ca947910a212fc29389251112247c475894b0bfa16ec2de81b30a8e152442584bd12865154035877f1c161b3c31941958b4e16a40ca4095804e16d420988e90b7616f4022884b0126025425e948b1ae9150646186010c06066c6f8802719e617fc2da85b90b7616f42d385a9299634ec5c884db0a0e13dc2098e0910a223a4098890f097e13042a08545097a522c68081990326149c4928889008a212c0498d789a03180c3008b9109ee21442838e090b72136c46194cb1a7604c40cd8df1004e16d420988e9121e1304479887d0ae6057a5c8c8c315e71e8c8d64aed80f601dc1188047008a527c29348c38c42434430086031ba60a240cd8df1004e00d42da85fb0652067446184db082623cc43494dd1bcd230e0ce86010c06230c7068289033637c40138cf30b6a16ec2de85a50b5251848d688510eee1394098841315da2bcc47488f311d603ac43e88691296057c03b8633035e15cc023883d2205066e30086030336374c4618e0d1247142c2fa91b2918700d4310832d21a1066e0cd8435006a180430188c31c1a142c3d185f50e9a1c246df83231bcd230e01a86010f9f0cbc6f343418f4614f201ac601006a535c6f8433d83ae1f5c88240e9851e45da01ac6010c06066c01a84db09de1394706946110a100d60cd802d0c02180c01a835f19e617fc2da85b90b7616f42fd85a70b520cf470687a3082623a4479890f10fa1f3c8f2915f087e010ca6d83411ab251e44288131098212fc5aa8165109606bc0c085270332537c074949e8f9f066c01685b5006a1804301833d1c1a1e8c20988e9024e0d7c2ff85b90bf635843e794d329b60d046df8709062e0054147827c868300b420988e9121e049c2d3812f16aa0c1c0c983410a7a230c27b892310a2149c25f47cf86620d146df812f060d0cf60cd802d0c02180c01a85ff0bfa16d42dc91f90efe188c6ab802d082623bc4aa873523f20d7c67985a70b52479414787cf1286230467b8dbf067a0d145c84cf7805a104c4748127025e0c1c9b28b548f9f16a42d391e50f9e379a679c5a70b5233dc8f28cf2832b36fc8f28d58806b180c3008dd30b6a3404a3c803529b606540cd8025033a214409894e11a2237c455f843529a9344609884e527d121462d385a91ace) (ReplayFast.packedGroup 6 0x49e28a3c153228d547641c85b2a42f485c2d6551b831e0d72a8cc56909e6168a8a3c3db228d2d1e5a387e2aa2f0614292536b8b124c8c1ed936aaa2b545ca8a8b44aa2f054c0aa8c84aa2b055c5b54b25aa2a2c9458e551582a605545f151d3a3a616c2a89d4cd00e954460489426aa1f054c0d0550d896e1492a85c58907aa50aaa84c863109d541e2b3856103824672a82c3cb27d9540e41c88c584762312a80c83d0b6553fe41e85aaa9fb14e48f254fb879a4fb2a7cc59b0fed53de1eb8b60a9eb054c0d354f380964fa46cb54f1904e209440f835d075208aaa77c75b06e61e2aa76c841256953ae0a2822aa8970ddc1b58bdaa16342c47668ec108de3b0a867c1c7037e135a846c18f06b53bc640c88110ff10806867810483ff182ca2541e5a11a3bc4238907483c7249c6f641a783c607fc0f241a3834e08040d141df840a077a19fc8c1067d451e2c49323228e07921d2c8330749455e8f2915705f153a60df807c995b32b413a8c5906e62b12656ccad06fe0d9c5694cad995a0d9457e54e795ce0dfc66f54e5870e2b9aa71c0a101a9538614c911ea9bf071c1da54dd80c209eaa33c0f728cd225630194bb112a18b2a26c723289a16caa6dc23b0eb605fc41c85b3126a2204460896f067e06841938786a9b3218403a54d58b2e1fcaa69c75b02fe45a2a54c839294b08ec2d9549986ee2deaa42c85b1c1151fe44d88fb222d2a761b68a9ca8db19fc5f65467813e0be2a30c15326f9076e0d0820503b55146301862ca1c7125c37890e2a7db09049f6544fa1ea05b2a24c59701ad50ce110811ca857477c8928da2a7db21049328da2a7d3465c03a53e58d8e12ca9d6c4ad0249305e5f18c190e46305a9d1c26506b52c960ab8b24a73f125c37853878eb61e2a9b2c0f305f14d8e49b895d0da14d7e61283d918894cfe17986c8a48f491c600d33f079e0edc600533f97ee0f0c607533596f62e141de8b789da33b4c2378ed0a60f03cc12181249daf11c476b52f5813e0352397c72f02c94b563958727183d4aa6107821b0239438e36490e308cd4a4e1a3926382820c5a92bc3b32686070c06c524797da4f945ee51f9848607d28e6c497226d46e65dd83c7175546ce0c092b4a2cb14ec60a515f8df204bc184515d828a0c5a8acc243023916ee09785baa227029c16151058b8e170c1a2942f002a0c6a700c4031c0143262739104a187177c9f44d7fa8fe35fa827cedf270d40fe40c90c2931f17544c74d298bba34a20cdc4e1033536062f08d809c630cbc7184e2f905e513a714c5e1286538562b8935e8df71ab437d4e0d90624d8a705c23d25250e961e183a49a6718346994cf1846a33c24dcc23f137138262ef92109c0f0fac8894df9805251226f8c0ed25e937b60da92a89bcf08f49694ddd847e46e22bbc577239934860c58d209ba74f54a524dbf850e50aa3b5c6bb28a113363b584cc9b7b13e49d6423384664b524bec3fd12f925a612489689b4721041f94d99853a491a6a9c0331aa535e616d933e9aeb03d48b24d6d8956495a6b5c5a52191053e0a78d6a8247083c10d81228557196c1554d698aa211a26b3d0f502e935962b691de9933090c64c4d63806205ca6b0c60d0c1e20aa19fc75b067d357e2f6829e9ab70abc97144938b624c5c2494d59907a19fc9b593229aaf0064007811903e2034a6a9c29d22b1353e0de85649a77207c40c8715239134ce32f85e70bad016e02d822a9a4309ac1ad448f81ca123a68dc24301e208aa688c60304c1342e8c883189a0316a407a822a99e708e40d04cf18ae616ba4d2c9a50bad3396672847919cf11bc8274ce5a08a11cc81f4bc197823394637815315c133960ad815515752f0653e8b3d02ae2d6a5a0c3b707762d025c8c66f015616542344aed8d7e175a4dcc0e3266a488a4b9c68110621b5a4a1c0e50d56124a2acc0a90ab211a2492c09f0589230e2d2930690a315bc91147cf8d5651b2396c23503bd188e11a81e08b7b20e49ad45bb8df20c1a2a4c8390476246c9b745438e121d222a0c5070b35057e0af84bb8882368a0afc62121a2150425d815f28fe053c0358df70262025468780250a8637440ce93ed10ca21e40b183291bc9150e86887a3032a0a3c01c8d2b029a085c10f8de503ea074c583832307260d146de44bb82be3654140917682bf057c25d85430a920a242ef814f0c4243442a0802d026216ea2a4c5430976057c2ef814f0c4243442a0802d026215242ddc41311e621f404a8d0b19fa0ca42de4549804e01ac2ef85411af64fb22a1cd8b0f46150c14083968a87057c03585df029e18842a190d1012a15040168cfd082623a447988eb109a21a44a585ba8a8701ac0a786211a9e15042a18549012a341a2dec1d302c9152601a85df0c42353c014841311d6252c317862d106e1ddc479886911d2213438b8065009650d421189110d5646b49ad80e50a0e25cc2a4890d08ea12422a1c06b006a177c3108d4f0052150420988eb129618bc31688f310d223a442684bb02621c5c0a783ff012a0a3c2dd8cf10a8616f4283847b1a3516f641b85a70b522ef45e086ab0a3a52a49ad4543921e1bf426085430f66346c4498507137116ee01a862f0c5a20dc38b804b2806108c0cc857ba6b6498c4b944bba8fe369a0cac5f70329057e0a7815f0bee00e40cac28f04ad))) (q (ReplayFast.packedGroup 6 0x11bc7eb46d3a4961b4a930d1e724c14826ac9953ea3cf492cb075037964e302a813d1e72885407e2f8953e9e3717949044f179f2a3e8c2378f989d1f3c5c78f84e31e352d5609884e516a939ee30b827a9c933fe42778f0a9c8b391427784e5206d391681384e7203d390e73d8e431c8a138c7244e7b9cf613bc2728e8e9cf739fc2738e7aac4b14cc29e55bd806e13f4ade5623a376139c2778fbea843003ca1056218dee1cd265ac3bb196951be41e946eac3f0db4567558385e6560ab0ec02d09de4522ae5c7132b953806124839b1c01586e11a897aac333d941678fb4a13b0b2c84e8f7497eb2fd454f5417907a51aa98bd31725cd32d60d69416993b0dcc64e4a9d97ea2a74553497b907a25ea5fec239070a585a5a9c75919692c9e5fe8b2707722d4a4bdc68312f53ce679c84e31e511cb60d785730e59585e41f83f8ac2b161c75a56139d6e1e0475d552faa5e14f2b08cfd11f7a11b47ef560f907e1b5a88cd1191e095836a7f923fa47e1b52a97d52f0b35582e9329122ac1320f44bd5607a96e16b2b02c24124cf210493346d3907e1b4a5fec3d107762ff2b01c7af035e15f42a656018b8e0c62affc13f0e2957f62d884852bf7240c4994cc5876e3312afcc2af2685131626285a2abef17bc2a155f588e240a2a9ac505297d45761d9915d075d513641c944ca11706a4a9a457b907215ea830c667092e118a76cc5910fe50e8618183a09afb08fc6be47df8e4216043ef497f9db2422c4bf847f08f64182af9cdf12ad34c5c2d647898e461e249a34d7d817655a23c4cd7d0f1157c653383db147d57be8389360abdb013c13155d3879e574a563c67f2711217e42f8ac6abd70f041e18b64abd30f3c1e18cb8abcf21f44a855e5805e034aaf1d55b2b261d32af0c65f0d31577e63c8367194d547611f951cabbb15c45af55db988a30941e18c32abb309042d955d78e12141c3a655d59032204416e87f4aba70f0c65b55d18d2e175aae7c9570fb5408e811801ea40b209c41295ab240a09fa100c2010b61528641c94a0ab9b4764aa455cb8292135a502d5cb140a29941bf89fc940b0ddc1bc8a04ab9709d451f838513f1563e4198492ab17562cac74a17942e0f3c1ea8a0c942f285c1e68a4883b708bc0a981daab9319fc62255c78852018a9efc00b27bd57160fc850903e954be40c881f2a5d570e81a8f19065e4042177c0ed05dd57061e08cb8a07b17bc34c5023904e20940a094ea9d9740f4765847d204553a60e194e8ab7f0a64148835aab7b04fc0b755bb8be21142adcc52908a156de22895b58c2a10c2ad9c4711e5556c633f923683bf161c0ef44a381ea128aad7d58d18ea32dc1e08b60ab5b03c403155ab80ba55faad4c241046a08ec53e55a78cd20b1aad2c243019e04720efc83d03bd539ea738c74a8670844a1955a381e2062c03155938b86564aad0c013001609ac86580629fff0c8c7ff559fa02e3c541938ffaab3b2064408873d0fe9566e5b2857319b95666690898e935356644d48275070a2662accc9d113e60dfc4d04b57876e0f341e78b56aaa30844aa8559785ba0482acac2df07620b1aac8c13d2b21564e2e286c8ab234de42ea8316ab1f2cb41ea8c2eab1b56345a283bb18cd56361e683b716a5562e1e683cf166d55fe4138819104a2044abf55898cce119aac3c70922e9561604e809b04554c3604e930cab0719a41615581814e08aaabfd1a704fd55f63068617053d55ee0058258aaf3079c06c557789624a1a4eec20f13b955d63339136aae714143fb5571803205baab7c50709e634eaaa0c23b06fe5502ab6c82f0b0a16ba42fc85f27114eb607a80872759550639188392a8155ae2b981af220555a62c3924caacf19a416055658b0e262aa30c59328c123161b988c4a94354743ac94a0a93720cca4d55638fe21a82ab0c23f0b65557e971859aaabb113c090555b8b9a1744364555986ee09d2aabc81910221fdaaaad15304aa00cc0904b1f963e2c741dd8bdc963f0f341db8b1eaaa70d641ab818b04f5444e1d791130761553e258954e9107442c29e433f867e220aaa8c2210249553e3509286918b08eca8e91c510722312aa6c4370a6521be0d683c110dd526e11d81570b02526aaa5c23b1c5d552601b816caa8f021c14f55458cd2533aaa1d1c50f11077e11785af126a24cc440914503be0682aa0d18f0b5d54fe32f869c95db1b0c57652158b0605542d69215033d3b5e8288ed7208d54f61ed8b20a8c313146a7541182fe08ec1b29460a70f09941c6829ea6fb206440887f497eb50445fa535988161c4c2eb495f84ca257a462c8c526b249bc9c3530d83d603623c6c761030a206440f891f11821e32938c43724e12c960c0854926b6139c9be4801964a2a6c551815b14e91e36292930d096a0c0c38a47898f1a20043c45539906654e2a9bc3d92a6d54ee080822aaa7316142d555378b0a20e439185ab231f24d4499896f12ae1e1c402918eaa6b12d42b4553381460b0aa98d3171be14b2e6f692cb1be154be2b482190a6554b60ab8155165954ae0ab9217847605fc90b55298e5609d2a93c00b0026090c06c43a38f620e8aa7ac0c129e954962798568aa4720cc95a5521aa420e141bc8a9aaa432a7c1bf8bdea43349fc90c41a781820f5c0a98587034d449e42082390b0a449c9a3551f8b2a) (q (ReplayFast.packedGroup 6 0x4e62b93c8472d6951963329464ae171744b85572581ea03bc2335723819255c2b90c2d7299d5c7e407881f0ddd50061cd940105595196a3282c101460bfab8ec0f305fd12be07a86bb095e2272b8dc8452405098e37c832104c548369068002a13b42748c4551b8ee6546ab8cc2b72e2f1f141da570b85662632b83d70b08fa3e1227dc4fb2e0d5c56a1a90ef297550fe2349711287d5c4e335855708d15c46a1e923b08c95c3e052849908c95c362ab965aae171104a5f847f0a0a4022b84c84d28695c1e383855109ad5c1613282feae0708c405d92da91631ab4458916aa4d30eec934570186d6479a0f0c1ad07920782b7fd5ef22155bf62e285d10e9d4ee69dc8b572bd62d3297dc5a725f55bee2958774adf3464418d492b89b605c4b1a4873906221ca2c6c58d10dd242e2e386988f6b17bc34e420388aa1ed40da8ded0a9e24ac101890b09215bde0c7877322160d74b7ac265072d4f2e37b813127955bce0e084c70ac55bc628896ef8bea487ab76cf631f020e6c7c9410d848607da083c10704060432b75c3e702fe222292fc0e524bd5ba62b784550a9d45363b6839706b5153e2d8914d0a9d439623790e4adcf4c9c25248a5914a1142563c831158d5b962ef8910adc7170c2e6874ea47f48fc9115581857e028cac0546b8d5a3a3e41e946b2ce522e641e88b92ce539167228e8eadc3572c9b0569d826e5a72afaceb11f7a11c47e84ec58cc611a2679c23919e52fd676295f520392a7654e8bf4a137178c2ef85e5213553961c194e4adbf1a0c3438ceaadbb172c2e28654adb7174c2e48698a9d70fb40c394eb2db31da41ac56d7a5da07d2a13d1c90dd10986a138260adab43d46b1564b907259fa183d64b1d2a075c75442638c060ccc142862f129243740938263000a0c1ab69c249011e212a5a3c833168d5b4609884e72d9f1bdc26056cd8be24f3ab65ca93162e054c5ce56c9ace64494b0b4d658ada35948a691cea3274cec0dd919303ee5b1e01b8b9ead8b038c446491d925224723a1c1570476068239dc7430e76175ab61c3ef0d8a20aab60c243019e07e2b5ad1c90ddd493611a924c838b0714b5a56a3805e5a8ab5fd6b10bae11842b356bd8b464deab5dc1c70f8e0ec2b5cc21103e95ade2f48746ad4f10242f796a6ad6b070400f56b38f7615a294fc1c7253d5ac63df87c30bad5abe35d889cad5b03d42535571801a55c2b55c52909e615446b485d109a15aa601d80a101a55a9e33185d6ad4b172c34e4d29865a34a28d8c4fd2361507e27e941ead47028400f56a1909a4ecab4fc50d007d5a763808306ad3700541358312a67b0b6499e52d7804601d2414c603009223a441490dd265523d602088f48a4f540496b85268d131f542f086888c8b03b43225699a4b6170c93f433f825a04ac097833ead2f1ce439f8aecad2b0fb43b4882aa5331a3494c543d815650f2b49c7670f5550660079418a14b429413f5691ad22289c0608a0cad2302ec05e8b1cad1f464418a4f2b9e823cac2368f32aa531c84a94568d8e1e1c2c415568ba8861bc4b44c0f721e15a1e382870310555a1611883dd01720782b41c5f70e9d5a0689987c50cde0eca42ec23d07a6217291cc0ed247159fe471967d92725582b3dc7650ec6175ab3cc6ad0c11574634795d0acef211c8f487630e721eaa36bc6ab0dad579e16c92eea6df579c0b24cf383021d6441d83f911be220448f896f19e64dbc2738786ace318ecb385675807a0942b39c83d2ac159c63239142acdf210c3f9566d884a4d023c2c8372ac224d449b896f12ba1e1440486d8acd70e1489156698afe48ba03dc4cf0ad101e603d800100f1186630c882aaccf3e7c7d187d31f4959961e183cf1965598e11e885c8c8b1acc973864505d942f67de8fdf09d63c0a5fdd0bd2cc62f8c1db8bfaacc70f2c1dc8c62a17b301485e8c6eac6b58d47e08ff309de3c1ab30c4eb1f7d597e7f48fc309ca3c22b2ecfc11fce1394783565b8cd6118ab2cc74114c3165c3fd4a018f76280453056579032203437456559032203431c86e894af18dc321914294873e547cf84791f4528063dd8a5714860ddc5004a578f76290c3dd87bd14ae0edc9f656538482582a320c6410c6a450a322c90d116918e631c8645228559460af8dae930720fc4c183f282cf193c0b0c8470ddd000e0b3800302c1593e1038490ac9b50ec8fc85a2ac9707540ec8efcac9317c434c5647907a20cc67056459f863adc2388fd69c6317847184e29805238a299fc669267d56f60f995bca5431acc95054618f7e5182a8fc7bb2a3d42363b9908ca9bb1874a6e51cd8cce4732266c189099910761ff841c917f092c45f4989905e2622a0bd4172a01590e762847d203958ee7f28fe10f0258eab20c47b1d8958fe22786eaac7b199c231563b9fca3ef48dd8f02ac73179c34e4ee188da3b822aec0a90aba0722b11c23b12f547de61a8c3f07762cca8ddc5e5005a13bc8fb8736a233588c88c91baac6f11ec7de5635ac6a3c342748efeac6b13b42758fc6ac6712c409054b7907a52dca7f563181e60472b17c61704f11b4e36996168f1b1e3449a5607907a581ab16c66905bd2e8e5d183bb1611479e8f39616a6c720f49b185b0ac574d8429e533f8c2e4cfab14ce551f420a1c7a4562796f62a1c1c28b82ac1f11f472c524b9f86) (ReplayFast.packedGroup 6 0x37c497389ef253e279c0f084772ee10aa611a88330b1e072c3e5801b080a0044204840b132e034c4bf85b10b3e24cc94f91450e3a279a101c1dd138e101c2049337132e078e25684a283bb274484381dd1362102c20481e3253e27bc0d789f510660f6c11a857d23a6054c4d041e3a10e07744f389f5074a26c20eec1e30036174c204840b03ba080c4f7929f055227c492a869505890aa610189ef09161024205859113d615ac94f89e7210e26c411a9167126645142c689d084075d944f481e30812115410189f109623f42101d76513d2077415487e9210e26c42b981e301e6175400e85c90ba6004436586ab107a1a7410189e7055e25dc84482f88553421c4d881af0ae608d40ee86732eca27a44c981e305c217242e983fb080a101c204840b08aa4dcc82f908520f612c44f8869d0d5620f4164936304065ba42ef860113ce1bf43d982af11223dec45582a883bb421c4d8976513d2078c00d84050022102411a81dd137e03642c38eeb096227c435586832c0d0776bb289e9210e26c42c381e3222a279c0d68235080a102443792cf1dd627c405786ab107a459c101893313de4514245859103ba27aa437d76513d2421c4d8858703c644544f38235096227c4355883d22ce24cc8a2820313de122c2c889eb10de27420eec1dd1341445607985d5003a172400882af05f2472c844c25704ca0c5a843c1e30486421c0679631089a4a02843c1e301e6422484386bd2e0a4782844c1e30b92174c84391db236a553c0f1908723b646d4121884509624ae2843c9bf2eca27a42e485d313e2421c34e86830812547c4f784551fb1421ebb289e913e226fc2e485d30812102c4fa869b0d023ed47ec83c713ce4a7c22a89eea0b703cc772d5a5089a4632769c237148d269e11f96069337207c17d4905934e4a7c4cd49018396167a401c83d035e054cba547e18d024e22357c23f2c1118ae849906508de41fa245c4090816511a207c6ab2c110f9605c8ea883c7078c35e926c83c7265cbb289e90baa172420284070812102c11f977b0ad6078c4f7929f13ce103c1f289f510661ec42d88933228a255c357848b0c5627cc38e89b10b2627ac3a387210fb611bc82d471d81760782315d26d0c9a49b4bbd856b132e08fc1f289f5106616c44998957081610240f189ef253e18ac4f346afaef615ac4cb823f07ca27d441985b11266255c498840b0812078c4f7929f13ce49b49c7848f13e61934315c8470c5619cc901462b8f621f84302c3c313a1123e203840b0eb61d644f2936113d90f96205840903c627bc94f89e707ca1694bbd856b132e08fcbb289e924da03941f788451ad61eec4d8882b035a123c4f98839249a26fc34a9779259d123eb4a876713ca27b40c292d0881f5dec2b58997047e5d944f480e5081e200cab48490881f265cbb289e92ef615ac072823f1202103c242867303c627bc93685b1126224cc48391450922202424789f5108a4452247c40b08124a7c4f3856b03c226c42c9943713d6203490186210c9a471c4f9440faeca27a44cb80e5047e5dec2b5890103c627bc9368993080a102420580bb1362547c2c9943713ea27ac3d688330b6224c4499890712ae123c24886050d5e103c23e8fba881f1b2c1fd8409081612043ed840f09c61c8438e8893211241f44a486e30c56421a0f1d77b0ad6265c11f976513d249b4072899307f614fc22a81e30ce624042428481017a02dc4df869513ea166441993750f5e136c4988933120e249c4ab848f0922152c3ed86050d5e1bdc2f293f0920324044828907126e51f424841e3aeca27a422a977b0ad6265c11f926d0812078cbbf85b1126224dcbbe90cd137e02f477297731da55dfe4168839240619344f9577daeca27a44938ded13ce0abc16f41e3932e08fc936801b0022035406981e3222b5de488a577baeca27a400d801108125ddc069931113de15bc22a8fd4aef3112c90141e38ade5d944f4882d101a16c4afc893103c6279abbbc40508121b9abbad31113dd5dce1689370a4db265cbb289e913e2101420484b3107a49b43399308aee30f249c4576f847e042cbb6d0cd126e59cabb5c0bb1b695d963639764aed3279c3d79767a53e27babb2c407081203fc2545763843208440fb5761880e102435d84a8aebf1aec2505311837a4c42baec405081225fa955d37125563232851c0ff21455d6e9e481faaeb3521c838814510ad18d62e185cd0c6a509ababc67f2c0d4f1e1ea93b896af4ee45ab93c6aeab0e1c1c18aea8fbf0ef43ef575398ce31d464b9751877a50aa2adc82b0ab65d32ba7c7ef0fd220aa42fc3c910bd5d36b4684d6a49b06b42c383c501824932ba5c2350ae6474aba4c3bd27112da62b785870afe2da2ba3c589046a48daba2c5530f915d0e1bb836517495d0632f86611055124e07686b3092554eeac2953aa81b0dfc5ca4b478b865032395c72b168d5cfe2f787070e9d5cf65da8bab1bda2ec2b9dcedf0bae19948784b478b022d1ab9cd5151506056c56257378cbe19944574b0396f62c0ca858b84ae5f4c3cac4972ea7f317149fc502988de40a2b97c6f105f52b4e569972f06d60d9463a57358e721cfc2eb5733979e0dfc5ce573195d60f0c56c572f958a0d84573572da61e1bc262cc3db19752b4e62c8ad306ee328ab95c2c3057e19b41d857298532))))) (q (q (q (ReplayFast.packedGroup 6 0x6c625081dd002e0ddc4e288410816102494f840726c2275c0c089d919ca06bc0d881b3135e0e64646967d11690e661cc82a118b60fec49b956087f7278c359899107f6433498c885d22f2239c454806700da2152672c23907c6216449895608943077400b837706be3394205840726c208e41f189c513ae274c0c08841094206a442c89312bb1128642089a11aea08844f9825b094233c445a44a1880e102417686a50d5a128425589da9aeb101c20484a90d4a20646ba88b524860baa6bad76113b620fc678c9392bb13396bb289d283bb005c1b583771392005c1c0837703ba0d7c2e4801113662d5e97782af04b107760ee89c493eb1614bab49f38ed20d6a4f3c75b13cd27c612191928f0f1d6c1b6878693df42d476449ed9fe243947ea49eb902e1fda4f4d7492466477a4f3c3732a9527964ed86ab13a51f7e3d882410fbd27466729051208e11b482c49c7aa1201da4dfc2392c2d26c611f951d017a48924d4c4b72a2d006ebb2801a9343005c42095d9127a23944d491228e5b054c39649978bbe3824300922c9327101c20487da9283090c0679630925342dc1ae491587ae53d245cc23f117124361e783791b450a8e151897c92130dec1c38274920b08ecab648d981e65c1242ec8332cfe2172091d1f92552113409148bb921a236422a964f24e522ae204840b120921be2ee90c890db573c49944a38e02128a3edc0f509511ca629f859e8e3b20fc36c46fd8d5a581a303c0bb1371181622a913e8b1f087c415457d8ed20d5a261c3332d3a22ec44b820a894704dc1cd830921b645e2249c1bb0759123e1f383e30711122e9e38b5683bb038c076899503ba274a22bc29304f90aa6450917885475a84474420b8c1657b2101c7ab03c7205c3fa41358d5a25ea00dc243003a006c2e9801118b604d41618597019e05cc8fe41e18ade4b2a09ac01b0ba6316c0dd96c10585005e09a801703bb101c20481e2802f005c4fa81dd138e0fa420589e901da07844f78d6b0916080c4d8856b035208d42d6893110b2082c4f681811341082e203840b26c2128a0f0c9e9026a005c4fa81dd138e006c2e9856f08aa37c49658909120e279c4948931041626c462d81bb05865b042cb89eb03c212c4a7f89f0841744e43ff8cf083c31014204905d081641f429f801713ea172426d84e3096e166c84189ed267614e499c4135802e27d4105848b13de078405781dd026a27c44e389970ade26e2105c1e1015e04d44f8899703ba271c2b589b883c304d44f8899703ba271c0f0856b1372265c00b89f508160a8c4f78d6b04150a8e4cb82a30a7e07744e3813513e2265c2b592231262452c8b582a1002e27d42cd875118b6279a151c01713ea165c105c0bb136107864cb823f03ba271c09a89f10d5a5d743399608826b078409a42038812102cb5941e1932e08fc101856b03c207744e3820b054657cc4f742a3802e27d434a81dd0036174c204840b253e0aa2105c997047e07744e38409081626fc05e92d3255621b4151890713ce37c4bb34203aeee078600b89f5132e006c00880d301aa1a540f089eb0b2e1fec38b874113e6123c00b89f50812547c4f7823f0ade20e42d8893512de26a43c341e18812005c4fa951f13de07744e3823f026a15d4af94135841627a2099c23f0211005e00b81e1136215ac2b89774802f005c339883303c226c40ee89c7026620cc0ee89c70406265c071823f0b6224dc8668135015e0422101c203026b04d400b86730f96077400d85d30812102c2cc8687253e26fc154c2c705bd04d600b81e1136207744e38409026a164c4f7867f13e20aa44cb84af13d254c4a9c42a983c226c409a859313de07744e38833047e16c449889071be227a400b867f13e2082e35d8409080e0aa209ac0170ce620cc0f089b103ba271c099d3112eba27bc0578203132e08fc4dc85b113e224c448381350265080e00b81e11362033c34389be802f15f44f881e1136207744e38017262227bc09982032a7104ce204845726e627a200bc5850afa27c43e581dd138e005c29f85990266082c057845713d237c422a89091206121222bc40708125d7a105d5390afa27c40f089b103ba271c49889071be227a4bb0821b04265712099c0170afa27c409985850afa27c441981dd138e08fc2d882039262241c09acdf1095627a200bc5850406102420589ef253e279c00b81350c0a48da09ac57d13e208fc099c4b1132d005e0f089b113de164c4f58409081650dc40c820303ba271c4c98407094227a400b813304762682099c0ed0d66161441983e907f6101420585b1092624c449989071282255c24886070fb6115c37a8729111e2454099906308e23b9a099c51d098604cc09a8858802f07744e381e11362102420594371032101c25089e901da1acc2c989eb103a4a7c4f3801b0ba60b1c0de85a50b0a20cc10183e9002e02bc0f881f30416033c4cb953b047e05e42d89237126224cc42c8903073a121c7be84e51ded082e4f381dd0b0a20cc4e389bf078e082a2bec57d0ad607744e386ad296d15f636581e113621f2c98889ef0ae25b6c7f844a393ca05fc4d042038812102c3d8976883c31f2c10196db080e10240f086bb055312ac2504203880e0aa40f082031aea27c20f0c2351066163c0ee89c70812102c4f485b1126224cc483914512ae) (ReplayFast.packedGroup 6 0x11662e885c70d39110e9b1844308b2112c708445988da1164221844b1be911662238443a6c636742368d9529ae110c22084491a2d110e69a93631b3a11d46d784431bd6594486884ff08b253146984459804a0a1c123804b080216a4259810300ea2184426943508b2212c9b5c1311b4d37ae69a8deb2d3e34fa6f5cdaf1a6a4d8c6ce847526d611040128e271c3a17740cd8deaa6d713d42208c771a6134d669a9363a8aa4d8a6f9c5f10d39110e6f9844326d54dce024804b00d54dae2d485a508c636726f9cdf308da2094409937288872094409936b088611b49b9d3731be9110e221866326d638429b9c4470ddd4dae22186631be63672711c00b23f537ce220846d1b29110e40993631c46110c6f98e1708da37f26f9c47908e637ca711ce2308e63842221c5c50ba2110c8e153638b4a16a48a8936326d611fca47536ba6c611047115363a6c637f423f8d2aa6c711e423d8d36a65f1d943b1881f22864e2a989c585245d1e261bf87888ddb211437647618ec2545a8aac00d22a94c460178beaa6074864a93827aa40b17b490252ed8df217843ea865b0e6a2594450812728014b6e2fc92eaa5a30cb40ce93caa59f04c427284bea593071c3e392e3076249b488d929ea58b02e496452bf88fe3f1294dc6bb09564a6a95cc58523a14aae418867f27214a6686e894b1b7e0cc494c52a5aa360e42303c5870c0d4a8e1cc88e2a5334ed4317526b82fe06043185251a28a5a1202fc2250452018a02dc05f00b5191e323863b0bad237641e926a8fbb20c439183790fba23749285297838e1f1c9bd84d507614a062c29166a4db02ac33782c2a49b0ee4b025243a7c211a433587f8a46f114c919c0ff0d8e5b9a44ec4ad1139172635585c881fb03f400f523187a24742916c0cb23f1489606880c90d45485611f9230a40b0a6c8344001800200140b14d4d9a9a10828fec131098144163dd87f485df1acc1775101813a55e245dc91d0dd115e62bc86ab1175247640f88110f551e66147910504ad18ce27e91a08c6351fc10546198c2617a43cc91012d0e19b42eb45b58c6616d431846158c2a186200dc91d003547a61ba94fa80230044b9351e380225cea8f0c0112e69477e00895d08c6b004431a51d780224c4a8e9c0112e151cee008873aa39f0044b5151c980225afa8e3c0112d61470e0089426838b00440e251b580225b5a8d5c0112d69464e0089654a31f00449764639802218e28bcc0112ce119060088640a2c30044b3b5157802259ea8a7c0112545451e008969694af004452b514380224a62811c011204544fe00892bea2730044a74512380224a92890c0112b412bb60088aeca22b0044ab74d3b802234ea64cc011193134ce0088d32a1ef004498150e580224de2827c011209d436e00891209dbf004476f503f802240fa865c011258930b60088c2ca113004494b5087802247a2842c01123912636008898c9dc7004477150838022458283ec011229d07f600881fca0f700448a15063802243da828c01121951a8e00886a280fb004403e401f8022007a2ebc0110bad411e37897112c7a5a227eac18129d93df640c86ee8b1f08742c749e9906a27a21fbc83107ed1f861e387e08c0b15e4302471d8d5a1c72414c28310513b663dd8ed89ef70904b644d59847635624d4c1bf13513bde35e97049dcf08f4b0b41c185225a6203dc1c100f53abe42096469b4700448f14d7f87ce534a592c23b164935f6417918e9aeb08bc90a4989847626226b2c76d2b3135662bf85ac99e308bc8a34ce590664daa5abc7071afd09c61f38270931f1db44c749e5876e57aa4f1c6172409276e07e95c693b348ec8ab49d786fe536a44ec0f51139163641e858c93ab20cc2d949d39f0e0e6c7b649cb835a35f248ec91d239d27261209260938b16246ac49b38b0e47423f0c8310fc126beb96936493530c2c1da49a58d8e562214bc613052e46aa4d1c3b1075a19b4a6749a18f221e6c415499983e6028494845118a2247aa4cac6df0dca5a1a4c9c7650c3d2646016948291c3084c10d81f6860f0c1c8eb48ab879231e2100c2350b0e02ec10048a98ad2158c3dd85a290bb21741e783cd16d9217664483d5167d21567578fbb08fa3f622eac83f11c1174e2f284128b9f012cb7245c98d0649822c6c23f25b512be11a858c894306040ab937e881711341fd44098486571200bc8472405004600b8011080f2104b2941dd847a2104b05401da7923e8a00dc7611351004600b824124ce006c4d0853b1346174c2e781dd0b9217544d2801d0022102c4cc8173076e0ca445584b71e091016423864f0f55077629c89a08037006c0ee801687f7194c14f401b934214ec00d835f003a1014008840b002e0e041bb83fb0f3605cc88c89d487f7005c4d0853b0a7226843b485d5081626cc4e589d713aa194c8e18d650f5626bc4ec8d6b2d0507761b583771391006e00b836b06ee006c4e441b18cfe52da00dc1dd002e0ddc1c0823907c6102c204929f06be101c9b081b1132a27644eb89b303020fec25789931082276c352856f2ad65d5c4d7801b13c50fee2e4801116ae274c2058409253e276411c89c5108254c42d941b183ba005c1bb838104720d7c25081b1091226843b489b3256e276c4f2883f0732258436c862107f6019499743fba70e26821ccc9392ce5)) (q (ReplayFast.packedGroup 6 0x57407381cb0bb616743f88dc927e214f2073c131080606740af828726e60094123803500be110c03b886110ca21a486e884b10f2232c4a88dbf2976039c0ae848f0c5e0cd40d587832205087e0a7862121a2024422188251b5502460af8035088636ac76e85a7005a177c048821f1a0e346414284e50a2214f210fc02d006a169c9b982870a7a1ddc8c3894f10ce23c403b897d033a13946ed414f843e0a0414d90d1051e053c25d8daf0bbe00b41fe8247006a0d7c02f84431b56341467a937315e636e427785d3122223a447988ef11d64374487887d10d225544a58d111b7e01dc317862d0d5a038c3ad819903261ddc3bf833f235a212c0b284f30356369c8b496210f5e5b3a25dc4bb1b2912f616b8c7f299d087e25e88130bfe37ac8688daf241a017c10b821f22ee59440fa8d2b1bca361c68744bd902617fc437920d088636ac25e850509e635bc6ff48138bfe21bc6f590d11b5e48342218dab1036204c01c8dd3272e184c6fe8de50fea37fc2ed87d500be110c6d585a50b3e16640e584f3219237da2ffc86f1bd643446d7805f088636ac40d88130b4a16a401685ff00724e5c3fa8cfd09b613cc8a8859f039634dc0b2887911de25f468e846f1a2534de09781311b8211bc7154d2585ae45ca480c13111e621f4480816499fb110ca468daa8bff21bc2ff8d1d08fa33f22ffc86f0bfe34dc69284711c2d34964378d25241a362c25ec4431b56206c4098217043e169425e4d8b8b4a16a49cb85fb001a17442354d87850e074c58345ff9bd643442ff8deb1b5e43446928d8b0b4e16946c3812909a6369a6c3c97d11e621f4016805f088636ac2d28d869b1700b402f84431b56169409884e512fa23cc43e8d87a97a05926c1c1312da5350e37b8d2e9a4b483443784431b56141c6a1486f9bd643446d7920d088636ac2d285a9256246dc6c186131a4a21bc6c384db09e6362c4be88f310fa36442388de89b23017c0e9936b02c9362e2388d129b0f48348db8443292636aa6c1c04127b121be10b821f03ea36bc3098d251bca074c02f84431b561694a49859f0a0e13cc3e58dff10de37da6b7cde51a8a34ac6fe8e291bed35762f291f29a87110c6d585a5042e087c0fa88131036524269cc5cd0e99213e02f8d0f2292347a20ec84d048e47bc22e841c836706cc1384799a90a082a288c77725ba104a048c4430a0e36aa02fcd43088636ac6ae805f1dba51e46e5405f80be350c6c3405f9aba017c40d821f0b4a16a404883b30a220a6c2f6917704ae003400780390632521c2e88d391bfe11ac2388e188a23206c10f8091076635742218dab0f3202bc427804111ea0b7c2888db8909f43440148d6f1b5e017c906884f1c5a360c68f8dff237a100c0988249011e4dcc924897c9adf017c14c972922ee51646ff847d1c651e666ae805f0f325ca46dc47999036087c04883b31aba110c6d58799008223d46b793d50a220b7a6b7c4431b56374c69c47999b5e00d402f920d109e38b469c8d831a3e37fc8de840300724f244be87991c6623a46b790dd1a5e0a1c99586f306620c52427c05f088636ac38485f71b2102466ae805f241a362c6e78db90e125ca42fb96511bde349402f97290502024468248259a8e343a048d6511b5e00d4868948b26e6367404884010052096c114882505fe091c3848da70262213c44b932b06620c5c00c933d298537be12390d11b5e522c8bb82570c26003c18b83311a0a369c6928d9d26e636fc20181312a21373e6ae8db900be110c6d587090f42141c9e04d91a90e0c540078257071a575a6c5c03900be209411482d704b245cc2e2828f05fe5c826aecd5d065e36426aec05f241a34fa6a8c5070e9d017e02f8d8a9a87350c191805f064a35446e78d8a9aa335446ae8d2c9b9f4344a65844b1a95350e02f8d43064e373c6f78af3888636ac2838af29c23110c7088daa9b77002c9854d5da40a378a6a1c05f1b9e350c90290d080bf110c6d5805f1aba361c6cc8d3f065236426ccc03d0a2a2e7a6aec31d1b2127ee4fd836113f9017e9e58d5d04b650049bc942706420cac1af803d104208941ad8d991036087c02f8dbaa84f0d7c9e59379007a500441082251aba096c1ad8d991036087c6f7831d1b96017e09e931507660ad400f843d00bd4de61af8821044a357412d835b279636649bc94271a3e33fc1418a8b95160d845475427865a0cac6a15379844a4f2c1af88211aba096c1ad9378a8030d7c41082251aba096c1ad93cb02ee4de632990be9abb4f2ca00832d0656350c9bc8d5ca813002c13d5401a79635bc9bc94011aa14f2e868832d06524f2cb288deea797434419693cb28030ca46f753cba1a20c7c19485f704b60d7c2218dab0a0e4f2c6dd93f1888636ac28385f7104208941ad88251036087c3849683062e0c5400783b304b2095c15b91e127c30a7c21f8992a7971d343848dbaa78f14246b14e118a0e38428f9c32723e501ae144802500ee151c0354cff9bc633fc6a84b438b1215c45a153798bda0a4c8344cff833a347a309c613005a009c67f46139a8a009468744578c26115a906d2051a59384e016920c9b83169c2d28dc128b6384a9b1c4370c3d46a61c194089c231e7c8d64dc58de61bdc37c91a91b8937ae3d483969a6b24dc86681329a6314ec13a406b809201aa27fc18126fd) (q (ReplayFast.packedGroup 6 0x4bec3b785d6947728fc4fc836b14750b162e882c4a273577c67151258856187a395c23b0e55442611d89fca2071ccc28c50f58a6a276422850dba3c22472799c4f70bf53a7e0a1919c9d3756cc7994e999d323a7c2378e9a8ee31dc43b685d6a1af07142b3452f8a5e4792868c66b029d432e3c9879d029d4296a3282faa10719942eb50638296368a826cac50a92322a825c391207f1e5c3d3814e9f975c842e291529e8754fc17f4f3d96c20f1465b4f39902a209c3744f2da2720eca793c6a10f6e175a78dd1570f55098e3c085dd04c53b8e30f907a9dbb240443786a09c674d8c83d4e2d93ba0432715c77510dd38a695491f89c4f1144294853c9c3b112c0904e198de23baa527ca4f06d6298a70bc0a9288510061ff84012095384648e938a9c13170c13e4e078a7652fa702c25b04de12fc1a889010bad37fe2cf85a3238e54926fec5350a5237de454859a9bb337648204df584b609bc08f90510c1537be42187f49b9317cc6e44de9842607da6f2c817101a1eaa298c1f103d6047a1a9c53106a60642288c511223a16626b7c0f307de032c0dd933b0976432c68d86a31add378e29491e49bb717bcab14dab8d2221144ca87e51b550c4618885d69bb3414c236904c9ba7455c1144dd18fd6184a6e7cb911b9712a42594dc9ae6e1a726e2c6130bad370e0078d4a9a1b01243018d0c9b8340fc1d94db9861209fa6d7c78301a936ae18485d68a9b17bc3504523827a007a290c7d30fb23eda102c9351262247c49385210a462014102854c9b4f369c6d589f902b627da6d5c15502ae28326d3c9ff1482054c50942bd86160af400f46b38d664c626cec6a30a653656054811e9b2307142b24d8ba38e15826c3c1d70fb22d226b7c1410321359e2e582c6995333241b58ca88b7f20742b344c18b7e195c260853f08d535861ff84031f95352e25f83169a8f471c2b34d45a0e21b6ca2d4d418386007a69fc1c3037e007a69bc5a7269134b698b93229a570f4463c4d29908e193c9014d1fa9524494b354d1da5c6572a15dc2bb03864b048784d1b80ba016408f4d198bba4f6a68bc2d728f5344e27e945c9a1f1bdc9674d0b8512151a683c5dd21ad34161d4811e99ff179490845bb864e16ea496c4ef125a45b42e94cfd803205ca67cc515213d33d6018897898ff31fc67a8f3d09d23c9a67ac4dd09be3cb263fcf391e8531ee3de87f698d3029c08f4c2d88ce11943358564891f04642474beb823e463c4bc405b838e0ecc1d886f126b24a7a01ac03500b52d5601a8bea95e700d49884619806a186230ac0350c29265601a8994934300d44d04ac1806a5a3a4bcc035289d259e01a953a920300d4ba0455b806a156a43fc0352e9921be01a974e8f4b00d43d2484f806a5602415c0352df1209601a96c2904300d4b6a481b806a53aa409c0351a151e0e01a95848e6700d4b464613806a5a1a305c035214917fe01a96948b5300d46b345a7806a346a2d2c0351ac1144601a8e06897f00d48c844bb806a4d12247c03521b5050e01a8142891b00d46164443806a31a219fc03523490cf601a8978861300d48d3422b806a3b8a114c0352105089601a9108835f00d4831415f806a43d20a7c0351055047e01a822a80d700d40f3944e80bf17740af8732809b1434a5f4035897601ac02f84431b56113402687770a7600d470e8edd28be51e4713814f1a9500d6026877700d6113c6d78035089a12ec08f8e2715e659446ec8285230e253c86888f109ca382208fc04d0eee01ac22784bb00be1bdcb0e90d0809b12ec035844f1b5e177c21f844d1c0a33e4032805f088636ac2d3949d1a9600b408f853d09b6141c27984131c4e387447488f311de1bdc098884d121e21f44aa84bf2d9e059469496210a3e06bc11781a510fe249c42c9275009a123449d421f8c16224a10bc515035707cc0b8414f9b8a587208fc05f088636ac5aa8e1d1dba51e47138d5d1b85039e38083088123171c32a406b80d6039c22184f31b5501ae0a7806b1bb6110c6d585a500be02440a7806b1bc6039c26d86f70a0a37442f285090c26174c47789550e6a1f2c4808d4080d706ac10f84431b56039c2828217023e136c04882251b5e4344144806b152a21a43c088f312fa37fa112c44b0122039c26d84431b5614142798509043e017c6a58e271c3a3c6c6fa421f81ce110c6d58509042e067469f42178122347c10b8daf1a5a1e040488d1f01ce136c2218dab0a0a13cc3098d190dee213a10bc44b1a2d06ae29d80e682bf43844b3411f81ce14ec2218dab01ce13cc28284db0122053c02f8225104209d48c0835b052636bc86887811a3e37fc71681312185039e0738d2d0bda00f412b85a70ca614f2073c05f088608a410b85a902be18842f691ad0896193432982570072047c0738c7b14821f3c64240e78122053c0738cff0b4e16940af85ed235a194c12b800f09a6112c2238e451c8638740ce84e31a89039e2d385a502be17b48d6865304ae003c269844b01ce38720afc091029e0cf2073c05f0b4e169455f8ac3096e2b02048c0911c2236ba048c4431b56141c0a7862121a202442218dab01ce351c6e840e7829e18848688091043e110c6d58edd01ce52fc6fb40e782be0a1c31090d1033a4dcc012807710c243746df833310ca21e412d805f088636ac2d385a50262) (ReplayFast.packedGroup 6 0x48291accd507b62d6a8edc43f0241351e2b486331a8d47566128c5f18e6078463651a586fe334a832c37906ee2bda815cc6d25ce3092811d033203a11e4818464f856a0ed214bc64f0d2a0a5a742c46f20550c4618883b29c77051408f4ba7974e2a425e1cdb308fa348a5decbad17862ef40f08b8a9bc30e041b48ad09a4f37846c9847d1a4d38e60df92c09b87370c12b4e11908e1eaa6c5c441216134363fd8d05a20a166a62cd1c70e292ea6ae0827486230adc18883b0970b0b7408d48ab9156317a5c0c82720452de683f906508e23ba24f2c9e518b1181663c860518e52dde55d921718a52c0e3998d8a8f430b5c8bd96828f1316143c446418c821e848df4aa7954e38e42378e3a954f11f42388e8492c72ea48d291d518fd21b6a8c859e906b1a8c29480628f1320cc91a95388f0f20cc43685b08c7316142bf8cd48c6b0f3c5c241a58c72053a08dc11b28fe06941cad521154e556460641a589620e547cd41a18d222114843907b25f5046e32683950342046a0bcc64f02f20a5c0d295b2852f211479c829682f3211437781790dd50a5e9c286351c220cf48f041a584b609bc42286910d1636ac78d41a1908a12c486386ef02f31ae48b0411b82f2476caaa947f0236068454e82652c4d068608d817923b603cc92a83952aaa51fc0d08621052e09945bd8a87170a2e0c581858504865d44a518b790eb2069214bc1790342476c14b81792aaa51fc2588651260e2c0a0d2cd05170106860bc90c72e6e1a842f990c682f305e4310811b2aaa51fc3288b7b150e2e145c1878916e905e625886eb02f2021ca6141798dd605e40d081211bbe4c0a0d0c6eb02f2377c93f417989620e54aa3811b2aaa51fc5bd8a87170a2e0c41a947f072a55545bd838504725c7c36581031e920fe47d088df110225bc0bc835b03422dda0bcc17912c655420d0c385047205fc3c381a503421c7c686411b8c9a12c4ae341138236044c08f55c7872a1baca688010ab674ba414f549d908a096c137949ca2db45b40a7550b9656542aa9ec8470c690e561ca86512a7955765f6955d17bd54f66f5839589620e52595cb2b2a7a303a1cac6eb29860e54043839706be5554a3f838d1ab3101c5bd4395810e0e54a3f9555150e2ddc0bf806506be51fcaaa853b16fe4d7444089351ab1568642287f8ab33166cb0855858e0e052aac0c6bd2c5d55e60548464aaef346c13d556f818a032c00f556d8b0a303aab5c59f12fd55a68db8120aaab0a0425895690c865552ab4c4b10502431cab1c5f32aa955861ba838304e955761ea8b1c983f0e04203483b8b0a2aa241ac83b106a307a595c3cf079a2caa821c4ef09ce410aa85cbdf17da542c58e45578aae166213cc25b04f20c261378308a8ff0b24a46947f0be612c4aaa554f838a158a2dfc21d0b7d552e10c80ad20a154eea5e8b3d07a62d2258ac56f0b0e2c52a98c3c5167954b606280cb2a2d2cee1dc83d11675549e1d981bf1a960ebaa92c7c70acd545e1f69051003e047c0a2835caa23007ca21807aa9ff0064a214011908e5c7c00885ef0f552e9e5d9836b174d33ce2c3857f16212f2e41d8cb4978f2f4c54b8bbb178e2f2c1c28cf2972f2e4c5cb8b8703c22e6a1bec90929fe0dd41be8ae8a9ff53fc13a51258ede44922b3c5670ad213cc8ce5509991a2e5aa7fc38707062aeaa7ad6412061408e811801f028634eaa76c3eb023d51fe258947f0dd553ae8f087f496132c64584836d161934360128d0ca8134e9c3d552d18a161d2a686c2871a19094e12982510b8650223a3c5c30b9a1d1a749c02525a13a3673e8e9309c63a32a3fc2c9291a454ca3f54e9870e0e045b150af97fe5a727b0c04b00923d82768d0af1da1537eb028bbaa15f11dc85754db84a609442e2800d08cd34161f68d04a9af2a245478379152934160c78d052215534e7d98e57050e3d2a8c4cea71f460b447c9509da13a58648c4548da91a4f24abb549d84da5272a65cd71059a36caa62ceb705a23fd2a61d3c9024134ae6b4911887bb0f7469554bd87960f5c1ec8b64a93b1a2c348907b2491524e422869123550b3e7b38eab059e3f12a48c5df0bb63f12a47d0e522b152360439632a9173a94b838f8ea8fb0454a3e54858ee20d62994c5e70d4143ee99490faa9071dc41ae51038c26440aa3fc4b12ab91316262859e8f831f143e08646a2a717b48a9478b906e1e2aa3ec10f02be01f20add52d14ee056c55554798bda4baaa2fc9010d39440601b9100a88f205ca2354558b1257728f6d1ed0f561da413f544f82861362a23c6710ee1509e0a08d4aa8431f1ca6f5401908a1ba29f8c5ef132a1d3a9edc61f0bad1a6e2f793f90d354f663c180d8a797184c99653798e66467299ed33d1a9522ee42388baa6e70854113811c9efb20347be536b801a171412c5363aa2a5ce457a5349a5d6171ca5853458c2645d2826d04d04e909de68d827683934b043c181c8a67b0d441a4829ea62f0c243055311985a25fa985c03d2b214b7627a94bea5830464088811e9a83541c26849a993523502924c771029d48369068450a423168c2cf84f3253d483629c95b4a3e7210c2ff4e0984a2094c0058e08a37b5084aa451ad8d7a0fbc4239157029d469e2758c7ea34b31fc2778ba8a323052c00f4a4d94ba27fc1b58a4ca30f19843e085d6a2db)))) (q (q (ReplayFast.packedGroup 6 0x31fe0a283b2974f050418c4acdad7e2a1e5668a8696f353d480e4b518a0e168a42ec59f289e146223ac85d246a31ba139c7691dbe09ca1e4c47516a233541e48cb296ab33842b88cd888eb2d441ea83bb197d04565bc811508e92cc66648c4319b64b2c65c4af3a45e3012544c6ad0d562cc2461d08f1efe41fc251900884e709cc114489980325b5408f481b8fd61f94924416f8d8e56d208ac47b1dc1022610c96b880ff12948f240559132564c81f402f889e00ba029c1c50ad100be224805300fe31fca2c802f00aa4e649cd4055821e045481b402f805e31fc0299459021e045403f8117223e14ec9cc90891512206c0a19119174e3e6a017cc7f071e1da40299459021e045403f8055005e447c063951680a7113463f853b28b200bc8d7805302de36845aa405398fe14e429d844928b200bc0448053235e015403288c313e64e6492d85c7062e467488c8ba72d4a2bca461c44d18fe14e429d844900aa230a579cc8118de3f5455f48c3a8b200bc04493df28b200bc0448053071e0fb48d78af3118606ec94b96812c214e4e6c98d3d1b6e24b46c248c38ed20d74b00925a85fb3eb47f28f871eda4bb47f1405598fe516401780550112043c08a8117223e4224224853b087e230c40d939305fa4d0416d86f12611230ea2c802f00aa022408a810f272a422406380cf022e230c16b82fc91870d2c461943f2b3131fe2248c7ea88f0fb40a0931aa40f207ca23514d8b86481a63fc44d29ae31fc1c98f9aa15f5b8429e4cf58632556c4094c7f98fe0fb41989459229a01fc08a810f019e33d41cb94d71f423e5477d85df005a3e4c8448143028258647ce8f8108260c8c85754738a6a51ca907cefd1f6e0c9c7c151559e060cbc7f2514da8b200bc044805522aa41448d78397229a0d548a78319102e4f7ca2c8d25268531fe1cb8c7f28b2045ca6b8f9aa06f057cab78cf49e7b00b49074e3b8d4610fc2994141828238ea593cb271e7a40da85ad45f0d3d2d5601781e703da2d52836c23d07ed40ce61696109d873bf47d38fb7125a3e0a63fd03328b1258e0af817289db258c63f84ed20d92a369f68b949513208c40a87aa874b0e9453949efa16a27bcb3d846d1d850e965448a8d074a2a5a74dc37b2e853a6674c8e9b08ee11f4792427384e6264ab6ac35d0386521ab67d0d108c55b262d192bead87101c5ca4f059dfe137478256bf97be2a6c1c08b74ad6b0f54b0256b3a1721c24a76c145028253b418a5459889a5162b58d0d108d15a9677d8fa5064e3e0295fd6a51d564afc7e056a5ad4a11e423d8eb8ad4b3fc423e8eb4a5ef1bc442a4acd86f60dd454f4855a5ee21521b1c37b06ea0d8c566545988925162682cd050b455a8e42187aaa8b351645c256a18e121d3a868c66721a15a5eb4b9634ad3b0c3c1ae5699a45e31ba335c6670cd640fab4bc55122315a562a884d2abd757ac016802b1d2952663d1905da7f240f276dc535162511d676d847520b92a1ea4c8a86ad1f5bf481e54d786fa535ca06d40d2ab30e14aac540da81a2ee2b46d1f3071d5a2639f8228ad0f19b433490caad0b1fc434d546d87da1da4480479d8f3a51b2b3fceb11fa211dc7f1567d96b24b9c597567ba16a3b02b3bc6971e3559c64218f1aacab210c3fb524987da4922b20c6a5115d58beb97962ea5ef590497b8eb8aca71bc416f564188de59023e1d58908ce11943e190ca97ff2ffc2dd56519c320b7ab27c44d1709591eb89814eac8311dc755563f8b2a07eaae7c2b32b9d37866f082deac673c0c2768fe49bc33784707562fa87a5aec70754899f6e3bf42778fa6a21f443c8f74de1ad765222048c5cd01212e9e5d38de1193e0dbc57056279f4a3bec2778f94ac431e443cd8901207958667ca8efb09ca3e725a8cb5116da0ef45ad560b842a07d2afdd5df1f5957ce57684a6abdb3b7c17f55eb9d5600a477f55df9d623c0c0e995dc81f703ec87b545f8bde1faca2f55dd9f7a3e1c7f2892d1e0557662d19634aba3170cb5242fda72a01549c980f305f9573e13985d6ab8f1dc48a7490b8ba2242a8d7c00f235d5706a6e861d13b155561a284bf23f552f67e38fdb08e23aeaa5ac5df296a104aa36c79312021cea7cccf991d4e11c47ca465d8cba35321a9c05d06a5372608d8dc8891f04442474e9389ce3a4a976c32525d926462728990a84f08e4aaa4b3b8d0651b258fcb3b163d2caea5e8b2a96770f2c59d42238446509a68cc02d1a3124b6016892ca3a717148e9512985ae44a27e5c2d71f950aee07b82ba80f71efc03d5585810a020400f430984b60c22130c24704c14da641b9368aaab1ab4b804b2590722c926bec7231af9490641b9240aa8f2424b994895850e2252a8cd4432be92bce0f881eb15e547ee3499143210a187a8d4c101023d40ce01791fb011140a68149032862306fc1884371a352327c1b88cd2a083415482084ef1e41528e80e8f1909de40d2a46c7092b094c960d69324a8ff0dd41bd8aeaa60f11e47ef51a7a0a20d62240c4812bf616c2836c4e1234e41b292acc2d26112e167588fbd096311f47f142efa296241c17792e70542114c338411b89622e1408d80cd291a190c12b50c7870a2c325c2cb85218d12c62588b852c7e04825c2cb8524a94c0e0e98b3ca5f72dbc7cf527f87060e04559525582361a4ca4684b124b6) (q (ReplayFast.packedGroup 6 0x3d5c887897caeff3aa47d3847b1f61216e42d8dbeaefb518c8bf813906b95dee13f838d04f55de62f9803d02e205ccb60813f2e861662bbbce3d1cb2394c4968e68abef57dca41479d968e242c3ce9174a7734ee46c75483a7f2520c1c8506385f2086c1109062aeeb478cbb9c21b042607d2b4ec39707220934147899b93365a72a47c16902d6523aaffc2fb131a0be440f88191b4604f4aff57719b4643c2bb4ccfd02e6414409e835cad3b263417c82212d3a368abb3d17b26595cc61a383490756163c08f53b987d622aa56ec80f28ed2796b9883b7079e2b72455c8ab2772122c4f248ab891622ac9dc57658d5a251224ec49d08a1360e2038b611512582207ecd8311d103e607c80fcaec356a4ba7575f861a472ab85c73d09665c2c9dd482b828220aa66bccd709fe2b92ba7d5af080e58243568c2518660f0459749eb901e27aa813d027256153fe268919d29fe541a812c30923bd15662ac9024a3ef47dcad786ad2e9d5d76917960918e947d62e985e523e95d5e0f781e9023d5d3eba6974f079a0f046594cfd801a33f2ba8d73326c15d163f4870f2e895d3e5b58b5b047a479aba6ca5d14260eec52a574b884a14f2ba4d2e307915d0e5a393cf195551662d29182a42f2afc68f8c6ea20f242c29c91a08e231c449a14b77880e2dda745c6971d1541ae573921719450eae08f83ab174d417e828835c9dc714a4a2c4e8b8fee20647714e8393b6007a2bac575003539de00a942e9cd71ccc8d04e519d1639ac73b8e5109463a0a7bcd0071ef241ac251905e9907441c6a74571991215c46415665acca33541db8cbeae83161c59f573b8ada16046494cc1876e3302b9ccab915920ef455d50cfa5c6572c1d783ad0e1e433a9b4c62926d15cde3de8ac0ae6b101c6374bb3880e2ecab99d5cb25c641c2357c23f2269157635686ae828f051c2ae56c587d25b12b93c0bb020d4a5e94b83152ab62b0294bc3b32a4e086caad9296ae172bb440d50efa1de082ab83c73d0fca18548ef54ed902e207c411916ca7a353b418b4d1d9a3a4f42b82cc27167e32143038a40abe318542eb438387062a12609cc1318060ef45fc554ba21614d48574abd84ea2af41c28c6caa573094621837f155936be0f68daea87f07c40f58966a58b2e4c58383bb172932ae8e3856886cf0d9c791837906c232aa1b3cf23193e0d9c66952a197ae4a8460151998092180c8cc5005847e4b12230c4610ee134b663c8b3d18da34b46124f2384ea31bc1b68c549e233c8c19683211e213c8e791831f2009110e221943f206d390601680271c8152d683d87f498d3160c91740a3814631a281bc443206d204e09e88129d271e042ee8e9295ef2bdc5708379157d27ee4fd8a3a96eb3e54753847b1f3d2dce2258b848ab714ac2ad489596e622544238b750afa1da43d58709296a54ac008843723f554ae44a8b7316ea15f442387690f561c242fb91c2a96b0a7c42387692a552dd65b9829f112a211c3bb86cb2a962dd434986950d1a3c6c1b18d891f423e5472a8f49004e180ca5a84db27e23e6a5bacb73053e225442386e91d9a0d8cb148b74aa972dcc14f927b16e60a7c44a8847270a54ae97e87aaa04b126408f4b75a04a5b0c2c28b750a765b5a766c6b70d72436a5bac407174a54ac54746359d9a2dd431a8b7aa4270f4c90954f3880e303a79cd6bb0b312dce32688948fa73edc7da87d31f61225644a8b730ca2535c44a4b73853e535a44acf392e0a57c47cd84ab112a1a54b14829f02363e5475382d9212e11c4aa54895ae0a57c47cd84ab086e58a414f811b0d963e5472a8f491f423a9c7cb85df004653cc44a82e108e202f45b955f1ae0a0a7caf857059e721b8c7cd562f9d4e3d8c1658f92abe346dc79c40ab815658ba79cd2272be20a7c37584ab270a3ce4b14811b2252425c78b84530142119c19e954aae0307cc94855f188963e6a50bca172be22842b6dc5850f0d5ae62038a28ac030294234554ba04a4c4c4198a1d17121acc5d8503b8442552a812c40717753b36b6d8bbb07962e825c1d02518f12df6b008b7d08f611f481d4b7d9d9a11e47644b7397062dcc50c96b916f95bf60fd94710ff55be659080bb1451596e9a192e32cb555e68ca92e32af15ba629e82112b894e662e382589e1f0c941978f0ea04b2bac1bf8ce2a0370cbc9cc4e85a04a406c23c8e84a05b205c30f403582d2079c01a801ea04b409481d846d20595b9e2638d4eadb70f641e98b94adaf48bc5d956d5972a2eac1e18bbaad7f08fc11a89f6ad7320e43594fd59faa2bac1e38ad8a333466431656b78e7a1d142eb567b81a203248a7501ba04211cc80d566d8f06034ab00d025204211fc76055998afa0d8aa7ac4791f3d516639984d0a89f184cb5b40fb8d7a03eaa1fc2b70bad4e76828939b81420ae43384369807248a21b1c36306d24e729ccc7d5219140a6814901ca72b030405e8a12a59711b47ec529782820c5a91ac4391b9546be14494c4a23f1dc41ad507f818202f450443018d8e03fc1805037a5be175a7eac3d307722b7274dc77106ad38fe7e28fa705a23aaa39bc02700e51cc6013802d1c7d16de39b85b70e612ade3418fa2951712b4b36436f8832149a1b4ce9b15150d8e1b1836f15760da455b436f87020dbc629489d95da2272770c6ad2c11320663c868118e9) (ReplayFast.packedGroup 6 0x2c0eb818b02af4b12cc7cd4475915611d48678e449e233c44acf57a3862e0c4418a45a9807a16a2bd0cf931f4a0c947c0579f97823c7abced79b0ce62814a6b95e72abe5c0eb818f0d06523edab81c32b065a3bf2aafc275209a20dca5397032a3b54ac1c28aaaa94f2cf41c28a78a09b31d41c28ac496073e4c7d2832f1df5286e7c98fa51d4e3bec7ca84ef294d147e13a88391436547449a9369123e41346458ac52706147c03892b49307201c4c140ad837202b22dfc5cd0b7e2c0aa13c3ed0692240262bc5a30b323474a1b4c29a686557a561cc8f18e6315c561942718515e6eb4e8e0701f95e4e1438ef2ad3b03f4223969cac6758cc7ef571988ea3eb2b4ed69d072d5b3622080fcad3b43dcbc980fd0be20d7cb4e828f0722010416e82d905325c64b66869920761414220843503f65e5cbccc8ab1f595e5e96f90f9041e086c0e1834900c6545abb0d0a7003d5c662f886730d1e45543b88505088210d4aab861f23be204cbb08fac935326a4b8c569d81fa17c4b4e4c65886a187a5a0cc65168231c200dcc5f18e6314c00d8c70a1ef52fc07e500384ce400a6e5c26721ed10ce2198dcaaf2b27aca1144a39f223fb47bb84a31fb55e4eb4f80fca85f003ca1285cd285d5e4662292e71995358e0188d63275204f438a55ef8722261caf7853c894f03e4253578f87d60c4a0e2c1c519555e3604295852f170ac482a5783af062d12bc4c9930451208641081f481fb03f4bc3c299005d473e8ec91ce810f021c01757078fd65c1a71cc3eb1c715e166c188aaaf072cb459e8a79284e2ce2947c98d251e4152bc0d1212a2d00d60f68034aeff5ccca8d4813861a204a6f5c391215e3a0a07ed77f1bd603f2bbfc29b01f9540e16c92e29437286c52293692a062832bbcc57f2e8141566d182f8a0070bcc87b4f219ea63f841438e5e9d173a2c7909055064e400aa81c2350b652ae6628950315715d7e34791df2d6e1c1c38196249a6b34d42d55751801a095ab9ac3ed071d5c2e7548fa708e23eaa26fcfbf1f8e137c7e0407f80fe1142b7ad23b287a428ab30d65d09c25982b4ec2d92d39523e954948f23f1590613482f31ba503f616c80fcabbf3b8463a5357880e4d5aaa4d43d264d38a606480d1003d03f616e80fc9bff086c107853510b9360e01b9549298204ec1d64913a77614ecb7a479daa92573409c813b258110061838d8281fb1004954879d01fa5de471485a30be64f3c373479d8802048421b92a901fa17cc9b9867306be1e7471496c1029a41a44898f130ad61fa4a298987207e1a946ff506b984e0edc61a4dff880e52dc835479d88024aa48ca867306be37fc3ce54538a7a3a0cba88390a6af2aec27f8c7096170edc5854dffab5e56a4bb096412c111e7607e81711d523e9c77e847b23a22f02217cc6f19660f045ad40fd88024dcc07e879d080203f409084f70a0e12b481386e681fb03f420092a9081217cc5a38699279e4b7c6ff88ab2efd03f620092a908120484a199195085e1a3c2f9867306be14ec9dd84370ee25a741cb828f06ba41c46b0976101f910be20092a9081217cca1985091226518c4f5835d2775100620085ef085e1e8c99c970aa3ef4fb463751a9a7ce11421a5cd1b069646a2860cdff0dcd402e01e89132bfd3cde14790c09e2700f45cf4e8b9d163c4c197900a9d170c8c1928f36930f0e34741455d88ea22ac86784ec880310bc1af898708025ccc2ae40fd81fa3ea268cc5990dcd157688c86732e6a335c88c84b32476101c52e8cd10aba30fa07ed5eb1f6e3bf47548fb31cae3d947d38faf1a32012c07e4e7b83f60c1cb1a84751d8510062f984011cf64f3cafa4e7b8802261c21787cb2e161ddcaef865c8803261c2f98401168e1a649e795e121f24c9c10d97731bfe22ac1838ec2880312cc91d8437130e17cc217867306be1f2c34791cb23ee15ac3f487ef2e161ddc3cb853908020a3c1c68e8b0cba5d84b1f84d300324d5c6b4822d042a412c352975d28a60cbca5e465da41e3edc77e91bb1f4d10068e584b3247612241af838f04ae4924005800f15da125c73d871509a61654bb084010cb95c2e1cb9705851e3a0a8fbc1fb060e58d4b8291f71d85261e2f9842f02e233f401e891302e6005409e813f1d061e9c3cb85391d161144b858b470d324f3caf08431130e2402b85cd6b1d8a57d2a11d1df20f61c52745c4b3086e3a2c34c93cf2bc22404952c227264d3a2e74587e90e2a477c57689929d074a9429e465d9f6e3ecc72b8f651f063d2c7d48fab0bba3d8412486f90c0619725ffcfb71dfa3ecc7d38f830bba2ffc2094813a846417a217c42f0be61a649e795e10cc23a0c40997732bea4c9e99384b290274ee481f88490722053c1a483af10253a0e28486e6902722acbc1442f8d2e1a3c21787eb2e164eec22883ed2e0d10be34b881322aa5e04bc1835f0ce65d848ca81c3239656a429d93bb072e09341478e8308a25d7c18591df085e007a741c35f09665d3c8e5919506160d1c0e18e82af07136c7d98e571f4e25f429d93bb11d20e5c19890dd051e36fc7a557818a765a728aac59703f5335e8aa8fac902714ec34b89130a1227acaab84f9029a0d7c1c883ed2efa316c85b8d6b06ba204c4168cd7221f3f7cb1b8eb099af136c2598437091214d42038cd70ade3fbc7318fc11f9a))) (q (ReplayFast.packedGroup 6 0x2b2a05d621281540ee81d97a7204d409639e87e50fd640922b8d73b0ae154960b8855c99d315bc2c28ce8a20f14ec88393271a9e3b12527ca4f1405326e4f283c3079e0d9464d49e9947e29244f48a3ca9d71a3c3f796769b57322463189e918dd1e863d0947a9a6f1a2c6d54ca99a6e388a64ecc9d195101ae10e806a934f0a144d351cfa7be473aa06c6f12cb54bb6378957892132424a064179852e05e28fbc2cd25d930068fb8c00a74b1984ba246698b265b9a17ac66905e94c8641e9320a67b203c99e4d47a38e351a41ac00b1069370e121952c839304640e44d6f818a35ba6a6c3ff1a991f1e9d28dc280230044375405b8f8e016a035c20f00d5490e05092428fbb0f3c3ee499787fe265aa49c84329d53ba60e395249187524c37542cba0a63ba47bf82cb1185542e35386a9112553de2f394f18c7e175aa63ccc7081e334281dd03b223d329621f8ca50c3d32761c28c9c894f10a4253449f893e16ca74bc7711435076678a81d903ae3a5aa39d18f03f10efe1eb8b1f077e2d328d4d50b235254ea926c00d298d06e667e81b92b8947de1e583bf07b232ea63fc16b02d2007a18bc31718fe0c528d4c3dd2a153c5678a901303aa3afa7a1d4f718153c8e09c853297cb22ac7c94711827a1c425c1d48522160864b74471181061c441894b29a3520a7a516cb032ef23ec250dd03b06b1261e81381148aeb02ec516451f880e2a7a16ac51f28ae147c16a927a893f08ecb5f4355862e0c540a2919485ab147c5c180d711ea15d424f82d523020e4450d42d58ce6147c5c188f50aea127c16a85f304b2003cae8869f20f65114a9f84592b52261c1aa835f051e0beca114987ae660c6461484ec893f15d428f85f30d3a096400794451706116424f918107220c5cacf90f916522fec58f87272f3d127e12285f30d3a198c47a80d708b21a7c581828f130e127c37345758a3e17cc34e866311ea2e0c06b857523020e447cc45758a3e17cc7918b832b521a74a22953f0ce615d487c835506be0a3c852942286ab56a43398be504ca0d541108f428aeb3c8c28f85f30d3e0964007944511ea2e0c22c831925c6465410d95a90d3e19cc29a945b0a3215d47a18be49e47147c2f9869d0cc6096400794452a7e2e0c22c867323ee46041c883172b3e43e47fe84b32b523c8c07f974ea3ef2e0c28f85f30d3e56a434e8259001e511447a84590ce62c0c1af828f131a47dc87c974f241d47de18c942725c61fbca394f23a64e335a5f3cb1f18be54c45ef42d5967e2f8c5208c8518de4e54118883f07a20b525f2d55f284515d62b583ed2b5219cc1a8826510de557c352975c893f0d241a383ed0b361fbc43794270aea5ccc9718319174e00640a288a9093e119a5eed72d24d915d61f682f529e22e9a17ac2f52a65006e2ba801b0afe2fec79191f680372f7400d840704ea0db49268c5097bb3c8cb4c4b83a7922e0a5edc57f2bf92e0e28f9457170515d65ee8be517c62f9c2ba8bdaaa3b2a6c68f8bdea9db09948464b838396147c22c869f03f658fc2cb85f304b223d4a22800f18b62dde26b831913a744645fd8ec2934f1e04683476d8b9a1db4aa9451faf36147a30bc9d31f5907de28281f68a3f147c16c86170be61a6433093432bc24f3c16e890b0ce6269ca588b7729da09d45c1951d292a3e62a76d5e7215653b42198ffcabcf5254a76d7a12e160caca5e49a792162d1c33981fb2ee615ac8f18b0329da269a115c25b04de08aaa8ecf931f4a3e7c3eb951cabbf346c13e551dabbe31e24d3d22f2ea630944d38a3ea1ab547413a4b8384ea43542c28b832bbf347c56454ed940a09d482690d50ad616140fd8c2f015e1632a2ed70911d1508e20395df1849269e35689a6a1ab09d4502904d047e48fc4d38781100e1ab4b6d8c2e8c2f5e6c30b8b7785b248ecbd28afba9ae579c8c04ac3887a0a7a37dc80f29d9185e28f82dd0c2e52fcb4f91548c2f147c16c82dd16ee093457d827518b61a5c347867321aa1bec0b99217027a04e42bf8617290a46047cf46fb98b6142456189eb216e2dd498a8a0506b608fc12d86faa1ab09d48aa853d242e446429496ff2302589a57dc51f16ee093416c82dd0d2e1a3c3398b0315f605cc09e8139290a4604bd04afb98b61f2c26d850909f205a485b8d6b16ea42fc5029485047e0c6437990d528462bec2b7837719b5508e75a8fc11fe602dc8fa50d586f20dfca958ee115cd2dde16e869704ae51a4006963f1d8a535c7cc4617829a15ac3f787e90b2a185c8c08b768c2f1a5c3478771221649241ab945d0c2e508a561c14d0a1213e44f590b71ad60d648c08ac30ade2dda37dc2751072281482690d50df6347c6125783847e28fa86acac51dc22aaa28fc6732f36435416e917728d22c0ca6b976b143614d428f576ba9ae5b0a981c5872ed54356bcd97832bce4c0c1228b03049a0b6416e824f07da36ec8f8969f298245fc4bc90d52636006409d810104da263c1d691c92f2a22ac762970aaf4f1dc42eb8aed0c7e09b4213861eaf3b461c1d9555faabe2812981d79b2f06093c16e824d2f4e5e747c98ea71df6101c98157a7a98245fc09c94850cc647c4b4f86e6af075e6c33982dd05b20934bd39783160619ccbc1918129825e82bc1d1812f063a9c2c380bb2f5348bc51f57a7a47612ccb81d1811f35) (q (ReplayFast.packedGroup 6 0x1582494c1f527711586010874b0a7600842f7932d0ac219444948f7d22de29a414795f704325d8c8988b6e94d317bc2a1828f2bee0864bb183b111563ec2494c0210dca1b7c3d18928945b29bc51c8df114d124a69e583ed277521b62b78cdc8e8f16142b78c9283c332ec6228ccb03c23372349c53b072d158601087a3072d10b62c28587163510ae3a393d7195502b6285845080430084056869505a90b6e2b28d910ac202a46b68466859724c449384072e7902b60568021072e535c7cd802105960b6c05694d7072e1a4c22082dd1f2622ac16c825725c600342cf8ec513dd0b6e056842b00420b2c16d82dd29ae0e5c21685050a1a07ea216c02f0a6a22545bc8bf50a12164ca1e95c108590b6e16e82da8ed705a411542db88820b2c25580ad0856008416d946903f50b6ea6b83970b264ac47cc40ad8ed60b2c32880ad089a3df4224892905b657948e7809d10da0ecc4558dd892531dac056844d12521134224910e925f529c13a49298b3e0b6497197988ed702b414c876b059602b422682dd0ca25c7c01080891f3656fc8c0476b85961944056844d1efa10fc0428449010210ac346850909f231fc6c880c921561dac262c463022910b6bb98bf50ed64ac2056c0ad088210ac27a8505085a3f7c7d688ab26f62dba216c42b015a141428682dd03f502b621682cb0ca210ac3468693049a0b6405693b9125e0a3c9dd8771098a3df47d688ab25c6204c6ff83b2898b1a4c34687710dca1b7c21b89290c3e47ec2629102925f02b416e82d9049a0b2c215853500421c7c7c988ab25c6167c97d471f8ca20a7c3468693230209b48a18d650e3e11447d691e51156429c94d471f8dca1b7c25592491c0a24bc74b40ad85ba0b6421682cb0ca210ac29a868d0d260084339808903f615ac056835f051e4eec3b8835d12523df422893430832335c38f4991a85627f4532954114cd1c7e13a883913d208fc2d78935123e48bc38f492987da1b9436f84372aa902b616582d9085a0b74bb9923d085607ec2c98651004202b459484ab2562191a3cad00d1d7e11c48074647a3023e62056c2cb0ca20a7c16c842d05ba10ac0fd859309e615ac0e5824d0d1a1a4c01086730ee2348413691b5228608b46b280ad08a6118c255929b105a3e6c2408b0304ea191c781471f95764e0c6384647ac763f7472f8fe50e3e06744c844c58b3e131462c442d885610b416e8509221d11d62c2856f19de4e04676442d859610b4215828f0a12194401086e50dbe10dc1c882dd0d1a1a4c1f687712efa5554494442d85ba0b64215850905961a34349802108ea443c32886e50dbe10b223ad17f28c604ec09c9485075a46045f2442d853e142423a842d0e2111d65c1918116e910b61368e04885711d401083970596194423a8693295e52fc01082d9051e14442288f7d2e3e0b7412686730a7a10ac216852922861c54789839110260c3c00f86470b4613b4b8c464783f602b42cc8cd72d2e15c2288c43728a511d616580210c8e535c017868d0d260b648db94bf04ae41a444a8e1f1f36535c37286df086e14f437d916d0a2211d47c9464785961944010824d05b20b74a5f8795089a10fc148971f23f610fc226853d211a191c26691812b0a28b42d18b78945b07ec0448e1b01591e56165868d0d2600843398895145a5c7c7be84510c3a450c3ca85a32a4a3eb23cad3430a7a14a438a8b9f03f615ac3ca4a2d912a096c13786e50dbe10dc29e86fb22da1efc28885a32a4a28b4971954b16d2315e8c09012945b5bfc64a451183f6022428893a50a651efe0b993a91e45191e67e93a91c750b2e01082d4807f3f9c2718ff2804314ec01082cb0d2a5e6a010d4bf00421efc01f82d9236e07eca92807ba69a3ec2010c6470d26211c326803f005e008437786bb241a002c12b40218c8e1a3434988470c9a00fc165838f07da0cc42b587bf22ae19cc36f84370a224924aaa93a500f6095c01091192cca2ffa2b8c5711b551efe01f94688c8f5e6c165403fa97e0b7401f45718afe1614644403f807e0b2cbcd868d0d26194c423929b071a0b64a57857102ce3df4906801308ce045462b95fa8ae30b2cbcd828f007e194c423932f0dbe10dc8fd857103f64ee425f8e7a8ae31664a1d85a30f7e07d410a903e80f744646d5403f85965e6c3498653108e4cbc01f857105ba01ea2b8d32f108e4a6c329816723563df46b1920d049a4fca03dd79b25361a3467e8467007e10dc126828f02e647ec03d8d1885970b2ca98868f0c8e194c223844b0ae21bcc3bb8b031e063ef4b0e8fe48c675c8cb8045718d2e41a2165c2cb0ae20b64a5f82dd03f6549451642cba8d2441c29c86531bca15c43198cfd02e2242c8d08d4f1d8a093416c82dd02e604f47fe82caa20f05c467e8653123a37942b8863305ba42ac88345718c6615c23cad119160636aa319c6930d1a19348ab8e108ae31664a1d85710c66179cba18b47238e242c69986530a72159c22587950f4a13540078019234e0d8c6eb46338c6615c42d1943b0b32242c6f2891d0a72159ca1b800f09aa47aca9993c92bf554ce99382dd2ee518ce2d1943b0b322d1c48585710c66179c29c8d468c67379429c8633286d15c62f993ce859715c416555319bca53acb2a54dd88a2537444a4b9397262e841de8b94aa5b0c2cbb040adaee6) (ReplayFast.packedGroup 6 0x2d946be8b6297070ee41e98bae96f35154acd4b29846e5b12578cbf7180637b460449ff8fea40b4a5a49b19806304ca1549939c9e395c73491f71ca524a605093089107414c84a9093201247dc7bf476da5ee0b7a34dd39b05720b7a31dc47908de3cc230ace7d1cf211dc71b43018fe20b5208ac76d053224a4180876d0c2a14e41c6853b022a00842f9945704b2003c3e587a30f4e1ddc441863b2aae1fdc57d87bd0cb918ee3d1835f0ad6446466b96988c2b008408a89930bde185429a863a8d1b17bc31d46158042045418089930d361f943f59685072214f41f6873d1362185434649b1804204544c9968506021db4228863f0d192656a7f90268803099498743dd87ba54ea180c9b10bde045401087a30c7626c43d189290fe217bc08a876d00420d7c39e850f07220fb48b883010ce610044ca97a6880307ecad484009363264c3cb8929022a17cc4d8465da2322fec32e49b18042574434e953f0452198c95249958cc61b9a4c9c11505a924a608a854290db161443645bf847208f44ff4161847e442208ac0210eda0454423929b0ca216fc3488993125205824c9c0210eda04542df87970f46194421b86df0d221f2c3bb828f28ae45c4bc4899319f6364c3798db71a7a13bc8fa4929aaf648322dfc1150eda211c328802129a216fc21b89b08b7f008408a876d108e194422886df0be61e5c35086611202163c10a945722e224a216dcb2b235104563b682db0dbe0454422929b0d2200848b88259001a546216dcaf10eda0454422929b0d22194401086ef16522de416d945722e2096400694430fee17ec4ca85bf03f62da46d44b798eda0454a4e83909653045442286910d161fa4924839095f75e3c6a54af18a6a1db408a884525361a44328802104b2002c57886df2b6d2bc63b68115108a1a44328828f05b61a2c92493ba85b7205c40c8e331ef90456010876d0ca20b6c40686e508a22bc4a6885f322e21a8412c8663001e04542cc943b287214a42b34af18eda194416d86e508a2203c0108535277653446ef85f3051e1a8484182590cc6002c00784312d5e086c110835d25be0c6216dc02129a21db432882db136317cc8d542db804253444d884370dbe377c3b685f3051e420caf7839105b637aa567d68b0cc64f8c23349b180421db43289457136129be13a883926ad27a606b80371b5d26c626d86df07220cc4a68932d1bbe19cc1af85f3051e45c435090832bd61984331942705f60ebc5ff86e71802491c2b5827513d248bc4d8935e94a330b42b149938dbe264c8434987920257c2441c459233921ae27484dd1fd9206e9178bde8edb008493d471f9efa1fda370c3cb24c11a36b5396108c7711643a64571a2325a62080c09b020115869f68bde860317bc259944528be0d34180454380421a7a262d3ed1809129e1438f54882338d41438ea085b750841a4911c818700542534085ac3e2b7a040c4e31f7900860108081010a1044a5f80c3004217bc040868f0fca1fac04282db15f610443a687f107de3744363869505ba12cc5bc44118bde409439e82d913190b6e8f09157104908b601b8172844b0b744f74167861209fa042c02112460204061808505ba00843f587e50d1e1fc42f781670ca61d048f0873922ae14e418483fb081632948a394ff130d059e04080c3010a0b74010868f0fe217bc0b394f705261c2474d918108962de20e0cf811f260c8c77d4167810a008404082d905ba0934061816703821a3c22682250fe217bc347874d0e123a6c8c08b78844b1fc42f7873d09ee40ecb8141678fd61f9434785ef053e096c812826f03fa1d340a7870911061f943f5829f06124f9cad5975e818700840408695124603f2042c2dd05b202043478695004217bc90e80c304ae002c00791770fe200bc3f587e50bde059c3a091e10e7218ec1848539233a021440d914709664832042c02f06c642e48e5808482cf535c5ba40c3a2ee03f2040c0210102417429d968e810b58a4b769619175902060108561044a0204328864d0dc21b74a2794bf07de0fb4875844f1129020611285610d1a00842f785432e7e1d2cb7188472536030c86f8cfd0e3e119c0408085089a07142cc82dd0229030e01085ef0d1a08943a5940f0e0a46b42b08543108e4a6c384877703fa5cfc14086cb0e2e0b2416c82dd297e09348bd871f010211340e0816706ae1a9406182db0989030e339856b0b4616640e591b5286e54441168453011615c4528876d0ffe16bc4988933120e255c061931908225e441bb8af08823326c3f140c3949a12045ed8411018621ac4a585b52cbd1db63b687870b5a24c4483979110820ddc1b09319159d29464f48a510f0e1ec43ff931918c1294630b8c6a8ae3404452896190ae129464f2966502ae3c623b6c9e90f0e281c1b28a508e3f1d2c423929b0a720a7c12d91e504de4fc42284543844a158434680210bde1d2ca0788470e0a1c2401791ad0eda09e4a5f8894844b008428585610d1a008427b850f0a76141c29a932d0e0a089438f808505b6150a534d18f2321150e99687030bde150c16c82dd05225d9c0fd835711562dbc62b471f80424cb42b0889505b20b74126825b03f61c7c13789951f350896010853b265a1c14381914d0ac200bc44a825b04de08944ca94dd05b243d22b0c0210f46008490580210f46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4640889051039200546499516821b1b241478281036e277421787fb021a22a447a865c9153277408687fb02060b5ca5f952513a510be0db95510d9200e41478281085e22a447a82590b8a19746bd85308cbb0a041ee865c9153040c06782d70b4252fc97188ab1f4e3bf464184ef1f6d10be0db86c900720a3c140937d2e3a10bc47a82590b8a171cb9089dd232a22a42ca865d17f64464adc84d09153197466b8be68cbb410470f442f851e06dc4ee86c90502033c16b9195297e15acaa889dd06be166c682880f10860e441ae973311521974b4b922f085d19760819697190506de36494bf0cba1fec71981b69c3f040c64141b7807209642e385c51c3e043485981b7037a06ec26b84ed17f611b2719c7fb297e033c16b855d00f5274eb1a8c828cbb1b2432e8e3300724c3496082590b8e52fc08c81110b4616640e580c50d46414474f93d12d76274a719c0cf0b45197636480391cf609642e3811102324c34147937d2e3a1714b909195174e4b043e594bf1c6637243bb865c9cf71b2416b80cf051e166c68292e3108638ca6e4c52d1d3d1b260908441023639ec07e85f30ce61b24a4784db25520a3c140835f02063724ae894452b525e74ba78c829d2f1f5c2908ff89cfb3fc43ea8ff29cf7486c95f86c91cfa0a04147810309b6320ca4783dd1cf6215273ec2df02424d4442a4e7b82421644256846526d6118a73cc5e10bb63fda71bc20b1cb51b2695491f90d9138ce21b95ee9c5721bc2cd852b1151386e868972488c311849034dffa6fa27fa364c121023612b421b8dff1c361e5c3d38e2b1b921a7cae885f312021b22715cd050ff6387e1ee807a9c370a3c08d8e1b08b257442f9908328a5386ea5f828f25ee514a6ffc121095a52fc08d80fd05be1bc46ff87a71a0a25fa6ffc121023652fc07e82df049a50cc14784372b5a3a0c1c8913f2bdd37b69f4862e9bd702449e04de9851e45ca6e8d33b1e7136be22c95d11c5536aea8d93770861359eb5d8d67195535f68cf8d6729692a9e41c883d179d185655386148f1747143c54d7bae4a4c222c7d021208a401c18e8f788abf0a3c16b82f88153125c054855f0b1d35b63f894ea9ac73c24bc98e3c9a9f132c4544d4b9dfa3ebc2728fa69a735b84885446d9f623e9c2368faa9a3354a496a8bec99f70c4c18a8cef801e4e62676d5ad2a2d1b26364822897f302a4233455f8abe11a2591cc0316460eec5fc4ca58b8634e264dc7bb2a0d325683d9654858b581460240a7814e0ea41628ba68df71bec29943558e120d52649c80f102e52043fe49939326399a648d09b192241dc2f090749923176c2ee90789907395c7a5804916573e9c72b96e51f650f7659583dc96a716145a947378e6e009c6bd4c6189ee052a1eec3dd2ab9316619693fe98272fdc1e08b208a2b203c40b87fd0a2a1fd2604d45d12f92eb67688ed690a7179442943bf877e2f9a5a9c58716912cc69178c7494df4224a1949b190324f6a4c8d08902390586120816092273f1c7b38f8523ee3f1223ac221029603e2186cf471eb63d748fb8f4485fb3ec47f98ff11f1647dc7b842db9fc63eb47b682cd05f907868e88b9481f70b6c08a850921ce045434986510dd603ec16d830d27f612ac27c8509022a4eec1a389e9027a4baca3185c51906118c42a40fb822a1a4c328965705b60c3409e84ab09f2142429d8535029a4eec126946301f6320c48980af05ae45449a1811506be27440f0874708ea2792489c2df287a25fa186c69305b6142429d8535061a4eec328814d022a0d7c975828f0b8a595c9c290fb222629bc60085619f623ed41dbc4791f4d0c3621b865105b613e428481152cae4e1438a824f1a764eec126828f2efa187c1ae85d7273a42da16dc53b05b604543758651072d0b6e9dd844b0a7614d41db84ab022a595c9c2830d05b6035ca0c89130ac22114a6a49138d7a244c01c91d68ac3454406b83970ac21464bb18d451661158671180d7015e0fb41af856b03d650fc1a389a303c10b6e186811508964e149dd83ed09560b6c42296cf10a90b6e186811508964e1429d8397277614d41db84ab05b6244c77b90fb28b61464bb9859e85b70d7c2b082db281a215216dcb6f0b3e0b6c9a745618ac207ec2b58c131802315a2b0c8ab16de304a186c1150896595c1db8561061a035c2c99279014232422b0c8451db10c369dd853509560c3408a84ab076e14d422593bb0a762d4c4168c0910aa1bc484e92bf06be22ac2b0856b136226440728bac9813164c0fd4b53a4061ba45a9830dad764b8c185830d0de23ba25a9d567213a491c516cfa71f6a11f4754476d8072095a334c2871fed0ede08a844b2cae46fc08a844b0a7630241cb93852cae0e4421b844d0a6a12ac1af876d019203448288a2d076e1464334945b16630a3c1ae4669837a19a400f8de922410ede2c983b6945b1af448982d705f50ede2b580af05ae4d0c0f0cc1318ae279411d85ad126224dc48390cd03c20f3c1db8a2d1bce30ea0f0c1e1166251341e18b529827315ca1581611825315e20391d4982750ac2d681e11afa2cc2604c44b022a595c8df876d18260454225876d27be595c604965713da2dbc01c90d698134f7c2798c091827028401c80d29813167c01c80528edb0454255876c975f2dbc7d84badab5234d405d942b0b5a) (ReplayFast.packedGroup 6 0x10e423a87fd0c2259ec8c08ef12f4a034432a844b0185195623a80c918fe5d8c32a80c901a2463c00f8c7f18c11e3e048843908ea1ff432992250a6a17a43a68707087a14ca32ac611087211d43fe85e9012218fc83d8709053659ecbd146118526024223ac09103e607ac3f6859701a218fc32985e90c860a4c14d8d170e9a4c040fe83570e0e1c248318dfb035e11d429892250a79183e85595a48873008406780871c39024604880cf0042024421c85e90ed9078e40781e2887302443218cb1225e5b74899844708964c22048c5ed012248ac8aa41f9810e07e2048c44f2456190c914800f0c1e0244308865520f610e44218a568c1f183c10e960a8c1f190c6f5878f03f61f9c3f687f1029e1694b1691e08123024442191790896295a048c0892c7e190c32a80910c1e135cb124b1f8cb6380252bcb1f00421fd2376c0d1243d190e422869514ae1fe42cb94bf175a295c8df86430c6e194432686ed0bae1c24914836924b6002c0448397290a09f444a46ed8d6e112c3764bad94ae46fc328921c86970a6c5d64277869609da792ccfd058d371665285f71b8921ae3fd87f9194a17dc83d463b9e5618ec79484731e49137e1c89121072d00fe26f886b007d3b5eb6080cf1dad3cc69b9804e9e47207c413955728be3bc278cc7a32671124609880250c022134487950b112650d48fe845b01d6124277bd64b2cd53ba61e683cb14e93b5e9549123005d3b46b9893d09cef171c2e18e77284939ee88d937b2639350e2018d429ceb14d469c4e4d823603ea719c25b04de5a2270fc8e307e9115622a92529c37082499845bd8302386c419823b0b6624d448f938312de15243ac91b3294213fc2de8e2f289a01b42ee8d9702624dba70dc071070e548a6e8c38107f12c76418867f0dad29d658e8a74964320f49229240963b2c84203837716391ed633187b49b574a2401781209b3b00bc0924d7b89f24ea26b3cadd029d34069b085352efd33a607e869e89fb13f49d4435786ae1c242eb4cb1a2f237ba156c65b055932aeacc94d699030dec9ae41c5838a166a632c7671b39304e043928497ff1ba435b953d2cae524a14ac295005d2f9e0a7834915812eb6149829d1129274e193915e9347046c08a47a785b2468a3cbc8f50229169e34a80fc88c3110408a42bf88e23972055c68713a5027eaa6853c80ab2ffc7d3802d1df9013e027809f02364f240559457291e43da027c09f057e02ac02787fb03e60482027c2bf0242013c3cb87a7013e02ac0f381f3019e00dc15f824322820e3408d9551024a32a468090e52b22386c09f89a32a9e015412c42bf809e027c05582430b4e110415f8def0ff616543dc81b908d2215215fc09f009e0e3405584610b4e090cb18844117ce090c28481b90f4e1e5c2cc92c9057e047484e8e1b248e2eb25f3c0ab0b4e07e612192a903f12d3e03a91972851169e0558243009e027c088815f0a7608b2230c0ab009e0e3404f80cf2b4a2504954943301de03d42d3824f05be5b04378803d26164ea46e88d67058e16643dc8dee8157013c04f853b02e1013e02784611c39013e2308121013e02aca2b809f009e33f49fa828f007a148c741404f89b602ac230809f05020e4414792db291e5df428a83dd009d2b7633682c28157046cb66846128664aa404f828f05be00f41278b4f02e233f49d48b9f048607e44a080ab1ace166456e8d7c969f523c8bf946317ce14545a74be785be02ac09f948f28664aa4220839126ee32acab54baf9d7611f47e345a78b4e56940778c7e969f5df41c84b2ba40e0d72230c461240a027a230d3c9169e027c01b8461237a440406295511952148c63f970488c32d3c04f80cf051e093c16b8171165600dca608dbb2aa20e44bbe8dab0a2a1184bc2859f175d2d3e04f8037022204643ce806b023e0314828839096571434228409f8536027a591c84326fa5cdc6f7489d8d3a198c44e4b1f848649dc0fa49d38d063382492c50508a122a611d8241157520d608d96cc8e1f0d149e846c997be4c4c5f640a7868e029c08f465d880e3032217c11b26a50aa61548948878b547413a409f8d924f2404f43bf964e06de2078b23036e2d3c1dc8b58836f0f141e88cb0821b33a417e404f820610dc5958f611c9a013c73a409f821a1b2401c809f13ba55440db88f504b2170c1df82430b4e340429a9200877f493c98441b7813e277408686c9051e0a04067824f05ae06dc1df97990766205c406881918ca40da1dfc9dd09b6040c1df88ab19050efe9719681075a0ecc40b880d103240dc30f859f0a3214a46a241b78ff6141426d828f0502040c8338f531cbe42b47de409f821a136c3648039051e0a040818111023206dc1df88f504b217142e3842f299e249404f971d1032320c1ee81bb09760ec48289262885f171c26d835f02064d9464183dd085e046c60092471faa08ec2038c81284510be249929309750efe22086c905ae033c0db81190222043426d828f0502040c64188ab25c6031c067859f0a32050c844883510ba516c38783ae836f043426d86c900720a3c14081030ff6165c0db88f5261a036404f91951906072658f83bf18262f9a0dbc6c9018e04341478039039206dc9dd41c98d920b5c063937d0232044401c828f232a1ef48e581bf1bde4cf41c884372f0106de3fd85970b22)) (q (ReplayFast.packedGroup 6 0x53446ef865f280e34e62f78d39134136e6711943f01ad34e63308f2699ff13bc67f4d27a8e23266287811b02e2033c061968f05bd13e627c91a098c3012c96b4c098ed25a8a5f5c11b0041268e4d180fc80d70a6c91440519b760144005806b03da0cfa598c11b15a5235e14c804e87b7235c1ed83d51729235e58383cf16190ed68c390831c0a0ed2453c8a711ae0f7a50dc1f30ff61e8c0ca850f29663a0a3dfc28f072d172e7fa8e6718123f3a27ecfef1cc630247e640c388720bfc07b84fd0f7e030cb218b7d2162165c2ca87e70fda41842fb8d27052f053c4d0930103f9030e3df80f705fe030ca7a8f948187024421c80cf05fe03dc27e8a1b089a032406885970b2a1f9c3f681eb03e2172c14b8d9301850a5e17f84fd019e10e407b8a1b012211342cb85950fce172c0f881eb0fda032406887bf08de3754061c2970a7a4c0421b86a31a72030c2989317112a12cc24d8dc4852f1cfc39c89a1210a0a5a2e5d1cd2266172c2e293010f2238cc205876c9437408c81485970b2a1f9c899915126021afc6eb89a08f7f10e407b8fa28adb12cc19e846689fb15b406781230ada10e4530809103c65a8c29e8a1b102a1fec3df84fd019e14f4299809f23b51efe1108c612b4915b621c8a610122078cb51853d143620543fd80f705fe1f2c5f587bf1662027c1088221031a11142b6803d20f92cc607b8b3122363264b528db89bd73c3c7ff8f1e9b73286c422809105fe03dc21c8a6126fa1fec0f196a3105a205429e87cb17d61efc2968c990ad636e4057853101ba34d4bd44db9aee6373c16f4c9988721fec27ec03d09f91efe2288c610a661efc13a9217294600c427e47bf80661efc5814c6184320844110922510412fae21b843f0a5240bc80e8e71206a1bdc01384e323ea485cae18f131ff92cc6048843903c65a8c530853d225e03dc17f87cb221639d4ae58437087e40bc80e8e71206a1bdc01384e323ea485c78995c2943710e49be8a610fea1ef43dc8a1b17d610e43fa87b70f7202440f196a30ff615ac9be80f70dd23184598824f1f365e9c2594c6188721fd43db87bd01ee5e84a588b0297d710e43fa87b70f721ef404881e32d461fec2b5912f26fa298407b82ff062a1ba450d8beb019244cc63097a1166309d45988fa10c525daa630d37d0dd21fd43de87b7062a1ee40f196a3049e52d481484b3084e37fc851825b058e5e8455cc2752dda2ae25f5c4390ff603dc17f82df172242c250dc243019e15b416f82c72c625c74321c291005d15b667e91c081ef10e404886432302210c07b8202852f2bb425940f78c86460439c873f0ada1ee442184390ff20d8c07b829722760bfc50d82df15ef2e4442a4a1b8b96460406780d1019207ac0f88a1b0cce2bdc6d089a095ef46041b1970f1bea102a50dd30909662bb416b86708adb10e43218363230203dcb2c884322760a5c17f8a1b10321ef43f38af7019e44cc2b68bad91c2280699393088adb190c8c08363052e10e407b965914361ef43f38af7019e058417f8843227644cc06880af0e720c5440e8ad3107a4fd411681ed027211b45f580dd0b6624dc86681331402293451d856d063a3e2a57bc1fb1e4a0b7a50dc6432302210c21c873f0e72175c184809106c644ec17f829f15ee44cc50d4af78c864604421873f0e72175c184809106c60a7c21c87f905fe0b7c5c88a1b889a4c2207bc7390e7e413c07b8edf108644ec04897110caa175c13493e08cab1ee495346438872190c2cb8a610e8a1ff43a094d70caa09b483d87f9105a286c05780cf02c216cc49b90cd04ca28149698a57a1aa54ac1bc83771565286e21c8a610a1e455232ad67b216e0d6a321c3ed08720bfc32194d70a7a442ca76818f0ee6348432a8595215e10dc21286492ca1195632194d70a7a4234136910b08721fec98087090bee175a321c09110861da43d5873f0c861f9c83d878f04da487432a478f8ed259ec85b89f28cab1db40fd46438122210c3b487ab0e721cfc21c913b07da1fe40a790851dbe2bb4b1e863f267e316c32196d9290e005416f8649819e50fa321c34f0c86034406491a68c87286c01e80888c7f1da4b3d863d93e615f478980888c1f2bdc30790652349183e13a838518dd111691280888873008406781230042021c01080cf08721fbc307443988724fd40108941019e090c34a82ff012203f43478697023a50cc9b990ab0fd200f48348b9f053e52146dc44398042033ca4742ff85fe00840678439292a3264b608445255110e617f8021019e5dcc8aa93bd2b490bfe17f84390bea142c376443988724554a5f45eb9dbe569a21cd0df05ff2984a5f4169a6fa5002061d0a32e3612ca048c44b012210e406181690572078c149829b2cf65c0a15cc8430c7a1924a5a41698872030c3fd82df17224df432181692ee63b9491a843901861fec16f8b9114c252fc98441698872030c3fd82df17221fec22585eb1dd5030e0618655216e42ac0fd84391de21ff404882df0ca60a4c14d82ff06b642ec99d816926023c920b4c4390caa1ff4048829b018642dc149835b049a0a7431f81fb1dae0b7c32986432d6e05a48c082b9003e276cbd24655812210e406182df0b2a50f412696f1018610e4308c44b1dd5030e048829b018511d6aa194a881870244329878f0a7a190c0488653019e) (q (ReplayFast.packedGroup 6 0x15a60f987fa8a27020c12780370a2622ac0f986ed275200fa289c2dd0ff607cc41142f79ec63e8c7d28f810faa47dc26d846d09361fec28995bd05ed11b62d483ac83ff0b5c0ff8bbf2b99097e478897d0a1a3e9a0ffc2d724760b84041824f05020b2401b846d2bfe474c4c68b9f05f64154a33870703fa173400a813b0ad211ac32a8f931f063d947d58f4b12d20ccc451889703fe097c7d480492b6a38ec72b465588da0b5c041824f006e26342e6928f05ba266432a88ab0dda0b5c01b8083049e57fca3391d32476415409d898d0b9a1c1c2b4846b01f60b745e3c4b32611266601b95ff05f6519c3a597011de111b604182d725de48ec12780fb05ba00dc1498291173e05c49d4972303e6079c06186ed185a11b44cc91810e960bdc7d24999a47653f463284b300fd195606c907b1746524c4cc86c10ca905d68ec81748ad3471c2b489990ac92efe0f681f3006e1dac4c29054963f03240f681e703e6036401b93a912c61bb458f4b8d8a1255c23e4d0c716310bde7b18fa31f023e547ce84e323ed020e90e82d705ba1db42e382f7010657340f987db0ff60e3c1b1966709375e84b768c6a85ef45dc16e82f70f92535c24d80d9006e57340f981e703da03243b5896327522c7a24dc7c929ae0bdc198876d0bb245dc915802f243a03ec16b82dd015e4234b148b8d093639547d28fa31f423d247ca87d51b7e009c44d88f103c64fdc5e34b8dacf65df23e4c2f70ed214ec01b8b9f2e46469a17bc693072e1da43b685c70b8a170c90e82d705ba036401b8b9f02e208b49d4972327ea5da40f981e703da124c09c815f15aa1fec91d82f714a21f2481f4a219f1a3fd47b991f71fed259ebd0831d06563e4224dce571f263ecc7db82890f022f3c5dc8a21107e382c92f8b8d24762efa07dc0fb045717b4328876c81f7573406481ed03ce126c07d82dd01b200dc9c291a7045600bc8bb876d112a170caef422b81f600dc24d95cd01920b749c291a7180207b40f381f305ae03648c0896704561dac09f815f297e2c7a4b3c6eb01b2425c14f8051091a04e425589669803573406481ed03ce126c07d82dd006e211c32686eb270a22ec00b86e9234e48744f1c9e30815126e16e9205270a03ec01b95cd0192126c3b5905f2775126e0f681e705ba48149c296570dd6036401b822d12c64fd409c8ba5108e005c0a7849b12cd2e961c88397051e5da207dc2dd174a4814b2b813d05ae00dc8bf8b9f268652cca2080fa974b04f406c947522fe079c0f680c90456123444a4ba38ffa3bc41144b1f9d0a408c24c8c2c90d7203c40b881f052d208e8ec909e8fef40348008321209103664118db701b201346c984e30fee56f46d240d98fee07cc057804d04ba00dc9e6886b1b0a363c6b891f71b660b7406c80191c0521ae4118db68fef4f34057804d04ba208c6d48815103a1fdc1f58db71b0a35c46c783250fae0e6c6354823a8e2345c90e882305363264411947105ba2054287879f0e9621ac04891d919f1208ea3882dd1a2e00dc5d1972907da42ec2818d8f1b1209bc40a83ed10464604a048dad1b0a35c46d98da52922180c18e8b1e97474874137825b278a0a7a5a0c26f07d60fb46c28d8f06662e8c5d24ac3819e43fa4b8cc7702290bce15882f3103e09348a74925a0be0d740669432913b09d462e836d18f116a61f5820f043606ec2d4486781e636721e3cf5b1d4211f47a643b998020f1c63c8bed077231aa1e3c7cb248e0f1c1e98c5e8fb706ec38883ac8f2b178c48844c7809e0e5a204c0872792131c09093c9010e4aa4204473188821462204c055279214d42048d450882518c28c44c780aa198c16584ad17f24ac481392ed098e4c7a2e7c43719d915ee22582cb810e530a113c5e50e69015602a85e7044e046c29d829320e5015604380552b2e164425692b10fd21fbc113830900aa477c34b868f059614ec2cb87cb010e0b7416c92a9232a142425685cf0de656a42b584db0ce6021c08d8103160610dc13a85350a0a15ea2e7c11b2302535c92482652ab515ee3ca95af1682459c9b4857b2942177439a896b10ce23c42e787310825173e737901918c23b0202ac5970fde56a429d822704b609bc3f483090ce6021c08d85cf124a12b429a85f3288a1a74a9f8daf0662381487c80548b9f046c22c82270a6a47942f983bf82362272165c22704b609bc043804f0d25089e08d82cb044e165c04385cf12e2357c14f94452a7e44b43ed95a90ce6021c08d8ac3077e46549e492a89587112c7d64971ab5219cc043811b009e08549d683eb077e363a2e7c53b044e0b2c1cb85ce80ab136c2828509077e01522e7c11b2ba2136c04381030a0a14ec8c194d72c523e5c7d08e550b9e3e52165c2270fde1fa40438ac30a76380449287e90fde2b0c6ff86970d1e14ec70085972b5216442b58087023612b48db82d928664aa488f919512e258a455382cb0b613806043811b28b246dc9b94dff8236141407e4ac3810e2b0c02782dd26e52b0e043829f0896530a113c2271bfe021c5614dff886e021cab442278236089c21b843501fa558a113c087009e085411392709bf712fc7684df38cc637ca6cac141069e365400f4d3f9a7e46526edc57f296d162e2c58ac697072e0c99a4dd7901e0d2457d4977a59a25da6eac8431a19197e3f885071bb6) (ReplayFast.packedGroup 6 0x212a075c75b07ce05fc097824b005a0ff446888d3119e23044b7820d128e33dca7780eb0bfa1b3432c82e50d69217e0d69389110e217c4c096d3008a0832489c4ef122525968219056928b5bac4ba94ee9253074c014812f0df20e6c8b181649227179409786f928352406a698c8290a7214c2e948b180962d3a451cd2b2c69087e1ff821e91373bf41668ef4913342c430a819d1d31225e29d859a91070a8497142ed8d5a0bb243fc5d720f624043fc44739fae11bc239887f21221104837487faa6a492a439c5970b2a572a433c7ed0b45208e0ce8a78885f10bc08d93548f4f0364a3e475f848635ba3a8c867243101563f8805480a30364028464f84723742247c0d9091d192e2c0864a8b83207c6eb40f786be03da0e1c1c30c9d152e08d87a688072144498914b22d615bc4dc893712ba20f49c887512862436433b86ad0db2176c30482470c06228c44b80e3242a36fc1f48939128a1d7c23b89270a96100c2e04813847e4c823f9c7c5135109ce1f682728fb70fb444c47d3903e4cf2333c66721c51e861f796408ab7156c9bc479d87d6549a3c1c0d90f391dae19694968e3f43bc8f74711a3c259ba376c7412cdd195689192a888c31bbc23086e88c9708ec96342c381460b0a323d657108a1fcc39e91c28c6741fc53a80bb143116fe32594f08b534cfc14f4561809e0e3a28bd60915a514561ed8bbb17420f3458d41d983b23c5476481d31e39144e04393728a03417c1c8449b81e657b2246c021010e486a236c0f3209d0fe611f92ad02650fde9ee85510ba25c3c26b8d5702850fc633185511ad2418400c84d710fe171c3f786e5279d0ede02593ef27650eae4f2973880bb096c13793df00b2017429842fd8a6a211494d811b0d220bf408a853b27921a54328825925d2003444a944323ca114436f949d0c8d0bf6285850508822114328871e85ef456c69e425f8b0e29d210bc7071b9107b63a3888282eb1f4c74b8e7c81ab11e4965403fa25200d601f803528e24f24ae681f30ff607b40f388f501b2035408f85610772124c1a387da821b11e47d840d5806a036411089e8807f00d4a3888f527924bac2e395cd03e604348b98d5f042e05d401b8d7b007e035429d8cfc842f03640f381ed1a3600dc24987db2686148c1a7809b075505d6b3387fb2962126a01fc0d903ce07b468d81f30ff6460401f860f18fe02843c1834f13a2124c1dc410d806a4f2447a844d125200d406c844d006e35ecae681e703da0cfc0f988f528e231fc29184931f5a00fc5fd41099f063edc1908f9281f700fc08640358106093c14080fb05ae0b7406c8037015e05d41af9205051e0a6401a821704be05c45cf822d275207b4376846d02be037450d8dcd007e0bf417b810919d632141e185211f6904260848c3f15c2335452e86ad046e21ca084c5bf107e0fe447188710212320c52083cf14d90bde61a8cbf197a32cc52a86ad0b7e21ca12fc0350c65085e01a808302ea0a3c12782d705ba402c17d94672e023bc46e64035810605d414c828f240a0a0416e80351cce3fd47ad84db0a1a180ca488fc512fa07fe474929911d500d60ff808302ea0a3c90282d705ba00d410b83b703e63fbc28684791f85085e9dd8174806b07fc041817501f64eec14c828f240a093c16b82dd01b200dc1c683b703e607b4064898518fe00d489080f9042e0fc47318e5b08f2097c17b4217a0a2136c7ab83f7042e417c186851529050fde2e8946108d211cc7a843f181b20b7416b83b7019200dc01a83310bb6136c90282470c0636fc44d889711e225f417b82170de61c4c6b0825f127e196c7b443b7aefa1454bc242f789b60b5c16e80d9006e07cc0f380c920a2417c595880f103e145461693450a02244a12fc41905ae00dc4cd920505ba036409e834928c6085c384881314c2212467a4217868e0d24a58979713624d0a0ffc08302ea0a64147920505ae3d2c72b81ff28c6085c1988710842f3ecc26d821683ff020c0ba82991cae48141478f8303fe0e447d98f4b09b60cc410bcdbf04be226a0ffd2051f66020c1478f4b0c060b747da82d71eca1ddc0ff8fb70df2573426d80d9006e07cc06480351f623ea46c083ff1a5e25920ffc2170a2e0eda0bac1ff006e05d428782f683ff144c1f880c905ee07fc07d82d7006e02bc061848d29660fdc2d48c2318ce28f48368c6a8b5316a4b7643f798f2309463a8a3f157608dc1fb45a9877a2b241c2836b04ea317482896d8891b0fc417b82d70919144e041824f05ee0fc428780c3006e140c86f81f305ba2e7c58f87a1063a59947c58f8509ba3e22246c493091a1e821f8c2f721be07cc16e8560876f0edc7d842f783fe03ec16e80af05ee3e4c7da8fb707e23e0c19095cd03e61fec7d885211492325c63c8c2f107e382a1f8c083049e0b5c01b96c707e204f40418037262a0c646b280c924990bde01b82f7173e0bdc16e848d14c2518a246c13d010600dc2469315063222ac0648d64891b020c12782d7006e0fc6a3181e701921c443b592df2b8d0bde16b82f70926360a17bc2dd05ae020c12782f712ce07fc07d80d9015e144c26d85a9115607cc0f381ed01921dac4c282fd091a0a7c4c986211d2e31ac5248c9718f230bc56483f11162065c1ce8b288b532984ae6451392ce0b742898c6318de0ef41dd8c89167e)))) (q (q (ReplayFast.packedGroup 6 0xa1c0b2866905b23a849e48d2522e63d6ca698f4505921f54197865b237618a434442d982ca19a4128828122ee45f4142897d11e621f4143847d08e211ec7ad8f511eae17cc331825729a600346fc8d6905b105961288281050658a48bb917d050a25f4479887d050e009c2fb876d082217047aa813129a6074c0b283231e8e11ec4a28f568b8309441419629094f1c1c799428589b609441419629094e358c27784e50cd20a1416c44a784a20a0401e921d0cd2138c6bd82d885070a241418f5885b3129c7f442858e0e17ea128c02b1cca0a0472582852c52094473493970072104497e800d22ee396416c8e670b4e03f4238847b1cbe397473186e50dbe5c4c86593ca85b3399414082511cd21d449cb425184a21d6c73342518056399438b87491ac6094401c8411001e00341408e4b050a58a48bb8e5909de49ec07e82d929a6393c19789291ca61704238847b1cbe397473186e50dbe591a3adce650e2e1d246b182510ea300e420882810ea109461408e4b1cca45dc72c84ef048e095c12885c50be6399c40e8e3505ae393c32d846f08f2397c72e8e6327ba1d6c7308e5b0dee265a40ec28104ae17cc7338751a2ee583a3a4c2811cca45dc72c8669007a51a43a48e670ea2205623e84108ea351a4b3a82d70106264a3a4ce5909c635ec73046699cd219a47ae42b5803e0ad412c46ff8e121d24842938a8d9f0a3c73b8256886344fc1358430867700ac19d4575853605da161c02b058514be56483d514f106fe15790f1103206fa289c69502d110c615b82b52b8d0fbe9ca857514e90fb666a867f19a10fae536867f14d50f861f49764875b0abc1d6821b12ed06fe15782bb076606fc126801f04ce4152171d1cf17090b6e16d803903da4394110821b291a03d408880ef12ea17ec28384f724a90b6e015803900d64394078810f01ea044410d804f22e6095c8bb80cf0b861714b928451086214d46a78dfd16d218aa040cfdd05b602047f241ed87d60fb4171803921ca086c07983e107da03d408880ef019e05c426d813d097a04fc28487fb14a207b21f6cac328e10fae015833b005600e4872813d021e0444077821307d90f86015803921ca04f4087811101de084c1f083eb07db013cb3a82570b861d441c784c70ed224921f5c02b07c20cee2fb892c85c700ac109803921ca04f4078810f01ea03cc088821b11ea45c4a3c833b05c50f8607984bd0072439409e8d270213259c084433b8b86182c885920085ef3f847cd8fe518b23c0a17acfe10c023f22137c1111f5a0b241378de901e612f417a802b1bd200e4872810f01ea03cc08880ef0442084c10d811b22e623d4a3d91710526170cac9860b05ee11446f1852f23ca14d48d38b9f2232183a17bd6d91bca47cc18583b885eb3e8c1668f6285c7043c8b991710bda0972137c0390592462c087811104de0b8c2f6917085c70974452426f80720b248c5810f087a45cc12ec02b11ae0a7a10ec02b05ea359a10ac6bd27c907de01587f12815021664e808515dd03662fc90a0805700aca5f80d9005620741f588151b1e07dcab988aa83ef00ac10a821d0a1a07da06cc9230055017e37b84e700bd00ae13783eb07da0b8c6c4802b04ba348c6c280d9279a0ccc69e8d71063e363c1cd8c508057144c13782e31b120a14310825b042a087405782f7053e00ac6db92bd243a07d45a042f7805636dc17b94711b2602bc043802117850bde13782e31b1200ac6db92bd1b0a0ccc0578215043a34f418f81f51ae6363a015cd9300560b8c6c485130bbe09bc13189a71b0a253c9e993fb11e20bdc20942e3af0e340c19d8d9305c60f8408a8bc287c302bc06c80d728f609740e593928677144c13782871b260fb408193b513c90b8e2898d9304de0fb417181032f0e0e44b9a8d030eee0a044f242e385c604544f442e386be09bc28986031b26177c31083fd07d6209c40a83e107de02bc06c93cd04ba34f46b88d852f0e0b740978d031b661ba46c78049050e196c1cd83230676317c45f8c23147a319c37f82e3047a1b3c9c696168a2736b46c7826f07d60fb428980af01b24f3412e8d3d1ae236144d48323073636241998c508a2726c46c98bc30a2600824d8cd8f04de096c1f58827136251946d68a1904ba09bc1f583ed1ae2348c6c280d9073634f44d48d531b12340c199819d159528666c984711b36371c6d049b187d60fbc4f480af276e0974a658dad04de0fac1f689a91ae236144d88d8893d32f0c6c949a9853626a24f2c049004e177c3018dec93630ccc1cd8bee93530fb4886499b8e0e36f247cc8f9276126662f79085134126362948d5486430c849d049818f020a24a14476b833a1daa2d3d1770b4e49ea4b4c97512d21cf4a5f49758a1617ea468c32f11a125a63d192d0928f1db416f40838106033ca3149458a0e3c62496c03d0f46143c4358ba491a31f5c5a448cf88963f8a460c4ef0bca5072449c11b152503ae29480ea910f13bc75547d1ad76472c2cf47cd88de3f6a049c5e10df200944298cff2c3a1f443e688e9012623aa3adc495226d1b3601684ef10a51ad601c82d726cd196626d94bf1c8517f672684b285cb393429e40eb89e65a5400c96aa812724b46ae822f024e274c0d685bb0df204bc12584ef005a0ff407583a70cb6224c04989450bfa35fa049c0450126) (q (ReplayFast.packedGroup 6 0xaee58883cd173106fe03d80fd037e0aec1e483cb17310f26548823924cd0be61e99604857703f415d82f906ea0e0455f42f9848220fc93296168577046c07e8c1f15e906fe07e807b16fe046c60a883f1546193c4718939257501ee07e83ed00f606fc15d828f010e03cc17c854b261e17dcaf6947b04b223d43839159255200344d782d99bee4c4215dc087057603cc14081031caa0b6417c8f490a9652fc0248fa30f2a3e5216cc0870576099413384571caa0a040818fa1297e3e54b72804b1f2e10dca3d81208577021ca3d963106be257c14a41bf81fa0fb403d81bf2c090a5616c8ad106c22afa0dfc1bf052a16a20dfcbfb037e0aec1e485a98b520f2c1e98c888b5330641e78be28793090c079875f267645640a0807c837f06fc1e883cd17c506fe53a83cb167d01ee1f681bf00f50a56079971d05f2152c9be41bf837e03cc32a83c9052a4c3cb8e82f923a62064362854b26fa524c3688d17010e046c2d4844b22551b46b8e881f0cd21b4214ac2650df60a541c8875b8f46158237dc269037e19541e480f3010e1d6c8959433049e0934149904f20f6174421b88210a7a133437d86410e0e132440894f89043436c4bb475b84ce09a40df8655079203cc844875b0232050c08c80c701e649c412786b52792413c83d90f11de21744a4989a52a5d1d6e133808704ca09a40df86550792115c4ee80f305ae52fc9e4923b21e2114477895751bfa276232ac0f3048625040678655104101ee1f6905b00f50b661bb836b18a901ee04388310ca620c41f680f3049e413c3b182d9051e1d6cb5185a300f51d6e41883ed01e6093c82785d105b20a3c12694bf02e2099c164811b0e9240f438287090e0e168c9a68d910eb61ad4899858f19ce41623adc0f3049e413c2e8824d023650cc954948d20061d6a16cc831010e194c16c483181fa183c9f646d18722093c12688d72672417a1f6c3ed155e03f4613906b06ee0f341e7922f166631242b589f087db581407e436f829e1eec50d41df90624db2018c963006200dc08e40fd987e03f41f68b5b02e22f041b78c050c1e046c6688c6f15c21b440df8cb30782077a368c60f072e3bea1f6c36f20b630121b7c11b19a22b8411d868306de2a2ca6340fd81fa301429c836f823633443418ae1047633340c09623298e2024256836e81fb2ffc08d8cd1107a2b8411d80f318de021c2568941198e2d6c0b88bc10b0e1aac8b38933126e45144ae8bef015e4aa46008cb3251649743608cd507da168c67286d11e821c5c310964901fa2472600c3c126492fbe678956519aa06a45f74bff8236334441e80f318de2b848c68b5b1782021c89589dd015e33c4ab28cd517df06b492e8cb286df0dbc9a046258d02581a248c23b03021d6441b95010a4e4ad449a8931009625bc48381810eb208ec2938549106e4d6ca5084ff256a1bdc31280250922536257bd4350096544a43fc7fd0c3e21fa1fbcaf7257d00ae01583f68ac300ac2b0492d805624b243fc02b10fd26660158998842f00ac10b486b805621aa1f8c02b07e1258e015896297cf00ac6ca44c78056131a5d1c02b174519260158648979f00ac6dc4bc38056371214bc02b052d235e01588d684ef00ac13b465f8056197a2b6c02b0ad9013e015804e964700ac5914bbf80562f9a053c02b014d2e9e0158dfa96af00ac7154b4f805637224c3c02b130d2d060159576965300acb3648218056208258fc02b2e0d2c6e0158e6a95ab00ac7714acb80564a5a561c02b2ead20ae015882a8ab700ac2ad455980561562298c02b0a612176015885c958300ac5d34a6d80565ac20a0c02b028119ae015866a94d700acb434a5580563a7a510c02b21a1286e01596ce8f8700ac3e14a19805642d20d0c02b0341044e015811293d300ac8b649b180564d123e9c02b0fa526a601593d8934f00ac96049a18056412a4cbc02b219525e60158d3692ef00ac6e9497580563b724b3c02b195118660158618925300ac4d0492580562b02491c02b12f121be015886e909f00ac427473380561cca309c02b0c25182e015860a8b4b00ac2d248fb80562d5a25fc02b097d050e0158142867f00ac19f433d80560cf245fc02b15a908a60158228835f00ac0d7415f8056057a0a7c02b029d047e015811e814700ac05182c6914b0c1c84e8a74911f399c0ce8f0a904f0c8c1928f0c8f4b00ac3d246658cca152c01086a08f4f1e9c017481d805634e47084815801a00643204669801a19a23adc2df049e1a623a8c021250d1d2639f873908d906fe07981be85e74bbc13282f32e3919a600c978a8c83372c8eb45c18c822ffa0d2c695270a0692238c11b0ca200849c241a580561a5442281a50dd1108e0b88efc8823003c18591a6875b00ac2d28309053d0c3644788fb08450b6614f87a304b90a162208fc2850722ac1d683dc82cb0594041425185be383c42a4165850200ba041c02b050209448bb917d050a020c0b28eb72792349401c876d1fea534c9cb85c50b8e28842398479226e44cc7f78f2109324b8c5d38d5706310596041825105020a0cb14917702ca3fd44d1927a82cb0944140917708fa45f2041c251050245dc8be828702ca358ca348f5b102a0a040b28d63243a0944a349675050e45dc8be82851a4a020c18694d282cb0944140917722fa0a144be88ed12a6) (ReplayFast.packedGroup 6 0x43e00d81a10872043c01e803f0a060b7c6b5943c8343030c00d833b01f2032406880c30872024417f801b021e17dc16b819503420e448288b2b2672165c3238ef11759068607c80d10186006c0ca85f708720bfc08788430e721e4c2e08bc70342451c3f3814e8343210c0488ef110fe109c5d140f98186006c04491550bee1e8c1cb933926020e4414781fd06b903de77f8f0108de3c2a040c31d06523e1c6cc8f02803703e400d81a101ee165c0408f130211006e0d080f703e6165c00d808128ae4baca3c81e30b8a5a8c789933b058242741e240f78342165c2ca856b0036020408780f70372116458181ef058e135c00790e8858f23d488c41ef990a06fc5f18a41017a26e20dcc0f70342043c0408b0303c64df42cb81b90bda5a8c17b843705f60f14bb98dcf213906e60d08597297e09648b8800d0342020491383f710aa4274b898def072903de07b865102d206842cb80f70ca252fc04088450b2a006c3f485f30d164f2487492e90016003414f81671d8a492436f95f483430684bad87fa834306843fd41a58a46469a0d0c1a1010203dc08781a4834303dc42286512aae515c374401b8036555c00d80f7037206848c991108343006c04080c30372211463d80f702f20bf48528269034214f20f4c5f323c506e6040801b01ee043c3fd81a593d60b5432996a2803703dc00d81a5108a4a720d2c01b034a03e42cb810f297e06e477595d108b2515c2f99774837300e4a0c93c92252368c9be90f0834b16545c8813fa476411a07cc0810185006e2ca80f7021e085400d8091034a03e200dc5970b2a043c00d8845108612ccba596f48037043c07b82150b2a020400d87e901f205e4348868b13d2165c29e40f9896610dcb7a401b821e03dc10a85970b2a02040f187f5285a4bc43db87b9232624942df84b32d465bd421281090035020604080f7053605a40f482f0810307bc0f480f7051e0a6c0dc8081021e0b1c259813f049e44bc12687fb14c24df40f184d1225203240f884370c3e41ec2b480f9093219c42eb84cd0a7915a614782992f022682268c2df2ee6552209fc10f03d20b1c07b828f09664c3c0f7808114c20bec3fd937d2ee604fc84e926d264d04fe2b581e901ee0a3c0dc808106be04fc4398e8285f707a408781cb007244a4a7191712832316ca8f85c716ed0b1e0f780f705363244147829901020a047f28fe11f7a3d4c72f81ff19fe3c0a0ffc60303fd07be0dc810f2d3a1e5a0dcc10f037210e43cb41b98f5206e40f4c2ff11e906e607b838d108602041af810f0372093c89785c10ff629849be8b23296a15ac14789ff15aa109c2598e8b0ae106e6421942d0ff603dc1c68cfb0b2e16540f48539037107a62cb856b01020d7c88c8bfb241e5a620dcc4d319de1342040c2c703c615a407b810f01020bfc048824f05be0a3c3fd8a6126fa05a401e81ef03d23c4c0dc8ba510860bec6be49a58892593a040c2c70ad202044218a611bde441467e87b908d2170e42a84412cfd0bee17d930f09663862040c2c703c6298407b80810722099401e976881030b1c53087fb25b60e440f481e3007a33f49d48b9f20a25cac04f808085e3043c08a42c7821e094eb4f811481ef094c07b967484a703dc93d937d04a60b1cbb990f101ee23d41fb42c781ee45ca129c0f722e603dc97c909d159a03dc97c909d02ee094c0b28d5881ef043c17f80910a26030c07b8439071e0e5c3fd8a6126fa078c6f787bd05e22694163856b019203440f581f10eda170c5a0816520be5b5c8389118934b030c1c78439072e37bc17880910f721fec897937d0a260bfc08789a5019203440f581f12266414408f80ff178d269617f810f058d0bc63de843903c629843fd856903de33f416f803d25c2258c1789768858f5dcc16f8b91140107e62238b72827f44645794123acc23c14b2e41179bca5952087c10f0246033ca3d410f822e043c3fd4117a792048a087c10f0246045c2cb80cb018a044429886a320a2033c9e4947b0ac2078c29e8cb12d45048e0918441021d048e087812303f216542cb808722b203cc077813f0872030c16f803d173e4cec16385c504ae3cc45359300827f5c3ca2b8854821f36ac09f93c90ff6043c2cb94be827f043c0658820821f033c4d289af0196439410d810f23163ef409480c5019e26fc78181f3027e40ca4dfcfe51cbe13bc3b58f9b009e45ca4d7c243010e04924d2c243182526660f6803e931b18047a743e7830a0f9c49a8931123e2164845876092ef1f944cc48e3868a09e2418c4f71319197e010865e9043142cb77479580421ed23afc9290e9518deb1c93290c6e211484386dd0e651bee027927a8aa714243998b1b236214ac2a9814e8da31b7ca9f46559b5600822f2c5e50ba6452447585b921c1115e01c8b2887eb1a7c50c96a287932cec5f48687192d079623981e4857734cc3d242a3acca31bc63183bd191106fe0df8aaf187e0ddc61341bf880e30fa0c4cf9b0882112c21b853d089a3e547d08f970a360a8c72a40fd8312422203dc0fd023601ec15d8aaf0702311c4df88e3127220fc11c85b280f70aec07e81bf01e601ec01795a5183e0f221f6c15307a70f3477e43c9957e47a454042bb837e01ec07e8b8b01e600bcad282bb16222a4411c811b178a20fc2c39167127a23941fa83771731))) (q (ReplayFast.packedGroup 6 0x1f9c3f6814e82d7090c4c2956f03f605aca3942f58a0e3932178c22f06fe543a16dc34311150b0e08d8750857b458434586910b9a25dcb3842778cf619d46a4421992e60f644ad8e0c842748bc5e041b9a45e2e520d8d0ed1f8906be26a908d223506562a588ae83233f841448e5e806305c4121803081eb046c07a80f3035d0406005957e81fb50cc0c680fc81a32a6c3418ac4810721543338b84802f046c9e480171a52020c255853b0a72034422086512832035c9c593852cae0654aba954505ea00fc1c687a303222f3cb1a93430579034600b93c902364e2c40c86b70d721aecaba80d10a761104a4982450b4644a422b8219076606c2068d3c9002e4e2c35d81b90236020c06480d11a520404aba8819108e44a4220803f049e0bc49a182130f462e040f885fd2c6a0af2109d38b1a52263cabf840a810711349e480170ca2046c711853927be4e2c35d81b92aea20640e580151a5210dc4239129088200fc127934305e2084c041829f06be0e343d183131a7605842fe84d324f215ac76183ab054648bc2d680f702ae31c43c68c5281074f7c40c9129268600fc0dc95751c460b2414782fb00ba5a6c48e88fb24f2020a109d3df103244a49a1803f1c460b2400a8211042607c40319279051e5a6c29d891d1aaa020e74289d10c760eac0418329033a3942041c74710da15bc2c28cc0802f4f243268017108e54f49c286e90d6e020c3d58ecd0e76110422688952b02554c07dc7092d05020e3d1864d22e64f2400b953d0236020c9ef977b02ca573442386e90d7655d4b2b84410a7644a401c95d501a6341404e90d707660b0a041d3c9108e193437486bb2aea595c9c29173002e046c06480d10a72020c93c9437037a164c0f884d504ee0b6a041d173005e1e8c9e4864d0a72006c06880c906be211c37486bb2aea4e14a9e8017086e046c220853b0b320e3c82882ff002a4fd426984ed01f60bec04140fb80361664b2b811b00c6238c89480fa85ff006c2cc80d101925dec714816520be5da41858bbd1a8a13b217dc05902010bd6a3d840485b7417c1c742c38b460e945cb863b02ae2ef215ec2a313a1020e0418bb284df474cae3425f8036035a10ecbdd10a906c645589d0824b1cfc39c8edf23e5044e41c8071070e386c9a540a7aed6029c00d8ba10b0a044a053c0a717362e745c38b070b0e23744988937229625740928ba10f76210c5ca96c303c201f438e835f06c618842ff92e318120a848a39508824b2e745c386ad160e08d44fa40a7973a14fc2b7812503622e843d780a683632e1c356883d0b5624dc4ae8843172a5b0c0f0807d0e3a52dc1af83630f7a188433987f90a823022092c56f0226006c5d04113973a2e1c35681b0814f19fc58383db2e8d01f6962807d161a0f045d5407d879a2c2a007c5f700361c24053820f0422049400787e70f7a52cc18c94c90032126c970807d134e0b7c452407d801e1f9c09289690581003e12f88430e121d3400781250a161fb4160400f824a003c137821d0e12210c8548391072e204440780a7041e084408989a704260a6c03e8437057901f64218125001a010403e426f801e029c1078211134e04943848319062a532400c8349093617ac707814f0fda25a44bf400f814e083c10889a7024a1c241d982df0632003c12c425f824a08764a287f8824b029c107811b0e121f942a583b30632003c16596cd2315029e08d870905fe029c3f587e50a960bec5658349284e261c09283b30632003c165883504b104961a2854b0236086c0a28ac1043a4aa4ad190890d39029e38480a72d662b043878349068e1ef408f87db0752087495481250072173a10ecf2d005d029e16d80a701e20b7c10e87a307220e5c126913e843b029c16f80ef12d21c2417f85eb25c2383c5df87ed12fd029e10d8969014e465410e907101ea03bc10d894526210876384821b014e465418c800f003608844d440a781de088405389690e120bfc00d926d0586213c5358391069208743f6807d0222097c315407d87220c2c1cb807d05ea0482053c9690e120bfc164831d24da029c1378854814f029cb59431d859245c484e42ff893603cc38742fb95da03d45d342f5928a25fc25692ec85e30d2c8e142c7950a29f41bc8a7883ab075478142bd89be187c15e85d681f3038c1fc401b858e03e497e801a858f03e400d81950fe251c4bad4195832a03e400d947b2df907be78584eb1fe106867cd8f0305ea397c7e493b1299a151a0cac19500361fb43f385970bee0a5a0cacef1034207bc306801b0bd203e436391470d7e2bb4b5b87092676559c778856b032a42741ca82c710360a6c0e041ef803606e436186bf2d6e06540f782c721be4afa163ccfd1022207c00d859514da437c42a41ef803606e40f787090bee2bb20f7c01b032a02240dc86c3228e1b1c07c881f0bee52ac12c800b03de22fca3b41ef832a06e436386c3103e0a7c04488be83733bc40d0c1951022207c2ca8a1b0b85065607c947b0035043e855899911c103e60d080c30872024417f801b021e03e406880c905ae065462d81b91de21ff40f787bb2eb2265c28041ef8bee1db4140972922661194921848910860e44980833109b607bc24a82c19fc607f69838fbc83df07bc2e5847909f907be7a6871f1f7106e62ca85970fda44cc53687932601) (q (ReplayFast.packedGroup 6 0x27a40b8838f0d4a0ed477d41b78042062600d83a10fe2062429d805505a90626a5f87f103124f243e581b7041e47c477d41b7a792062476083a101221fbc3f883a5036e0b521d2cebf1d9e2474b49855309aa3bec75e96a5005a23020dbc59b0aa206249e48ebf074219cc2a595a9219e2c9c5fa84ad036d083e7678ebf1d823b1c19786f70d9906263f883a10fde02441d2969300360b5422c867300aa166cad491f11df6083c0c482e100f60ec42208e4507e215545ab86a5071e0ed68f3936287631fc41d087ef01220e94b49801b05aa015422c820f03120b8403d91f1010e02bc93b83b11be6407c5ab43b19c4e3912107c087077e12b421295ba8313006c3f883a10fde02441d2969305aa01548f8854b0fd230a4ad48673241221bc2958773041e37dc6f98e450311083e107821b10565a94a1143a580360e942b5853b042705c41098efa874b0e843f882d500aa14f21d0d5350d2202441d09085210e230c437861b089a22521d0c7f10fd246fc34883a10da23e6a1d0c6f30fe202443f787cb0dde1ccc25f844d074102463f787e90fe21f2c2d28091088e46fc36e868b210e113c31b86f3097e0e8672a8f951f4a3e74bd0802709c6214a048c7f107420b5400d86730c420154048819502e20e3c77d9363074a1ab40ad807a871f05c45e08efa81230e8431087f10ce61a9404882d500aa0e3a1d2d5a90da50e8631087e90f4a14ec04886a50ce60e3ead481711df62f0436993628123179c048953e847b05c440083951df508e6409967283ab0cac1948f0c83773eac7d3846f1f6906d60ea8eb0835b31d41f194ed191609945628239030208f45a2838f148a0e845f4930f036a4bbc63e82a1055e0394633958d035a06ec10687ff1c3d0e861c78a45158a31d41d08ef704e90e8663a876907424bc21d1d51508450e8636286c10ca614ec86d8c852426325a1c7c23d168a2b1463a826501e60bcc4af944722fe2fa41e88efd1f2654548268d30847b099411e80f311b2207c9d18d211b86021ca19423d847a2fa41c78a44847b06d411e438f98ea0e3c13a853b190a484c00d8c96871f2b1477b8c74847b31d4562823904ca030c97791d3192e0a841578c67077a25b446d88cd07460c0c98d8e9b2f1a357a0daca45080231f40728c75047a4bbc1578c6729da322c15082650cd20e8400d8c97077a41341c78275036a1da42be8c8f25e241c440c972f286d0e86522840118fa039463a823d25de0abc63394ed19160a841328b452b1a06b41c7cc7507c62b14826818104ea08342be88d307410c3e51f8c7528d63092185c8431db1052e01d8449024100ee2248063088e00ec41092dd009a11047818f9b1fc2397c7f28e931fb9043e9e4806300762084223843508822774026953525ba043c71683a50ff62dba031c03b1042018c0279176821f15942b1881901425ab4616406380762084a9a844125ba4f243fd80632d524f7caa78b6f1fbd018e01d8821279254d42fc844122ee0964a5f853b25ba0a3c026835f086a03240879763071e018c2af801f231e052c1c8830f061657cc66b8c56871f06f41c743a98ade16145e643a7953a25ec65643a59e6a40c48478e8721223a4c84a438f888210d427a841528c257cc528434f848e4c121a5c69d0966198c8514349ad1a0e5a1a3d5a3030f061c537434380361a7a180c3010a850c765c191b926690c4e86e81271a124caa0ddc1ad041a234c1d341a5958a19fc5644089952e19fc5494059a6b2521201ac6f9064e5872008c3130236006c1af831d002201640d28021095611c4b2b8089256e3484127824d231e06ec220844d086e5bfc29e803506b2469c10880c92b8900d61af829f0042561c1a7907106860b7c01a86490e610d0e16b825083774d0c21883b0834b0164161831c80b3006c189801100b206941af83b91f6e3ecc62c87811dfa09d49a48108834b022418981a52cae0c741af9385256e23d49a184bd24da21520d2c1a50376022418e831300361b9436f835f2b6609b4a6885f3076906960dd8089063a0d7c189801b2e3e1bac95b95b304da53446e08d7924da420c2f895f481470dfc66440898022460202cc01106be006c8c0917528f6561ca38870301120d62008c01b00b200442e885c70d42046c01080588023016408d80210022016400d8dde802301641af831300221b7c05193c9063a450c40e8769089a0a7c2f990e900165dd413f40a38a760d7c00d831300b24f2442380a31c225a4c6f2891d2e3e2c6c22085f31e36198c080d4390dcd028e02c8beb28e10166423831d06260d7c9c2953d11761ba435b873b0202016469080a319fa09340d240a386be0c4c18e8059020222ec37580170036093c37f80892db10166189835f0dd60c74205831306be22ec00d88470dd21adc18e96572406040412786ff0dd6005cabf801300b2083caca40598626211c37486b7240655fc02c95ab02021bac00b84bb01460b7a080c313108e1ba4901835f11760c741a185f729560964080829e86870c4c1af88bb0dd6005c18e801b06861bfcb6c92eb01110d0e1af83130bee22ea18ec35f0626006ca6b8847063a4e14a9e88bb24061ba41b186b72aa61cec07d431d823600841af94d7108e0c4c00d83630ed251b42a68e10862b5d5454b838517750c4e326865129ad0bfe0c0950c85f7) (ReplayFast.packedGroup 6 0x4f2401a8f03006601140008fe10bda048401092ea808b00d40268f02806b00d40288447039900d67ee803500ee017c78184e50089017e86f80331f36017c7898f87243a0a0422392ff1f7a3d4c21e84dd1f923f7c26180811f5901de01a8fdd06763c0c2728fbd0bea428403c4035806a0a0403b833b1e0617dc3b6807983a2094a03bc03505023f740198e5f1f36064490e879f088e3c0c7de819d00ee1c249e04077850248747818f9b1f0e0c7c3808d1506620dc201ac0351e06437c19d8f9b00c21e7c2f492ff035d0186019805f80023f8201ac03500a21e7c9e087091f0e0c8c7d6405180663f84a5f8000806b3f7409880331cbe009401a8f9b033a058c43b886300a23f84861940300f23ef2028c033087a011e0ae8e5e806b00d4022d4bf1f7900d6019840d00023f8414d8b9880675e1c2248f9b008a3c0c7de844f1fc2011c7c380331fca1e0401a40339f36011478180470bee00cc12b80950415011e022805f1e0501160438449008a3f9401f94710caa2e12022c44f1fc21124017864305323d4c7cd826300a23e1a000cfbd1cbe009c31083fd1b3e1144022897d000223a447988ef024e243c43e8955008e3c0c0308717027a15ac03b8f872bba04bc37c8327006a35744e989130d9a024c3bf8193045e217a03bc97d11e621a4474890f21ba0d7c013862107fa0c0c79b807f1ea605947ee824703f60124a5d81312da2343cb72884b00ee038c11b81b2827b1884228804500023ef472f897d11d2243c0238f0300c223cc43490dd06be009c7ef813d06063cdc03f8f5302ca3f740fd804929765b4468796e500ee038c2a2823704e104f67ef8f031f7a3e1c37c8327036e1b3203fd11b1e6e0cc46df8f5280c33ef47f280610a0e3eb47ef81d704a6018e9e482c080c33f942538fdd0bf61bcc967851b0681011e0228001008e0cec7f24047808a000401e8d7b1fba3ef472f897d11de25542ef86f700c214247ef81b70e6a011ca608f87064a3eb2023c045008e0002030c171008f006c02380630581011e7de81f31d62048423e81151fc5011631084511f7a0114781803d008e3f942718d7b1fb9011e01e84db243a266c2fb8f1302e621ac7ee892d003200548d384dd053e4f9c7ef8047003647c2023cd510e961c1429c816f1251011631084511cbe3ef427784e51fca3f7425388311f3605240c88f87008e01141998f5280033ef472f80271f3618840c8897d11e621f443480611e06067403b83a50001018631084511f36397c7de897d10523d4c30e806111d2243c0c88027007a04f47f29471133617dc2878fdd1e2621ac7c393ab282a146c29f8173003204e445f89d900fe0acc23441738a1e05ca09ec7810bca0cac7d640519f7a017c781813d22fe4f1c7ef847b1d6200fc028956e80bf017c017420b84163d4a0fdc85b12f900a61298fe51d6200a40a68fdf2c66335c7d681fb167e1f5c46887fb0b4e0a6c7f085dd21923f7427a963684a7129c7ee8eb104a63f7c27085f7029a3eb40fd82910a16443a148cf19167e0c8c7c34253894e3f742fb87a30a0e25148b793bf1f0e3eb400d8fe306462cfc2728fbd0082105c23b8fd083a33ac40e98fac839b3f742278fe5039a3ef42f6829b0eda3ac467f88f310fa37e47d641cd9f7a3f7427281311cbe1dac7cd415da8063f22075c28104163d4c14980471fc2397c0ce80251f0e0c7c09794bf09b6058c43b88631a1601e621a8fc8808f3f8472f819d004a3e1c18f835f025e05347de85df2186357427284db217a3f947ee8707008a0cc402381a11f92146c8cd94050eee501c84040479bc614a49f39405094901167c3831f025e3ef486184db029a42f40ce8d5d1fca13947ee87071f5a13ac0128d9f008a057443a8877024e218c46483050a8e01e41c586171f92040c3bb940701d644a47754045833a009418f812f03a207340e9804510c2219409388cb060a0e2c5e58388808b01dc03c8045008e2232105cf87063e04bc14083330416397c012819d00920c4c430807684170a747f08f870416098c7f2420b8c420d7c12d829f04163e1c1998281274e3ef43cc8252841717dc1488f5305323e6c14e828109b64e9c7de84e51fba1c1c10587770e99082e7de8fe10bbe3e1c199860304162524317420ba1ba082c129c43f1f91083e45982ea835f32941b3930110d60d5a02fc2991f3606bc14e8299029a094c02f87090bee4e9c2838d512826006c04382e32611017e3bb82911ea60a747f0860305323e6c1408fe5065a083c02f8fdc835f0a74148829900663f7c1d08777035e3f9419681b7089246ec7de41af835e0e961948fac835f462c7ef81af1fbe0e943c78e7b0e8d0e967d681d711562d246c38b432a063f8a0d7c01b0e823eb40d781d71fba138459f43a1829a0bdcac3801b1f5a0ca40eb892e84a70bdc2fb95d6841f13cc0d741b78fae3eb2031c2530236021c6d5806319d1065605d80bd14e9015602a811b0122006c2a587e90fe219ccad482cb086e112c2568c29036e083c48e8c0915a6065428b86ab0d5a01ec5448bd923ba30f2107c11b0122006cad4853d2dfe021665683a70d5602120dbc2cb089610dc02a81b71ada14f20dbc54b00aa1fa461480910a725bfc8c0418993e60d8a048c7e90fde02441d081890d1e1a5c6b681b700aa030c33995a90a7a))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc2c78f5f2072085c73940858612046c3b791250a722094af1407780b2046c165968f0d1e1fac21b85ef010e173438187390e0e03d429e809f099a08440c6405980ee0b7403b848d00ee17cc08d8055168e021c16e92a9279e0164a4790c080b301dc2f9811b00aa2d1c04382dd255201649e7890b0dce16646a3964c80b314e403b8055023617ccaf086990cc24f3c424814f05ba14d4295810080ab01dc02a82dd0ca90156056805500ee1a5c2bd805910861eac3b28c9480b301dc04280ad060610dc22080550d1e10e434b857b010e152c8c094d7053e348413682dd049a34fc8ef94332dfe359402c853d249a1462042c0ad00aa11049e48b7480ef046c34f801b010e046c34f80eb279202b418195a90a760b2c256810f010a102403b410f8236110425685350d3e02b402a84590a9658bc53a89ef204e13e40ec40eb8af602b408d80eb0d3e015408b40eb82361a7c05680550a96043c22080eb047a24ac9e4860f2c5d043e056857b01d605c417b40ad821e021c05686fa821f021c4d18441021d02b62bd808706260c7c4d18441297e2c7c056431f86261f9408d87f1063e3c8c4cb8a190882152c00783af003615ec04381030d1a4f0c0e484db069a240218fc8f50626046c3da87f10a96003c3f283af003607246ec431382365262185c11b15ce2d840a98c74860b1ab4930430393d601540f1418d831a26420eec6cf001650ba0eac1dd0396161c0ea41dd98160774552837717d107760ee8c1b245e15fc8b241dd94ea07745528905127a2394b358c0a85c7006c53a41d5981607548e841dd803630720eacc0b1dd22fa20dec1d51e21057611880bb02b9056e0ad81be80af015c00d8585037a288c5dd81dd152e2eec1bb8ba0837b015c2b583a9037a1614a6f96c10c69015e02b842c80db037c07089c680af15ac2c38b150afe33cc3dd8a7300ae08ecad08b172a0224f447286ed03362ff458640578f76015c08d868b108a1a4434a863301ae000437186d10a7649242308b091d4d015e53980571db6040c58b89ab135a14ec586819b070a124202bcb17107a19cc539823b141200843198a75190e16345878b050d8e03fc29a8b130302588c24f8809126624dc2938903219a257420c81070daa4d04254806d286a0d2c229884d0bb2015c241429d9aea082490a4291841235d20fbc7e70b39079e74a88871d7506260c494d682d709d4af48275198a338a030d5d3052100de0f381f3007e00ec0fb803f02d600dc03041f782220b020f3c16b03ee25c20b5c03f0a1e07cc0f380cf02d603143d389670316013c29d839285374f2400b86ea85330cbc77c4293904e483a148cc75077a319a138d5290b0238bc402878684c7090411f8a6484bf227489c836106f232ba129cd0b232e365a113c11b01ae00e408d94e30076089c00d93c92cae4bd492b83b9037508be08d825e844f19448a942218e8237ba10fc2b70fe5085e14389e4841717744c041fb848e087a0eac1d51bd507de06780ea80c71f1403141ed8e820c2a0efc019082106d627b81b483af20fc32741b3844206ca0e8c0b9046244f20e6c3ff076d06de1af8caa8153288405441b58442085a0d9c211169d06be31996131d4d06868029323040e4944499419b9772066c58c827529ae53ea0cdc01b17a62ee454a8909262506462c295b0830734949714173908614ec686416f87ae49620a5c44100010486220814a821f043c0904163aab22c041bc8ac882bb19fc0ef413d889a0002075c11b068502560c192228127539caac8ac506f22bf2040ca8506ee2d8a03fcbaf1ff101e6a1a8fc280ef50cc1ac407386ee303a031c2b7075d01860b8824312c5017e1a389f280a3141c0fb40478bc643744a4868328a101161938092806745cca3d88d68063346460b40298de219bc2ac400180620184018804509e63c0c014803300023e6c07584d50a523f2428d8e5f033a0094140804710c206844268293222e3d4a000c02900660a6c7f0800125ba00c2022c03125ba0112014c02900a2111c7de805f00c63f7c274921d1fc9018e02f80312b7a01440318031088e1954afa86630c6d018e02f8051088e00c4ade8b8480bf01442238fbd0052136c0188f0309de3f94383805e80c300f46bd402980a200a49158f02805300cc72f8029033a3e6c02891770aea17b43b68fbd1d62048401084b080a300cc7f09177000100a6018802909ee1c1c2fb91770e9a1e7c03040298066397c0128fe5029a45dc03188f310d223a442680011fc23ef4018843d1aba3f247c3804b02921c4c0398051284a0da47a98029222e13cc28d84d480a300c47f28fbd0066397c21e8fc90096014443c8955004a12d46cf8f9b065a1dac001812d025608c403b8227229220bc3bd8079083e039405d888c80f312d448d852480ef012c2dc86f52762108429280e5293d014647780331cbe00940288fe522ee018e2e98fbc80a3219401884f70e0e0144030805f8f3e4f02028c031094e3e6c0198e5f088e10d47f08d0b1f9100d62fb876c806300c401a8fe50a16141c022c063221d00d638b8031006600d47de80011fc2073478185091fbe11e47f193c9221d00d622380331cbe00c42868f03004a14147ef8fdd1fc217740cd8fac80533f7c78181b5005100c601a8f03008a01443398b85007e07b401840519fc6) (ReplayFast.packedGroup 6 0x3d600d8072818b01cc00d811b00b202ac03981ed00ee00cc11d8b610b0603142d640ab806601cc08d80ab0126337ca548935126622048a2801b1e862d8406081da815708eca808933228a020c0198073015612b4341897b01ea0d0435288d9072d02ae00d81a70101020e019811b01060e4485f80f519be275c6514083810e1d6c0418033047601cc08d80ab00360d941638ad3193e54042c180c59266451448a40ab818a01ca041c03300e601640f680830236006c1b282c715a632841eb8802810701cc3a0805900363e8c3fd91f11df61a0c185403380e6046c0ea883d00662fc4a0882e28067046c0ea823b00e600cc3b49501126a24c449989192296241c8a2808317ae1ab4a0b86210156032c1c68b7b02ca096c91c834681975a8c3a080c580360e3a055c62117ae1ddc1af801b06f65a8c53a87170e821cfc39c8153180a160c27884af17ee1ef40558aed18064a8464692e705524eba041c033010e020c1af8acd04ca0fea041c11b03aa08eca808931124e00cc3b48073108620f402c84ad010647cc1b787bb0f7a0dfc578408390321b0436287110ad614e429d8c0709422bca019c3310236075411d80590882021c0818395181a52a449b84ad12ba300c1378b210c422dec06288d904ca0a7c01986c50105031611d8c03164252a44988907229624d444089bb137a2f5c950923924d618c43a1849081570e541b291f317e101ce02c811b018a01cc1e48fa3023601cc1e488a9018a02ac0658c79192e2b240b1838106d62e8462e87691a42047409a8c2e823b016404380f325de257c08e888e819702ac17c80ca823b123c08e40cb80e6046c1e480ab019601640438c7515760e8c2c282432c6207840f98ff0819722a408d82f918ea30942c286ad0c4902ae03988a9023607545ef8a9b17da2b344fa944b0d4a1ab446c8bd480e7032c03980c500b2046c18280ab1f450c16065950500e503d602c8ab6819701cc08d80cb28fe03d41bb8361079610bc54b8aff15ae47444e483a7060903d6a3f811b01562eec6708aeb04760d9465396090236338435286ad11b23112065c0cb06ee01cc1ec868700b2046c2c2823b0e560e8c93e89d51c2a0d0c40387b1126618944ab809319b232dc3f194610b2614dc9bd832d09f23d02065c07307b21a1c08d80cb15ce03d4403878881eb161434394b6819701cc1ec92b880e7046c0ea80cb00e603d438b821906662a7c41d83cf23a10cce1bb956d04760cae3c3880713e908666078377155101ce08d81d5085e19fc03940f581962b341409521072a016422080870206194c21b8c910655032e062805907423e8a062c35f018a1b2410c87a3095a08f408d80c503aa0d7c02c8087009e15840658165068a00ccb3a82932915032e07a8332818b0d3408d80ab0746031429d8218818b086404383a50752044406580c50a6241443ad43a984320164220808722b221543359724874b18e402c8ff08747046c055805907ba3ed21a6c35f080d08661af80870236131c38b83a5043202aca8283c88433021c263871706be0d3408d931304320ea463a83a315750ea698995370433161408d827515d2337c1ec823b0432201c0c8434d869a09d4a828ce2874f1a9446c434d82360e9c68f834d19c10e9e575950515910d3611d8d1f06990e9608d81d507421b24a7983a5262630321d2c3a507462a7a1d2c7dd079e260a1d1c58513122024a5b43a18236075433f94f28727009c2094389850249ea1c2c44110a90e0e2208f1686ff11041b8c56b01a90d5e33f8ce2869b046c2568ccb0156103a1a3c4ad18050d0e08d80770dfa01ea182c241060a161455a432b9fea399c7e7832b1f890d06770840f18790cce5dd8a8f17622dec02b823b0d561892195c02711610c9eae7971c81cf04dc07341b1a38e3642047c08f03610c7e01e8522862f024c0408a570c0e2812189c37915dd0c0e07192148147028c55e42f785ee2cf453c836b16710bde1638a7d06c229ea163c37706ca2d2a040c92f058e0dfc04042cb841a22d417642298e723b7c11442b9807a248a158c7ed22dd09be355826e855b154427d801908c909be41b86d8847b112c00042258b0e34d203bccd100ee2dac642817126c60f4a03bcaf519a232148938076842f05c49b18efa80ef006c675402180ee016401088f4840707243de83dc83c31a0444741d980fa07820dbc8430572080a0d8c67f114e0ab20d0c4ab0001063691d81be8243035489b92be822f0164010410f94fa0e0c53940d593da03540d84101821e04045e28b9d1526192c49e88e5268e2eda087cbb717a2006c58b8a9302022e741e683a2820304040878bd12d6a2eda080ca93176e14ec0cd810f17a2040450f83850a6a16f45e441158b120682087c53b1526043c29a8bc8821f551c55384ff00365b2a080c101176d015602a87fa8203224c07a8377173903d602b922e81d71d8c38a40ad8d5620f498c40858072493a01bc037252101de02c811480bf4bbc158826e80b3016408d805f0f6a0144090947b0dcd017e02c811b00be14ec82e80ad0596017c29d805909ee046c02884ad024215ec0439025204e0a7ca6b822480bf0b2402c811b015a0b2c0288437095a04842bd80870a96040cb4787eb00361f9403b91df06120a7c04289951936350429e8b690eee03ac02f831681d7)) (q (ReplayFast.packedGroup 6 0x3c49489b0802b027c0198015019e0154385881f102e203c00782d722ea030c039879d03060ebc3b9945a8187015440f8033002a0b5c457870b0896030c08881190286031c06780cd102e203c02c8087075a1f4c14f824f075e37d42eb81470ce1030e04f8055103e203c00780871362131a04fc055002a044408c87670e1614ec52a401580aa1c2c40f800f0066021c00a80f312824a34878971d11560acc30d85d70bee093c03987690ac20d8c7c94073801e22ac04384c729ae3e4a00ac0550a5600540398059013e021c26394d7088214f42798b7c80e7016404f8087002a131c0198055102e203c1d680c30ee612b429e84f32ca601ca061c70b2df50056225809f00b200cc04392a900aa1c2c40b880f0ed21d9c3b285612236030c14f824f23da00548ce84d909e647246f085668187027c04380550ed215843b3870b00b211041b180c309e6501485840c388822dd204fc00f00aa13dc40f88170ebd020e18f81f480f722ac77e405580aa01642208855095a016401980552ca501ce02c844112fd015602a80730066033c0078b5100b21104256812080e701540198111019e046415c807300f63bf40078059010e046c5818e571f6a3e4c0ce81a480f700cc067800f00b2110403d8033019e003c4558d5b2e424b8a039c033019e031c066800f00b21104043856120a2269c03988ab038e01ee2cf913301a901ce01980cd018e021c2b09051134e0d7c08880cf02320ae400784411dfa01cc03d856b16a62dbc28c81c720e2483a03dc0330222033c08c82b91dfa033406380870ac241444d381a906be56a4057800f00b2046ca15830b1d5e16c449991451206255c3118b650cfe2b1c2429059169a114c9084073a69a020a02ac0330222033c08c82b9001e110402a85a3269a3ec42e285d10e9e157415b88aa80ab01542e880330222033c08c82b9001e0164220811b05ae14ec4248a210a6a21740dd92e311550156007853b27f1003e02c800f192601ec04f8397051e01ca007c07b013e0e5c02a800f2e0901ce019807b013e0e4402a800f010e01cc1ae409f80aa1e8c03d4083a8562f0203dc07b0106535c04f80330186020c03d94d70156141c02a40ab871e48bc2b5809f80b2110452140838066030cad4805502361d04041881f0d4a02ac10b838f0baa188404f40ab80aa1cfc041807b00660164043811b06c6451c0398947267e0622041c0550f2200cc06180550e821ce439f884300f60164220814f128e1ee43dd87bd03ee020cb8e83270c320d8c04fc4070195020e7128e0f12fd01ee01980c300aa0164220809f10861cfc3a084ad00f60a5c3dc87bb03ee048203dc055013e1d0401980870ca602ac04184ad049a0a7c3a487390186016408d957d01b64cfc06280f500f601ccad540f58e821cfc1aa8ba31a42071203dc0550066027c3a480872afa046c3a086530156020c25680db00f61ce414f80c5267e206412d873f018601641ac88bf002603d405789a7174645740d4856b16620bdc46e883d2aca24c45e0815b22960a5465a923902aa2b6a07ac0590882021c95482d8818b06cc6aa84d5002a22fa055c539013f020c02a85f7018a02ac07a874d0e0e027a07ac535018b110402c80550a7a141c5218033010e020c11e84ad0882015429e850709ee1cf412685f7053e01648c080731a4209b41ac81b120f65adc3fc8ef12a5a1a6c18c8465028a269c4bf40ab8066021c07e408380aa020c38180590bee324c3a640838f22015602c81e3095a020c02a80870066535c1af80ab00e60bcc08d809306b60d6412d801b28c602042c388dd1262452c52b835f160648e455e40838a76020a055c08300aa14ec8c0408380aa0d7c02c8083230206dc1b1408380b2006c6ea805903c601541af8033010e535c0398359013e41c426a95cb0106441202ac4ad00a9020e690910b049a54b202ac0550066016405587fb26fa15acb8683490186020c23184650b8a5d42055c01b00b2021c03d8173098d015602a8087009e01ee02c838280ab1bc40198087009e030c02a856b00f6020e2c8821280f700cc02c915105bd01ce0c581868067020c03d803300e6016400d80ab0ff615ac8e882031bdd02a60548bf88107101c019407b806601cc08d80c50e82006cad48083245e59a42c3807700f629d459f86830d5a1b82041c073018a006c3a0803301063ba41bb91d1136615fc540408380e6031400d874102e200cc02c8441010e046c0418b4514ea29e4341888e8107006c1af874102e2210c4d9858707a2072410180830ff230a4a2585ff024a4e7caa28898818b02ac019811b018a48bc07a858716e2347c54140c5815612b4019807300b248bc1bf858701ea031497681c8818b090453a85c914fe347c5b340ab806601cc00d808113663ba404083d10789020e54d923114f100ce0198a9f02362b9c07a8a7d2c361aac2568ade806700cc07a8b3d17be046c63a961b0d5612b4636403380e6006c055807310860164019856b0ff61d040b88bc10ff2080c77e4033818a02ac0418033047601cc02c9167126a24c448c8907023a080c1eb8def044247cc5ad8717228e04945e084f1068211bcb3e411d815601cc02c813503da05c408e41358156225c03980590ff61d0487f811d97823bf2062c23b0236031466c80f51e862d843968573255d) (q (ReplayFast.packedGroup 6 0xcc32c819d075508a60d08efb019e000422088a304dd056e21f844d268104263828de480f701ec5a887910f46112c17d91471d9a046a03dc7910f361e8c21b844b0a7617dc03d81090e9e085430941098e7209cc1148edf0c3e09a41b18407071d01ee0ad853b089610dc22684410f461e6c3c890ff0bee01ec08487f90f762da20adc44b0f461e44171410982b60424171c00b022e0fd20adc161042e2f040ad85ad108224dcb02840701f2433419481d31046239a084c7771df63cbc7948e471e7e3d0402586010bbe0a2431789490c7611f44268a211d3a38848f0407ba1fe1d3c17187070c2601ecb5e810920c218ea171c2171782056c95d89372c0a101c866832911ce067429742d9888a14ca16ac3e901c62222163c551283e344c2e8852d1ad258045618b8c8587006c06b42bf8fbe07b215ec0a10f864fe489b400f801e512201bc00f006d0ae600789fa856f003c18b4263801e098a154c00f149d0a5e007830e852b003cb484283801e0d2a13fc00f060109f6007879484f7003c1f54279801e0fba10ac00f04290176007805c807f003c01f426f801e4c9a136c00f0ad90586007816084d7003cbd4425d801e5e0a12bc00f05a909560078432848b003cba64243801e5be211dc00f142d08be00796b88447003c5264221801e28ea10fc00f2251086e00794e2842f003c6d34213801e2812101c00f27bd07de00791d881a7003c06940d7801e035a0fac00f048907ce0078a0283db003c51e41e3801e29220f0c00f147d077600789f883b7003c50e41c9801e28ba0e2c00f144d070e0078a28836f003c52c41b3801e294a0d8c00f14b506be0078a0a8353003c51241a7801e28c20cdc00f1471062e0078a328313003c5154187801e281a0c1c00f142505ce0078a5c82db003c5314169801e29120b1c00f146d05660078a0c82a7003c525414f801e28420a3c00f1429051600789f68287003c507413b801e29c209cc00f146904d600789fc824b003c52f411d801e299208dc00f096504660078a6681472af41bb80a282233ecc1448e56821f5724620410980165a3a00ecf9f1f2a2dd423c801c82070e6c7c240fd80164e2a07ac00b02d103ce11e80fd045e03d4161800b2802473435c8471067a006c08d93df2cae211407996b70b36093c12691c30e0e014a07ec513045d03d60058845045e480c7e5940126fa17dc4a340f380163bc411e940081e30e048ff40ef80164e1206dcf0b13a63e3a067c29515c2327c1b28c6e819b24a4283855681970cb48dd40c784ea0db462840c580165002061c44f089a01b2055d2e32686167a04fc00b05bd021e08794e90f91020e11e806c80e74c045e1406d80161baa031c00b250d017e14781dc80b7006c63c405980161a7a02ac0bb0ea5013e0ac815100d90066071880b22d222dc19a86088017068409e814b0042225408b800100161b7c37285f3003225d430d86e3044e0a0408d86cb0cbe013ca6886a10cc63e64b2294bd0bba1e042da894f129a23c44aa805509b614d4284853b064257ac3ba85d31c0a3e1202ac0110b45013e010868b057a0bf4a4e801b01222b3c2cd970b00b659149f594bc8033045c000800b044e17cc37286df0dce198c70b92b128861a8442b801905fa156a005c001022e17cc1138255001a002c371802128863e64b2282891cb20afc71a400b822e17cc12a800d0016089c00081170dc6008444a811b2886013c15e801b12f206bc0cd404f80421b9436f889529a2377c33286a104f609f48f18e0504365c5c18e970a808b194414f4037814200da021c24d049e099402f403392ca3bf200ad08d09aa15f2007c0010896015440f881700660164021804f00c6027c0078073002a4a340e1803d02da41a409d81391c720112007c09f009e010c02a881f102e203c0078033010e1da42b083630106059413c928d17c9020e04f808700aa1da42b0804306c6018c027800f0a2a042454640638086015440f880f001e018c4d885f70ed21f1a031c04f28c6010c02a881f101e01642208087002a1da42b08363124a2bec1118e39244d00560278043002a003c220839729ae3bec0558fa51f2a3e7428c8cff11d2243c39496d0809f00cc0438243019e569495480ef01e2020c0218033010e250402a8817019e4aa4ad280ef00b2013c01e922c809f095c022c5c52b29010e00a8055102e203c0198087049a027c027825d075a018c0218243019e56944a09433255203bc078860b23da29a43b98c7f0a79010e031808700aa027c027825d0066093c12684410086030c0228f9480c7021c02a8817101e027c02783ad04ba00cc127870d06a21f4c23692f2808b021c02a8817101e027c02783ad0066093c40f800f008a22ac141844300c60ebcb9092a8808b0154019824d049e027c043825d009e010c06180c51df6110400a8e4500b2405c80a8e6d008a3fea062c05500660934127809f010e097440b880f009e0eb402180c3001e05b41888be4818756a412d8087009e207c40b800f00660164220811b2302024c04082f304d61dc41a88a57043e12b4455858722ce24c41778abd037a1fdc3c191f11da9010e02a8769010e027c12e8033049e1d8c2368817101e013c1d6827f1b76010c220805919220a0400a800f020614ec9a685a31cc63f042768910813f015440f8817101e) (ReplayFast.packedGroup 6 0xdc15e8472806f018c3288441020a03cc005815f034239347e18fb31fea11cc23c80a10de2119401b8fef01565a5c151418984e60f72082c6511f4200440d08651031211cc3788105049a002c16f81958142034a0c4c65100163fd2082c10502fb11040314105844e0414328800b00223b2a082c105112a096c0d086510016035c0f284530de205f40d181950312065453a86510c8a090c0d496b5044607220d1c0d70ca23ada0bec651001643f2082c44d00c502b6a628fb280cf1afc338404f809e088202dc05b167a078405d803300ce31d4072883d0449016e01984890052019c63a801b18f2016c08d867f0b0a424a02dc05b18de00cc24480670b260a0a02dc05b03c2019c63a8033157603940568ed310e2258458e40ad820a31c40f08abb046e019c63a80330d5620f4a5280ad1262114c8a58907128610640ff951f18f216043128bdf034609d44f38c530c624d840be84c90996356c18c96f6834704140d141ff806612240338282820b04146398abb03c208dc0338c7500661aac072883d015a52942298935126224dca8f891f120e433463c89431da61604312841b17be07fc25a851d253e4e3c62f41ff972a00cc0338c7503c22aec0c08237091227344e785490ec2149413a8c530eba03041a08277052d0416019848900ce14fc141403398da04140338c7504ba00cc61286ad13ea0802019c1ff167a00cc02d81e117be02f40338c750d0609743e592810b0a0a1c4999099115a0ee444182d2806709740338c750002080433f858506561c5c13f930f051e00ca13fc25d0b0a019c63a867f0656078491f85dd250224dc8668935123e22044fa86a90d4e202455d883d139a273c5ca807121a63b4c05880b7041203840d1819f04e34614292420184e631e20ffc27300ce31d40f08c79022a2f7c0ae82a8820b09d40828c6d15760dcc8c0837d29ae0d7ca5489351262247c8a581ff18e24e0c38f840102fb019c63a817d03c107fe0338c7503c24234a76825b02f905ee314817a820b31b413a806718ea078455d811329522e5449a8931123e25bc8a581ff18a604142008c6f184a2c9407186ad05d6182463882a104b6109468041ff86620e444624105972a31b40338c7503c2314c082840102fb59e461241058e3e4e0c082417b9d1e5404404878a80cf09fc000820103c22aec11b848901ca019c423864d02f631e44ea8931120e00440af81ff184a40ac6f8845318e605f41388c5307ce068a138c01700160e346c541a38a7231c20bec1e1157608dc0bd8c7913aa24dc86680e5148e2e520bdc01b0401019e100805b03c22aec13a820103961b2c03380110b7a041629a8c7080cf078455d810500ce09d410081cb0d9627344e78c6f0022161407282370b7a38bc13888090eae1d5433c8685061a563a082cabb04ea52a449b90cd126a220441c81e101ca000410081cb046e27344e78105016202dc00d801118f24ad40d1817d02f61cbc22084db04e254a4226874b08fa39fa100c20104ea2cf455d81e1034231b4a548937017643349b8420184e62cf40f08c7904021af435d8c6d26464a54696893118be114c493853b0b461b6c302420198f220cc55d81e101fa2e54038820085534b9462f428798ea31cc63c87af03c2100c6128283247650f425280ff0d8e09ba141c1e118e631d46368455120e24c4428420183c22cf4100828303c2039413f4283967a56a463a82830b0e459a141c937219a5c9c0f0427f834231b213ec33d2d6d09e6734832f1c7909ce00d807b108614ec0148d0c80f7006c03d800084cf291c080405584620152054ca210151095e28282f48473002c8e142298f360ac2111c00b2e350846005944483ff002c90141e980161ba20e8c021119d06d610881b48307002c694415f8016595a0adc28703fd055645c8238808f0a1c02341538bc2406a0a7c4930fa1050e277876a826708f4220806c819713bc70940c1871a010a05fc67f15cd02e61f4833706720b2a048d76d0265014624b849c8053052c0a9800b00521fc49e4827d0dcd00a6014800b0a76095a014c11700b2056c00d811701ae00a402880910b06030475a4091822e035c13c961480a300a400d811701ae002cae8845902b6014403b8183117200040df811b01fe07a2028c00b004219cc2bf8f9f1d6a065405f81471bb60004b0686ab089a10dc7318fcd05122bda014c029001609fc0108161022e11643f482bb00a230243bb814b003602442b580d702b61f2c2d68933126e451486682f70172074475580cb1d7500a600d800b04fe00840fa811708b21fa415d805118125a8c04880d702b60aa41118029028a053c1b581428053000400581610ce6046c21b91dd1dc204d40c581552476428c07f930f01823a54014815f06a5056e00d8117001619cc0ea8a7502b608d40008ee1086e06a42f9828282b7000421b801b022e29d4118800b03aa19ccb39840f1dc224cc481815b182206fc851827908a6161c242415b822e002c0ea801b14ea19cc41e815b02aa160c0ca82219316081c69a415b94ea08c4551883d081e00047708aa1086e2a648518453032a2f6a0a9c11700b103ae11082b906ee0d940a94033888210dc0ad86531bca14ec07f86c7022e4c3c9728401102a093c91d96f504ce413c15982d7049a1e8432084cf01d60c7c1149227019e)))) (q (q (ReplayFast.packedGroup 6 0x26e48e680dd21e230ea03acf6f09ca3bd2036cf671dfe3e147df83230736039c45e88d50cfe0f7a026c03900da0654005803300f203ec06c807500ee0b7401382d7015e124c026867f08f232fc0818f6680f301b401c801b032901b603680d905ba009c16b80af00360dc4026406d80da036416e80330bee0b5c01c806781aa014e00585a30b36219c3f3811b03ee080c02980671aaa1c1c57689e880db03640364075a97e0b7416b80391f4e009c05781bb08f2065400d804d801601dc13d8001023626e40c6403380160b7401382d7015e013400d803300ee09ec000811b247606fc039c0e3012100ce005804d297e006c0e582d705ba00fcb1a85992d2e01b408d844d091203dc88c90cf29125cccbbb83ab02ae0674b34803280db0b74984404da97e013416e82d700da01cc0ba8af916da00fc66a83ed191101ce16e82d7009a01b401c81950b425d240dd406d80721fec9be80d9015e07dc0ca82032ee234fc0dd81bf001615ac03b89b904890136005803905ba01349be80d901a6065404d806384de4c22026d4bf007e5762022c2690bad0106005843702363ee4244844b00f100ae013847d10aa0b1c7594027804a399c224802a804b00940268026804b0094015c13d004e399a012c02525ba3faa012c13d1cce00ac0e88ff5086a3f3c1ff80e91eb6180c024824712d23fe42ee917705023c2c0128db102621bdc27388f90a3a01041a7884b001209843588949122e341c6cb96d10efe1ecc9614041805625a47fc86f7027a399c78580410332064c0e88ff5086a3f3c0748f5b009217748bb828111ea00946d8808b008a21844a480751a0e365c3bf8063011a025c75c82d71ee9018e06f86030092091c42c820d12b222d436b97151a9a0a9c8b540458dee1774426890f03f624ecb68865708b6122429f846b1fb1010609e8e67005607447fa84351f9e0ffc0748f5b0092091c4b48ff90bba45dc1408f0b004a500c430884d21ba243c49d93b31b7e12241988041138e022c0228feb0dee139cb6881fb083a13047ec4045827a399c21a8fcf07fe00ac0e88ff522ee0a040748f5b048e012478580252806218486e8dbf066201044e3884d27660614a5d893b01da25a47fc85dd23321aac093919b0ef212d488d852501b62484152820e808304c40978feb22363e3a015c13d1cce3e8c01582891fea111c013402b827a399c7d180270056111c7fa402b80823c2c09e8e67033a009421a8fcf280621a44a8820b10423fe2013c027047a3fd2013c00b008a018c7e284db004e215495f84371f9e046c0258489092e24ec47e886900560b1c7f584e31ff208a4008402b9e1639242728d0b1fd6129c7d140278016136c01383fd007e087c78581ef1eea139421b82491fd6046c7e7802b2e6612240258fd91f1e50d404c812f27dd018e26d8fc5170a4204160803f00723c2c0ca84e500363fac2a88598808b002c7e28065000210dc22585cb006f122408d4013a65638da008c61300e609ccb41400b8026004400580370266184201bc06d0882004c00880a28027068400986f129b6004404f401781c2042a008c011089a08ac0364011847a004c0368017072e0044326829b002300ec00884db0026002c36580371caa3e547d185e3072623b44a9822705ae0b247b18f930cb61a2401a8fa4806f004ca6b40118076004407985a30022002c06a80390329004600580111f2a3e8ca7a8083002239540d08f95004e002c7d181cb01e606ac77d8f931e2e44dc0158d771f3a054c7d2401d9592078c0388ba080271944031815f01de004c0798017003a00dc04e80c3008a089c16b803f04b64d0c3a58011086e14f416c96ff1a3a06f455c409d803a018c009801701e6002c06b85a305ae00e4a5f803f032a1d2c2ae89d0806f00740318013002e089c16b828f0a210076009803f0186004c01d84db003a095c26d801d00c6004c00b80f30016068472693f90241007601b809d0022007201bc013044e011400580372922018c00b80f300ba02740e580111c523e5477d81291e7a45bc581409d8026089c01c82d701e619440af800b01a6065404e83b3115606ea009c17d0026002c0d080a90de2425c14792270026068405486f1212e09940c191808153002c0be8854814b180c4c6401380c611040d080a3001600dca48801306be0a0436586f1051e02a4052800d04b217142fb84631c9a33f4af59697078e514495f894f0ad623c45798413059d029605180a500c610dc009865102be002cac4846701fa4fe495f89a101564d8417240a98346028a052c0a30026194406286bb2b1202940778063108a02a400d81f5023e10dc35c9061020a03d43d193c3036a58aa051c00b10a9004e031800b070a030c022865101de057c03181a10146006c422817904da0c2450d80a9002602940b381f5023e063c29e8105908a002c13e8ed88147018c22081c9108e20b40d08453014604120e4c17d020a00440618651008a057c03181a103d25624009816702fa0414052800d01de02a450d86f10016072429d81f517ce0784127909d0729078632881e90472445489841c9801652fcb6441a38016594a051ca5704261acc05141058016489a051c0a3157a0c4c56f40ab834215441568e4d0b3100de0318651001600dc75b8ff508fa0a1201bc651020a03cc0058ff50342) (q (ReplayFast.packedGroup 6 0x43c7d9411b80ca009ca62810f8bb60436341825281973bf41688e9480cb01948d78110808b3ab41688fa8801b032c164909d0bee1e6c11e87a3295a4bf412c829f001a560c49486130cda011456e40cb805a052c01380810a76032a082c53b00ed034633980f48103020433981051c7e138c01580f481033aec1688fb6805b00a40138081059203440408273005904160f382d12911040e0a58b84810300a4081801b0592020400780db0d06009a040c5f7059251ec03d8103029a006c082802127fa0c1c04082112c5d0416164947b25fa23d484e8105051e0872082c2c928f601ec081801b23120ca410983e50101040e1648105021a01ec0818efb00360b24a3d810f27fa0c1c040410f85920434a3d8e9511ea3bfc23e8026821b2c0c081c01b059200840818027021a043c35a889a821f008401b8efc821b008416481031dfa009c168889b1a2e3a52081c01b0676040a082c01b21fe040e00781708203000c8b940fb803603ec67180fdaab203ee1af80fb003603f4080805b06f62eec03180012ce624c48a5844d0ca6018c9c383fb25663112080c0fd0036329c1b2805b01fb0e041bb836b01fa006c62e40fd81f603f44208029004e006c4f089df17421a0c5f680c1185e055417080f9029602bc12840fd803601aa07dc01b0232101c00d811906ee078a07bc14b257e00845ba40f582964afa04bc01b012d03ce33f802681e350f409f400b8016099a077c00b021d029e00580a681db002c15b4077801601da074c00b02010186005806081cf002c0ea40938016024a06dc00b26c50226005808881b3002c0d640d18016034206ac00b0791034e005827a8197002cb6f40c980160952062c00b16a9030e0058ad2817f002ca7240ab80163aba054c00b03e5028e0058b448143002c620409f801630aa04ec00b1561026e005816c8133002c0b440978016051a048c00b16c102360058ac48117002c64540838016337a03fc00b19b101e60058c4a80eb002c09d406d801604e2035c00b192d019e0058ae680c7002c670405d80163132026c00b191d00de0a58033065e00d4013400f80521fec007801b006e009c02688f5145901361688ee9048500de75d8ea9065e0c9474a94631d4900d677f847d1d2900ce0a58fc716060084013807f000600e410d87cc803f087c5d7400380060b7401c801f272e4df400d80d301360654005803b00c5007e16e80330006093c000800b0072006c0ca80d30136046c137959d15d9000e00082dd004e00ec001824f00660b5c01c803f003e3e9c0dd8479032a3ec40e58593006e44cc2e88d511d85007e00082dd007600cc16b800b003e009c29d81a5005b09d468f805a803f00fc00f8eff06460cbc7c28fc70a76561a00fc039007e002c01384790236122426d844b089a10dc27e801f0a0e0cbc029803701ed007e283801f00a5001e00580bf15d50016005811a800700d401982d700720b7401f8027009a000c58191770eda0da402f85d900025e1c0028007065e3bfc07b8479006e3c1a003c02709b63d947d38fb31e96390420980670c0623a46a184f31f5d001601f8b032f0e00fc8bb8fc71606017c7ae83691fee3edc3b685d90066136c13c815b12f9000e01d804d05ba009c01982d7007200fc0018eff01ee11e40028f06800700d402682dd004e00cc16b8039000e000c7e3801f88de3f6c002c0370001000e01c804d05ba009c01a80050faa017400f82d70066000c06480a1000e00b42cf400381a6072c001405d80d6017c0b28ba08007136c7ca83150b6e25ac43d8003033a00bc72c402d80163d9c7dd8099004e196c29f92e32612046c244845f11fe255471890711f7d007e16e8027006a013400287d505ae00cc003801f0b264b8c0fb86cd0de60c6200fc03905ae00cc02682dd006a00140038027000200dc237802d003e03242cf401f8016034c0e581eb03e2046c0a98fd30292516c00f86a3067e01744ed403781425c4c0ca93430b2607c4b879133028214c42e890510635001e005802f004e136c003806d03fa11e421b803709f901b67e08e591f86015c0b2828900be3e52003c44b03f9001616e802700660b5c1648fb700da3ecc2238fa7021a00e40358f931eca00fc77e84db089e15ac7d38d8d015e395c0ce85e10726050c06588e9000e0014095812d11420aac39b80e304620b6a036c2dd004e0b5c7b28fb7007e3bf4019803b1f4e33fc474800100ce13cc7d784371a8618047d44067821a009a029d20f05260a647c8404d80661a4c019853b006a00cc26d82d705ba00fc017899316061db42e29177004e00740ba852109e6013416e8175004e00cc16b803f0592072c2c98ec322661f54251404d80b6535c13581b901e214bc7c9403385ba0b5c019804d003617dc01c8001297e0654033404d80da00cc02693d505ba4c240058033009a01b42fb82d700720b7402980c903d607c408d8599085648ec07d87a30f361e448d3939713c60042026c033009a00fca5f807480db00cc07d804d05ba009c2fb82d7007200fc164922100da01d609187072d0501b6050856b0b32053c06985510396352c03a807900da0e6c041407580ea3d9a041c00b015e330c0db8833000234d48e680dd01c643c461b407981063e12036c06d00ea01e41cd80839f12139477c4079815e19fc0d880010122) (ReplayFast.packedGroup 6 0x488c49e88e5005a0164027805b008e2e4c0eb83aa80b300b40239223127a239402d8ee704e6535a016c02d002a016c917835f0085014e3a2873d209d00b60168047244624f4472805318ba006c59c80150052016c934804f18a100b602d922f06d60db40168053808e00c601480f2805b09d41398ac8802b00341e280110a762f8a008c047001a15fc00881c5244624f4472801500b62b34773401580b615fc023800d00220714911893d11ca014c5ea803114ea136c6ee8ee706be548413a827307722a6ca25876904ca005431e800d00220d7c0ef8a9b17da15fc02381c5244624cc481823f09b600a4057822d1b6a03540ce84870656138c79d40118afe014c023805b0482459c49e88e5002200b40d38a571dcd00b6014804f005a006c008827500b6016415f81e280b300b402c801b002209d42bf804700b609048b3893d11ca3b9c1af836d008631743ef80c680b3004402d857f00ab535c917401180a600440d3827303c615fc023805b0482459c4998957005200e415781ed077a2b1a008c2730afe011c02d824122ce24f447280531bba3b9c0088c2f077a308c55581d706d62e1c61080290ed20d7c0ef8d210093012401c40118afe011c02d824122ce24f44728ee706be377401682730eee00a4008804300720abc1d580fb06d60ef462840118afe011c02d824122ce24f44728ee71bba00b413984db00222e4c1c083aa80230d7cafc880d103200443e08de4805b00c402d857f008e05646ee8053165a09048b3893d11ca3b9c02a8029005901561af82752ac20db458380431671014e2bf80470d5a00c426d800d0052016c120922f23a2459c498914b00a600640ac805500b20ba202ac25b06be084c31f80ea8033459c498914b127224f4356960728de20f44dc8303226a45ac304808f073a0e7c16a83e10032065c3be838b118e36fa029c04700b609048b38931229648bc1af800d038a014c56640318b0600c413a8055046a011c8b381cb001a016c8e896b504e608ec4f089df1026122a02ac03104ea016c02a8047034e22141398c2e80ab016c01882750b06072c0148055006209d402f827303c5017e02d8235008e160c8b3893d11ca08ca02cc2a1007101566ee8189005b013c016401780d2005a029c6ad060651ac9378608809f0abc01c403180b631a402d80310eee160c0e5800d2ac2013c0ec8acd014e000410a92d8809f1ddc0278053039603b2029c35f00864602027c05b2ac2556411a80470b06459c49b90cd001a071454e8055009e10045f0404f8b06011c41e860701764c0c02689c11386013a018c03118d2016a018c00d09b6072c2c187770b4600c43bb805b2ac20d7c0e5804700a6078c12f86072c0a562c0218ba080a71c841ea89c480631d2c14a80d700623bba026c0bb0449011e023805a8093093c12682b4808f02344208099047e347c13a8047011616cc60f8935126224dc49e80e9123e452c866840711ca06044208099047e0d7c06180d9013e379cb3182d5015e073c13980a300d60184082809901b2027c07184db0c7a096c30482e710120a8417f92e30099011e68f853904e900f625b8204807704f472a403980060b7a017c02f19c60474041803916c600ec99b8c42807700bc671811d010600e45b18115181a05746ad8cb8807300bc6718263010600a41ab8585250224cc49b890312ae25749558c430072164c8498005007602bc24284532de6428c36d8429197238a43f08c0c807700e42c98083023a00bc6718263250224dc4ae92ab188624cc4ab858506ae00a477680bd181a356c65c816b158d00e6041811d005e338c1319281126e25749558c431266255c481858519a600e4664923308a643146068d5b197205ac2c54039810600bc6718263250224dc4ae8357107a1b5a017c11d0106016c00d8b630c0e161c621802f038e49740b78c0c805f020c41e811d19722ea44e540198d5a038c1f480b9003100b613988aa803b055c28f400d805a0b2400e803f00520034013803d231203448798509173e3a0a016c01d0052009c01f80d10a120074789835f059251c40a5803f0052003401380810a7a442c1b3401d8296011c0148e3f008e00a4164801d00ca15d4056401d805200743438026803b00ec0a580472bd6177c01c862100b2104c474812705920124140838902ca46241648e09066200bc01d805f003a38f473485bb1ca50076016805300390166b1380810042009a024c5df0296011caf5802d0592104c475894b00b2009c081847d0d0610dc6cb8eac808f0b249e480270076052c01680471dfe3f1c7d3832f01a9011e08080cb051e0b24a7091710bda171414093c9004e00ec087810d1c7a3c24779889b0092011c68882e10979043e1648e691fee3d747db8049008e344416682e1299e3dda086ccff11d6252c47483fd0202032c14782c922e217b414093c9004e00b410f80d5065e3ecc7a58f650c06341c38d8d2e81974f24032c027007600b401c8fa51f262c0c3ea806b03c601167bd805a807700a401682c928f600348b780f4807300a411e802700ca0b340228039059200ec10d821f1ece11bc7b5406580ca009c77e8fa9027a3ecc2ed8e5702220432032c437000101160138065008a10dc0814065804e032c0fc8065021e0b444d28e34821f019472b84491459019601380650236))) (q (ReplayFast.packedGroup 6 0x345eb401f8502007a011c53b037d007e0038019003e008c1c0809c8047101c003401f8052009c33f8023000e007c00c8f7b07022ad2011c2730036001c014801924fe48bc2b58052803f001c006801900da06a408b80270cfe066c00d81af23d2004200cc007009e2e3c00d8b0500ae47441e68010802f001477d400981ce147c5f9883d26fd001601f8005005203d2002c029007e040c28494bf1e2600fc09e8029004e08f42e1948b000a0b1c21b824b0912358400b94910032396475580411f7e3ee401188fd11ee1c0409b86010096002449f80b1016619dc33c809700e90066014823d004e00fc00b94910a123c4ca45824b027a00ac23e87011c6a3ab4300804b286a353442686770cb6252431680771d460a04271921d003d005e7e1847d1d6d002e0a59226800f002c13980068017002c29d80068017005c055802f2b5200945bc85af126e433401c801916ca33540058aea803300bc01280ab2b522de42d78937219a00e400b801916be333c0058ae48033005c055802f2b5200945bc85af126e433401c803116b600f4229803b003100f63d7854f040e3b4c53e403bab5216bc0489135165e428c20c803d084a2d72018c0ab005e56a40128b790b5e005c49b90cd126a220401c803100ee2b840388ed31b6a08240cf81d30cfe3852018c0ab005e56a40128b790b5e24c4493927508a6580c00b8937219a241c01c85770972002c033899d226a00c45718adf155a10948514031a6e252e43e7894308ba02d40e6400b80e20a74148800a805f00bc0188118805f00ec0128039001a59cc4988937120e249c8668031181e00bc66e886d08aa332c91b823f01564a0c65d95f915d61eb476982070a9d00c6018803b804a02ac031807f018a00ec229809b0072011c8698066808f00a405785c28077026c11f9375126e4334498892724e6081c0058066804b00e401d8025005f02ac0318119188a1abcb394025805e00a401280470cfe026a023c02f005200ec012803900e2019c055823f0b6644d4077403b805e00e4006803b02c2070c08c8d5b03661ec404d81910786004201dc23f00e22bac0338a9f1ab62b643d883ab032100be01c8017047e00bc0319539126a24dc44090cd0216082401d8066805f001c00b9673126e433408380af12ba24d4440976f01c2082406e8039008e02aca5c823f016e00bc000800500b6114c02f84810cfe2bac01d803880bf1614575803b99020042017c0af005211f423d9609005e1b5435280050c4e016c24a805f127621344748413000a00a409e803b019a3a4202fc13d1d01011e00b8029004e02ac09e80ef0296583c07c403b827a48cc2208e910aa23a32017c13d1d11005e08c80310135001e003803b0072005c0178629070e044c23a81730e4e004200bc03b107a001c01c816115d200544ce899f15c259cc31489371d1e1e1486686a70d521c643908725002e2244575857f003629f402693030176037c037822102a20022003c02f02c200ec01c80070c520e1c08994a10a6a0492003c02f007600e43148015008e001c91f40478b0e161453e801b15d5001e29a8007007619dc33e899f133a00540178839007218a40b08ae32ce6505c02387850eb224d449b86a90036021c48f90cd0b0e013498180bb002e082406f806f04e20882017c161007600e4006811d181a2ba4038802f19b620f408e88510ade4c0c49891351b6a48545b18927188602bc06e820701ca332402d845324e64a0c67193331971016e3638029094a428c064843b0c29014e07a800301ad00ee041809b007202fc0338071072e00ea00cc09116ca2d6400c8b5e8073015c01c8b0d0036016c5dd80e903b6488c49b895d2556014c0788b8880b72eec0298bb501d2076c911893712ba24c448384552556017c5d84053977603a40ed9223126e2574029805b25562e246ad96d480bf48cc5c44059800a000201cc039039601f402940398052016c02f803880a7016c01480e903b608fc01c805f1756016402d80290072014c02fc05b059226d44db81db01d20abc5c480570129016e0068b7a80b3006c5dd87b10321014e5d580e903b620f44e58b0c809f00a407980e88033006458e404782c22a3c0bd8ae8808b09cc0a5800d072a00a478b8085244d00662bc8960802b04d400c8145008a00541398186808b004410994fa8033005400d8186802b00a407980a880230054139801104ea016c68f81dc802b00440238029004e19fc0f140118022006c023801500320114039823f08fe3b82022c58716590066023805b002a011413a8d1f003202ec4dc8aaa8033005402d8047245e377411f800d00322cb2022c2730023005402d8047002222143038c2e8023004402280468023004400a8047009e1ab429d8a56809f08fc023804f13ea2d22027c04f2c0a016a027c015047e011c02789f5185d013e02d823f008e003400c858501fa2b22008c015047e004402381bf0d5a013c4fa8c88809f0044139921704e9010e35688b512c2182436c825b0c4200b609e829e802b00b402780010086001407f8015003615ac00880290ff6014cba040438052011c02d8015009e009c0168f7b2c0a0d7c3ec804300723174157836b0755013e027827300b600b4203805b0b0a015c1c08ac8809f011c951805b008e535c773402d80520054023805b1bba) (q (ReplayFast.packedGroup 5 0xc97e4005800605da000c003000a002c000843700120e44253936128f60d7c01d853c800b000c00880050066002c01080270012052c1af800d0cba1c8ca79801b0586003c017400980060014005835f001a00441c687a30a7214ec019851f00120cbc0ab84c48017000c0068011000a004c1ca8029160651ec00540138006004c00680110a76005400b82c50b52301200ac003002200a40138013001a039c33f82188027000c00d8044800708f40028117002200740158013000601ec2fb80232d421d3c38381c1021224a409e8027002a048ca1c805100b100560128077019e034c41e801900290096012801e8057004c3d18003822e0074001803d0021008e29d8012803b381c009c01d00260d7c011825b0426024c07182ed073222d200ec01306be008c00894d7003a42fa011c02d0045004e01c80050026006c001814b0056045c013802f805e00d2009c011072e1efc001813d05020e44198814b0056045c013874b006600dc01a8001086e3ecc0528fa719fe23a486e80131e9500ae08b802b006100f601b8a2c80570014001802b0077141c07b402b80221efc001813d09b6045c01380331cf200dc00084412bd63e9c7a5802b0ba500e608b80318006002a00ac0c1002900761328014802f007400b402f842e036c7bd8bc080573ecc0ad8e56804b0dd4003402382ca007e008801f000e0ddc02b922f000d007e01182730052007a011c00700ae015200fc089004d00661cc8042802b00c43e5802f005600a400a801f0032008c3b4838d1a42077c0248024804700c400a8aad002a00440158c3106ca05fca4d80228063005401e8c44802b0054018803a802b00541398011007258147bd83cf06ee2ad200ac273033614ec01f8014807300e402e8273007200c402e4039813a00e401fc1bf0c9624f44728040807314ec015402f80761ddc017803903360174622803f166e2ad407d8f7a807f0eec4d94039805e1ec401f806d031600e41de8190807f08fc01f80a113aa24f4472809d00834d1c008403f847e00bc01f83bd2c0900fe01787b12bb6064201dc03b007d00be0178c39007600c4017c02f04e630ea017c011005e30ca01fc02b189d00f61398031802200f4018803f10722ab4a5489351102006c59782f10412013201fcc43007b00fc00d803d166900fe00d8d1f14ee00f60088a5729f500ee0158c451a3e2ad2018c1630022062c1bc803129f606ba018c02b0036066a015c02b006200e6120818a806300ac0b1801100da4a0449e88e5121a062a017c3cf257100ae0158ab3188601e4aac8f7a805700ac04e8d1f014100ae11f801114ae513440489f4804b) (ReplayFast.packedGroup 2 0x1001a00440078007000620fc004800b002a040401b83f311be227c002801702ca096c145828d0002003400f8289003201c400940038006039a00cc0030a3d005e0018d58802b000c93d4013800608ba007c003150d002e00196748013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37996 : (runProg 6 (evenMask 217) (s37996,get4 s37996 0) p37996).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h40 h48 h76 h82 h88 h90 h94 h96 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s37996 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3233 63),(R Z7578 u94 94),(R u1 Z3 1)⟩,⟨(R u15 Z727 15),(R Z4746 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5362,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6572,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3434,(R Z7801 u40 40),(R u100 Z177 100)⟩,⟨Z970,(R Z4914 u76 76),Z970,Z970⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5566 u90 90),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2768,Z6854,Z2768,Z2768⟩⟩,⟨⟨Z349,Z3671,Z349,Z349⟩,⟨Z1181,(R Z5056 u76 76),Z1181,Z1181⟩,⟨Z2171,Z5968,Z2171,Z2171⟩,⟨(R u49 Z2932 49),(R (R Z7087 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3878,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1411,Z5202,Z1411,Z1411⟩,⟨(R u48 Z2360 48),Z6344,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3086,(R (R Z7489 u24 24) u88 88),Z3086,Z3086⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3258 127),Z7648,Z35⟩,⟨(R u79 Z751 79),Z4782,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1788 u36 36),(R Z5418 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2647,(R Z6642 u40 40),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z227 65),Z3517,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1023,(R Z4944 u76 76),Z1023,Z1023⟩,⟨Z2024,(R Z5603 u96 96),Z2024,Z2024⟩,⟨(R Z2804 u102 102),(R (R Z6918 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z402 u88 88),Z3721,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1292,(R Z5077 u96 96),Z1292,Z1292⟩,⟨(R (R Z2210 u44 44) u47 47),Z6040,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z2977,(R (R Z7121 u40 40) u94 94),Z2977,Z2977⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4080 u76 76) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1468,(R Z5234 u90 90),Z1468,Z1468⟩,⟨(R Z2399 u102 102),(R (R (R Z6374 u24 24) u40 40) u88 88),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3112,(R (R Z7509 u24 24) u88 88),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R u63 (R u48 Z3274 48) 63),(R (R Z7690 u40 40) u94 94),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u48 (R u15 Z768 15) 48),(R Z4819 u90 90),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5461 u96 96),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2684,(R Z6737 u94 94),Z2684,Z2684⟩⟩,⟨⟨(R u38 Z267 38),Z3575,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1071 u81 81),(R (R Z4973 u76 76) u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨Z2108,Z5701,Z2108,Z2108⟩,⟨(R u127 Z2847 127),Z6972,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3767,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1366,(R Z5109 u90 90),Z1366,Z1366⟩,⟨Z2300,Z6124,Z2300,Z2300⟩,⟨Z3003,Z7168,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z657 79),(R Z4313 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1506,Z5292,Z1506,Z1506⟩,⟨(R u49 Z2524 49),Z6420,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3163 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3351,Z7746,(R u65 Z130 65)⟩,⟨Z940,(R Z4854 u96 96),Z940,Z940⟩,⟨Z1911,(R Z5524 u90 90),Z1911,Z1911⟩,⟨(R u113 Z2731 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3617,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1129,(R (R Z5005 u76 76) u96 96),Z1129,Z1129⟩,⟨Z2143,(R Z5751 u96 96),Z2143,Z2143⟩,⟨Z2896,(R Z7009 u40 40),Z2896,Z2896⟩⟩,⟨⟨Z482,Z3831,Z482,Z482⟩,⟨Z1395,(R Z5145 u96 96),Z1395,Z1395⟩,⟨Z2342,Z6260,Z2342,Z2342⟩,⟨(R u63 Z3037 63),(R Z7344 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z695,(R Z4419 u90 90),Z695,Z695⟩,⟨Z1553,(R Z5332 u90 90),Z1553,Z1553⟩,⟨(R u49 Z2546 49),Z6486,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3201,(R (R (R Z7549 u24 24) u40 40) u88 88),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3241 63),(R Z7614 u40 40),(R u1 Z18 1)⟩,⟨(R u15 Z735 15),Z4751,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5368 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2609 49),Z6588,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3460,Z7806,(R Z188 u76 76)⟩,⟨Z990,(R (R Z4923 u76 76) u90 90),Z990,Z990⟩,⟨Z1977,(R Z5571 u90 90),Z1977,Z1977⟩,⟨Z2775,(R Z6867 u40 40),Z2775,Z2775⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3682,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1260,Z5060,Z1260,Z1260⟩,⟨(R u108 Z2175 108),(R Z5986 u94 94),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u113 Z2947 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3882,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1415,(R Z5211 u96 96),Z1415,Z1415⟩,⟨(R u48 Z2364 48),(R (R Z6354 u24 24) u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3095 u44 44),(R (R Z7495 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3262 127),(R Z7660 u40 40),(R u1 Z40 1)⟩,⟨(R u79 Z755 79),(R Z4788 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1798 100),(R Z5426 u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2665,Z6660,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z238 65),Z3524,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1045,(R Z4951 u76 76),Z1045,Z1045⟩,⟨Z2029,Z5630,Z2029,Z2029⟩,⟨(R u63 Z2811 63),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z406,Z3735,Z406,Z406⟩,⟨Z1300,Z5086,Z1300,Z1300⟩,⟨(R u108 Z2217 108),Z6062,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2982,Z7133,Z2982,Z2982⟩⟩,⟨⟨Z618,(R Z4116 u76 76),Z618,Z618⟩,⟨Z1490,Z5245,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6386 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u108 Z3117 108),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3316 u96 96) u112 112),(R Z7696 u94 94),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4825 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5493,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2688,Z6747,Z2688,Z2688⟩⟩,⟨⟨Z281,Z3582,Z281,Z281⟩,⟨Z1076,(R (R Z4978 u76 76) u90 90),Z1076,Z1076⟩,⟨Z2121,(R Z5730 u96 96),Z2121,Z2121⟩,⟨Z2855,Z6978,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z452 65),Z3793,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R Z5114 u90 90),Z1371,Z1371⟩,⟨Z2314,(R Z6142 u40 40),Z2314,Z2314⟩,⟨(R Z3013 u90 90),(R (R Z7308 u24 24) u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z669,(R Z4372 u90 90),Z669,Z669⟩,⟨Z1510,Z5300,Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6444,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3175,(R (R (R Z7532 u24 24) u40 40) u88 88),Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z147,Z3359,(R Z7753 u40 40),Z147⟩,⟨Z950,Z4882,Z950,Z950⟩,⟨(R Z1922 u102 102),(R Z5530 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3632,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1151 u24 24),(R (R Z5010 u76 76) u96 96),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2153,Z5846,Z2153,Z2153⟩,⟨(R Z2907 u88 88),(R Z7018 u40 40),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z492,Z3847,Z492,Z492⟩,⟨Z1399,Z5173,Z1399,Z1399⟩,⟨Z2347,Z6280,Z2347,Z2347⟩,⟨(R u127 Z3051 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z704,(R Z4524 u96 96),Z704,Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5337 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6504 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3211,(R (R Z7554 u24 24) u88 88),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3250 127),(R (R Z7636 u40 40) u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z743 79),(R Z4757 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1730 38),Z5390,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2623 113),(R Z6604 u40 40),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3465,(R Z7827 u40 40),(R u1 Z201 1)⟩,⟨(R u82 Z999 82),(R Z4930 u76 76),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5579 u90 90),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨Z2790,Z6879,Z2790,Z2790⟩⟩,⟨⟨Z383,Z3699,Z383,Z383⟩,⟨Z1280,Z5066,Z1280,Z1280⟩,⟨Z2179,Z5996,Z2179,Z2179⟩,⟨(R u113 Z2956 113),(R Z7096 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z562 u76 76),(R Z3918 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5222 u90 90),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2380,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2380,Z2380⟩,⟨(R u108 Z3100 108),(R (R Z7500 u24 24) u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z3266 63),(R Z7669 u40 40),(R u65 Z63 65)⟩,⟨(R u15 Z760 15),(R Z4799 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1817,(R Z5432 u96 96),Z1817,Z1817⟩,⟨(R Z2672 u36 36),Z6702,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u38 Z251 38),Z3536,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1052,(R Z4963 u76 76),Z1052,Z1052⟩,⟨(R u100 Z2075 100),(R Z5655 u96 96),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u63 Z2821 63),(R (R (R Z6952 u24 24) u40 40) u88 88),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3758,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,Z5094,Z1341,Z1341⟩,⟨(R u108 Z2225 108),(R Z6076 u40 40),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z2988,Z7148,Z2988,Z2988⟩⟩,⟨⟨(R u15 Z631 15),(R Z4148 u96 96),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1496 u94 94),(R Z5260 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R (R Z6393 u24 24) u88 88),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u63 Z3128 63),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3320,(R Z7710 u94 94),(R u65 Z115 65)⟩,⟨(R (R u82 (R Z911 u81 81) 82) u90 90),Z4837,(R (R u82 (R Z911 u81 81) 82) u90 90),(R (R u82 (R Z911 u81 81) 82) u90 90)⟩,⟨(R u100 Z1867 100),(R Z5509 u90 90),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u100 Z2692 100),Z6789,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z290,Z3593,Z290,Z290⟩,⟨Z1096,(R Z4984 u76 76),Z1096,Z1096⟩,⟨Z2130,(R Z5735 u96 96),Z2130,Z2130⟩,⟨(R Z2880 u40 40),(R Z6982 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z466,Z3800,Z466,Z466⟩,⟨Z1382,Z5131,Z1382,Z1382⟩,⟨Z2326,Z6168,Z2326,Z2326⟩,⟨(R Z3017 u90 90),(R (R Z7312 u24 24) u88 88),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z683,(R (R Z4380 u90 90) u96 96),Z683,Z683⟩,⟨Z1514,Z5311,Z1514,Z1514⟩,⟨(R u113 Z2534 113),Z6456,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3188,(R (R (R Z7539 u24 24) u40 40) u88 88),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z158,Z3397,Z7764,Z158⟩,⟨Z960,Z4902,Z960,Z960⟩,⟨(R u38 Z1931 38),(R (R Z5536 u90 90) u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2750,(R Z6822 u40 40),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z331 79),Z3639,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1167,(R Z5035 u76 76),Z1167,Z1167⟩,⟨(R Z2162 u44 44),Z5874,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z2911 u88 88),Z7034,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3861,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1403,Z5190,Z1403,Z1403⟩,⟨(R u48 Z2351 48),(R (R Z6294 u24 24) u88 88),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3062 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z712,(R Z4544 u96 96),Z712,Z712⟩,⟨Z1619,(R Z5341 u96 96),Z1619,Z1619⟩,⟨(R u113 Z2573 113),Z6536,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3220,(R (R Z7562 u24 24) u88 88),Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3254 127),Z7643,(R u65 Z28 65)⟩,⟨(R u79 Z747 79),Z4768,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1765,Z5402,Z1765,Z1765⟩,⟨(R u113 Z2634 113),Z6628,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3501,Z7839,(R u1 Z213 1)⟩,⟨(R u82 Z1010 82),(R Z4937 u76 76),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2007,(R Z5586 u90 90),Z2007,Z2007⟩,⟨(R Z2800 u102 102),Z6891,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z394,Z3710,Z394,Z394⟩,⟨(R (R Z1286 u81 81) u90 90),Z5071,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2187,Z6008,Z2187,Z2187⟩,⟨Z2968,(R Z7111 u40 40),Z2968,Z2968⟩⟩,⟨⟨Z576,(R (R Z4068 u76 76) u90 90),Z576,Z576⟩,⟨Z1447,(R Z5228 u90 90),Z1447,Z1447⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z6368 u24 24) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3108,(R (R Z7504 u24 24) u88 88),Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R u63 (R u48 Z3270 48) 63),Z7682,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z764 15),Z4812,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1850 100),Z5452,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2680,Z6723,Z2680,Z2680⟩⟩,⟨⟨Z261,Z3553,Z261,Z261⟩,⟨Z1059,(R (R Z4967 u76 76) u90 90),Z1059,Z1059⟩,⟨Z2090,(R Z5661 u96 96),Z2090,Z2090⟩,⟨(R u127 Z2837 127),(R (R Z6957 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3762,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,(R Z5102 u90 90),Z1351,Z1351⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6100,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z2992,Z7159,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z646 79),Z4225,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1502,(R Z5266 u96 96),Z1502,Z1502⟩,⟨(R u49 Z2515 49),(R (R Z6400 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3152 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3327,(R Z7728 u94 94),(R u65 Z126 65)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u90 90),Z4846,(R (R u82 (R Z915 u81 81) 82) u90 90),(R (R u82 (R Z915 u81 81) 82) u90 90)⟩,⟨(R u38 Z1875 38),(R Z5518 u90 90),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2701 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3613,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u82 Z1109 82),(R (R Z4991 u76 76) u96 96),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2135,(R Z5744 u96 96),Z2135,Z2135⟩,⟨(R (R Z2884 u24 24) u40 40),Z6993,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z477,Z3826,Z477,Z477⟩,⟨Z1390,(R Z5140 u96 96),Z1390,Z1390⟩,⟨Z2330,Z6244,Z2330,Z2330⟩,⟨(R u63 Z3024 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z691,(R Z4404 u90 90),Z691,Z691⟩,⟨Z1518,Z5319,Z1518,Z1518⟩,⟨Z2541,(R Z6468 u40 40),Z2541,Z2541⟩,⟨Z3197,(R (R Z7544 u24 24) u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3417,Z7768,(R Z166 u36 36)⟩,⟨(R Z965 u81 81),(R (R Z4907 u76 76) u90 90),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u38 Z1941 38),(R (R Z5541 u90 90) u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2761 38),Z6840,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3647,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1176 u88 88),(R Z5041 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2166 108),(R Z5926 u40 40),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u49 Z2921 49),(R (R Z7082 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨Z1407,Z5196,Z1407,Z1407⟩,⟨(R u38 Z2356 38),Z6316,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3073,Z7449,Z3073,Z3073⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4737 u76 76) u90 90),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1631 u24 24),Z5355,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6556,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R Z3227 u94 94),(R (R Z7566 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3234 63),(R (R Z7581 u40 40) u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z728 15),(R Z4748 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5365 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6574 u40 40),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z179,Z3452,(R Z7802 u40 40),Z179⟩,⟨Z978,(R Z4918 u76 76),Z978,Z978⟩,⟨(R (R u38 Z1947 38) u40 40),(R Z5567 u90 90),(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u38 Z2769 38),Z6859,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z353,Z3672,Z353,Z353⟩,⟨Z1235,Z5057,Z1235,Z1235⟩,⟨Z2172,(R (R Z5974 u24 24) u88 88),Z2172,Z2172⟩,⟨(R u113 Z2940 113),(R (R (R Z7088 u24 24) u40 40) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3879,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1412,Z5206,Z1412,Z1412⟩,⟨(R u48 Z2361 48),Z6348,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3089,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3259 127),Z7649,(R u1 Z36 1)⟩,⟨(R u79 Z752 79),Z4783,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1789 u36 36),(R Z5419 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2656,(R Z6648 u40 40),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z232 65),Z3519,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1025,(R Z4945 u76 76),Z1025,Z1025⟩,⟨Z2025,(R Z5605 u96 96),Z2025,Z2025⟩,⟨(R Z2805 u102 102),(R (R Z6932 u24 24) u88 88),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z403 u88 88),Z3722,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1294,Z5080,Z1294,Z1294⟩,⟨(R (R Z2211 u44 44) u47 47),(R (R Z6046 u24 24) u88 88),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z2978,(R Z7127 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R Z589 u44 44),(R Z4096 u76 76),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1469,Z5235,Z1469,Z1469⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R (R Z6376 u24 24) u40 40) u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u108 Z3113 108),(R (R Z7510 u24 24) u88 88),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3291 127),(R Z7691 u94 94),Z88⟩,⟨(R u79 Z786 79),(R Z4821 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1856 100),(R Z5462 u96 96),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2685 100),Z6738,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z268,Z3578,Z268,Z268⟩,⟨(R Z1072 u81 81),(R (R Z4974 u76 76) u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2109,Z5706,Z2109,Z2109⟩,⟨(R u127 Z2849 127),Z6974,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3769,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1367,(R Z5110 u90 90),Z1367,Z1367⟩,⟨Z2301,(R Z6128 u94 94),Z2301,Z2301⟩,⟨Z3005,Z7169,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z658 79),(R Z4315 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1507,Z5293,Z1507,Z1507⟩,⟨(R u113 Z2525 113),(R Z6424 u40 40),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3164 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z139,Z3352,(R Z7748 u40 40),Z139⟩,⟨Z941,(R Z4856 u96 96),Z941,Z941⟩,⟨(R Z1918 u102 102),(R Z5525 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2732 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3618,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1142,(R (R Z5006 u76 76) u96 96),Z1142,Z1142⟩,⟨Z2144,(R Z5752 u96 96),Z2144,Z2144⟩,⟨Z2897,Z7012,Z2897,Z2897⟩⟩,⟨⟨Z483,Z3832,Z483,Z483⟩,⟨Z1396,(R Z5146 u96 96),Z1396,Z1396⟩,⟨Z2343,Z6264,Z2343,Z2343⟩,⟨(R u127 Z3045 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z696,(R Z4420 u90 90),Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5333 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),Z6492,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3203,(R (R (R Z7550 u24 24) u40 40) u88 88),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 (R Z3247 u47 47) 63),(R Z7617 u40 40),(R u65 Z19 65)⟩,⟨(R u15 Z738 15),Z4753,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5370 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z6596,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z194,Z3462,Z7813,Z194⟩,⟨(R (R Z991 u18 18) u24 24),(R Z4924 u76 76),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1989,(R Z5574 u90 90),Z1989,Z1989⟩,⟨Z2781,Z6870,Z2781,Z2781⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3684,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1273,Z5061,Z1273,Z1273⟩,⟨(R u108 Z2176 108),(R Z5988 u94 94),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2952 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3883,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1418,Z5215,Z1418,Z1418⟩,⟨(R u38 Z2365 38),(R (R Z6356 u24 24) u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3096 u44 44),(R (R Z7497 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3263 127),Z7663,(R u1 Z42 1)⟩,⟨(R u79 Z757 79),Z4791,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1799 100),(R Z5428 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2668 u36 36),Z6668,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z239 65),Z3525,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1046,(R (R Z4952 u76 76) u90 90),Z1046,Z1046⟩,⟨(R u100 Z2062 100),Z5636,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u63 Z2814 63),(R (R Z6949 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3738,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1301,Z5087,Z1301,Z1301⟩,⟨(R u108 Z2218 108),Z6064,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2984,Z7135,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z620 15),Z4121,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1492,(R Z5247 u96 96),Z1492,Z1492⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R (R Z6388 u24 24) u88 88),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨Z3119,(R (R (R Z7514 u24 24) u88 88) u94 94),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3317,(R Z7697 u94 94),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4827 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5506,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u100 Z2689 100),(R (R Z6765 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z284,Z3585,Z284,Z284⟩,⟨Z1084,(R Z4979 u76 76),Z1084,Z1084⟩,⟨Z2122,(R Z5731 u96 96),Z2122,Z2122⟩,⟨Z2859,Z6979,Z2859,Z2859⟩⟩,⟨⟨Z455,Z3794,Z455,Z455⟩,⟨Z1375,(R Z5116 u96 96),Z1375,Z1375⟩,⟨(R Z2316 u47 47),(R Z6144 u40 40),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3014 u90 90),(R (R (R Z7309 u24 24) u88 88) u94 94),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z671,(R Z4376 u90 90),Z671,Z671⟩,⟨Z1511,Z5302,Z1511,Z1511⟩,⟨(R u113 Z2530 113),Z6448,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3177,(R (R Z7533 u24 24) u88 88),Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z149,Z3373,Z7755,Z149⟩,⟨Z951,Z4886,Z951,Z951⟩,⟨Z1923,(R Z5531 u90 90),Z1923,Z1923⟩,⟨(R u113 Z2743 113),Z6814,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3633,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1153 u24 24),(R (R Z5011 u76 76) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,Z5851,Z2154,Z2154⟩,⟨(R Z2908 u88 88),(R Z7020 u40 40),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z503,Z3848,Z503,Z503⟩,⟨Z1400,Z5175,Z1400,Z1400⟩,⟨Z2348,Z6284,Z2348,Z2348⟩,⟨(R u127 Z3056 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z706,(R Z4528 u96 96),Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5338 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z6508 u40 40) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3214,(R (R Z7555 u24 24) u88 88),Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3251 127),(R Z7639 u94 94),(R u65 Z24 65)⟩,⟨(R u79 Z744 79),Z4761,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1736 u36 36),Z5396,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2624 113),Z6608,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3467,(R Z7828 u40 40),(R u1 Z206 1)⟩,⟨(R u82 Z1000 82),(R Z4934 u76 76),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z5580 u90 90),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2792,Z6883,Z2792,Z2792⟩⟩,⟨⟨Z386,Z3703,Z386,Z386⟩,⟨(R (R Z1282 u81 81) u90 90),Z5067,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2180,Z6000,Z2180,Z2180⟩,⟨(R u113 Z2958 113),(R Z7100 u40 40),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z567,(R Z3930 u96 96),Z567,Z567⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5223 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2381,(R (R Z6362 u24 24) u88 88),Z2381,Z2381⟩,⟨Z3101,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R u63 (R u48 Z3267 48) 63),(R Z7671 u40 40),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z761 15),(R Z4802 u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1845 100),(R Z5443 u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R Z2673 u36 36),Z6712,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u38 Z256 38),Z3540,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1053,(R Z4964 u76 76),Z1053,Z1053⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5656 u96 96),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z2826 63),(R (R Z6953 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z421 1),Z3759,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1343,Z5095,Z1343,Z1343⟩,⟨Z2241,Z6080,Z2241,Z2241⟩,⟨Z2989,Z7150,Z2989,Z2989⟩⟩,⟨⟨(R u15 Z633 15),(R Z4200 u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1497 u94 94),(R Z5261 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R (R Z6394 u24 24) u88 88),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u63 Z3138 63),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3324,(R (R Z7714 u40 40) u94 94),(R u65 Z116 65)⟩,⟨(R (R u82 (R Z912 u81 81) 82) u90 90),(R Z4838 u96 96),(R (R u82 (R Z912 u81 81) 82) u90 90),(R (R u82 (R Z912 u81 81) 82) u90 90)⟩,⟨Z1871,(R (R Z5510 u90 90) u96 96),Z1871,Z1871⟩,⟨(R u100 Z2693 100),(R (R Z6793 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R Z295 u102 102),Z3595,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1099 u18 18) u24 24),(R Z4988 u76 76),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2131,(R Z5736 u96 96),Z2131,Z2131⟩,⟨(R Z2881 u24 24),(R Z6984 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z471,Z3813,Z471,Z471⟩,⟨Z1387,Z5135,Z1387,Z1387⟩,⟨Z2327,Z6236,Z2327,Z2327⟩,⟨Z3018,(R (R (R Z7313 u24 24) u40 40) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z688,(R Z4392 u90 90),Z688,Z688⟩,⟨Z1515,Z5312,Z1515,Z1515⟩,⟨(R u113 Z2535 113),Z6460,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3194,(R (R Z7540 u24 24) u88 88),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3399,Z7765,(R Z163 u36 36)⟩,⟨Z961,(R Z4904 u76 76),Z961,Z961⟩,⟨(R u38 Z1932 38),(R (R Z5537 u90 90) u96 96),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2753,Z6825,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z334 79),Z3641,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1168,(R Z5037 u76 76),Z1168,Z1168⟩,⟨(R u108 Z2163 108),Z5890,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2912,(R (R Z7054 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3863,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1404,Z5193,Z1404,Z1404⟩,⟨(R u48 Z2352 48),(R Z6306 u94 94),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3063 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z715,(R Z4548 u96 96),Z715,Z715⟩,⟨(R Z1628 u24 24),Z5346,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6540,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3224,(R (R Z7563 u24 24) u88 88),Z3224,Z3224⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u127 Z3255 127),Z7644,(R u65 Z30 65)⟩,⟨(R u79 Z748 79),(R Z4770 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1782,Z5415,Z1782,Z1782⟩,⟨(R u113 Z2635 113),(R Z6630 u40 40),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3505,Z7852,(R u65 Z221 65)⟩,⟨(R u82 Z1011 82),(R (R Z4938 u76 76) u90 90),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2013,(R Z5587 u96 96),Z2013,Z2013⟩,⟨Z2801,Z6893,Z2801,Z2801⟩⟩,⟨⟨Z397,Z3716,Z397,Z397⟩,⟨(R Z1287 u81 81),Z5072,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2189,Z6016,Z2189,Z2189⟩,⟨Z2969,Z7112,Z2969,Z2969⟩⟩,⟨⟨Z577,(R Z4076 u76 76),Z577,Z577⟩,⟨Z1452,(R Z5230 u90 90),Z1452,Z1452⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R Z6370 u24 24) u88 88),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u108 Z3109 108),(R (R (R Z7505 u24 24) u40 40) u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3271 63),Z7683,(R u65 Z68 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4813 u90 90),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u100 Z1851 100),Z5453,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2681 100),Z6729,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u38 Z262 38),Z3555,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1063,(R (R (R Z4968 u76 76) u90 90) u96 96),Z1063,Z1063⟩,⟨Z2095,(R Z5662 u96 96),Z2095,Z2095⟩,⟨(R u127 Z2840 127),(R (R Z6958 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3763,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,(R Z5103 u90 90),Z1356,Z1356⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6108,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z2994,Z7161,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z647 79),(R Z4269 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,(R Z5267 u96 96),Z1503,Z1503⟩,⟨(R u49 Z2516 49),(R Z6408 u94 94),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3153 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3328,Z7740,(R u65 Z127 65)⟩,⟨Z917,Z4848,Z917,Z917⟩,⟨Z1885,(R Z5519 u90 90),Z1885,Z1885⟩,⟨(R u49 Z2707 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3614,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1112,(R Z4994 u76 76),Z1112,Z1112⟩,⟨Z2136,(R Z5745 u96 96),Z2136,Z2136⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6994 u40 40),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z478,Z3827,Z478,Z478⟩,⟨Z1392,(R Z5141 u96 96),Z1392,Z1392⟩,⟨Z2338,Z6248,Z2338,Z2338⟩,⟨(R u63 Z3025 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z692,(R Z4412 u90 90),Z692,Z692⟩,⟨Z1519,(R Z5327 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2542 49),Z6472,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3198,(R (R Z7545 u24 24) u88 88),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3418,Z7772,(R Z167 u36 36)⟩,⟨(R Z966 u81 81),(R Z4908 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u38 Z1942 38),(R Z5559 u90 90),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2764,Z6842,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z343 79),Z3649,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1177 u88 88),(R Z5049 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2168,Z5954,Z2168,Z2168⟩,⟨(R u49 Z2927 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z513 15),Z3873,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1408,(R Z5197 u96 96),Z1408,Z1408⟩,⟨(R u38 Z2357 38),Z6318,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3075,Z7464,Z3075,Z3075⟩⟩,⟨⟨(R Z722 u94 94),(R Z4738 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1659,Z5356,Z1659,Z1659⟩,⟨Z2594,Z6558,Z2594,Z2594⟩,⟨(R Z3228 u94 94),(R Z7567 u94 94),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3237 63),(R Z7587 u94 94),(R u1 Z9 1)⟩,⟨(R u15 Z731 15),(R Z4749 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5366 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2606 49),(R Z6576 u40 40),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3456,Z7804,(R u100 Z183 100)⟩,⟨Z979,(R Z4919 u76 76),Z979,Z979⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5569 u90 90),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u38 Z2770 38),Z6861,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R Z375 u40 40),Z3675,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1256,Z5058,Z1256,Z1256⟩,⟨(R u108 Z2173 108),(R (R Z5976 u24 24) u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2943 113),(R (R Z7089 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3880,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1413,Z5207,Z1413,Z1413⟩,⟨(R u48 (R u38 Z2362 38) 48),(R (R Z6350 u24 24) u88 88),(R u48 (R u38 Z2362 38) 48),(R u48 (R u38 Z2362 38) 48)⟩,⟨(R Z3092 u44 44),(R (R Z7491 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3260 127),Z7650,(R u1 Z37 1)⟩,⟨(R u79 Z753 79),Z4784,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1796 100),(R (R Z5420 u90 90) u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2658,(R Z6650 u40 40),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z233 65),Z3521,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1037,(R Z4949 u76 76),Z1037,Z1037⟩,⟨Z2027,(R Z5606 u96 96),Z2027,Z2027⟩,⟨Z2806,(R (R Z6946 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R Z404 u88 88),Z3724,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1295,Z5081,Z1295,Z1295⟩,⟨(R (R Z2212 u44 44) u47 47),(R (R Z6048 u24 24) u88 88),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z2979,Z7129,Z2979,Z2979⟩⟩,⟨⟨(R Z590 u44 44),(R Z4100 u76 76),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1470,(R Z5236 u96 96),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6378 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u108 Z3114 108),(R (R Z7511 u24 24) u88 88),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u127 Z3292 127),(R Z7693 u94 94),(R u1 Z89 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4823 u90 90),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u100 Z1857 100),(R Z5463 u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2686,Z6742,Z2686,Z2686⟩⟩,⟨⟨Z275,Z3579,Z275,Z275⟩,⟨(R Z1074 u81 81),(R (R Z4976 u76 76) u90 90),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2115,Z5707,Z2115,Z2115⟩,⟨(R u127 Z2850 127),(R Z6975 u40 40),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3773,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R Z5112 u90 90),Z1369,Z1369⟩,⟨Z2302,Z6132,Z2302,Z2302⟩,⟨Z3008,(R (R Z7293 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z659 79),(R Z4316 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,Z5295,Z1508,Z1508⟩,⟨(R u113 Z2526 113),Z6428,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3165 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z141,Z3355,(R Z7750 u40 40),Z141⟩,⟨Z948,(R Z4857 u96 96),Z948,Z948⟩,⟨(R Z1919 u102 102),(R Z5526 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2733 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3619,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1148,(R (R Z5007 u76 76) u96 96),Z1148,Z1148⟩,⟨Z2145,Z5841,Z2145,Z2145⟩,⟨Z2899,Z7014,Z2899,Z2899⟩⟩,⟨⟨Z484,Z3842,Z484,Z484⟩,⟨Z1397,(R Z5147 u96 96),Z1397,Z1397⟩,⟨Z2344,(R Z6268 u40 40),Z2344,Z2344⟩,⟨(R u127 Z3049 127),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z697,(R Z4428 u96 96),Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5334 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6496 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3208,(R (R (R Z7551 u24 24) u40 40) u88 88),Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3248 127),(R Z7633 u94 94),(R u65 Z20 65)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4754 u90 90),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1712,(R Z5371 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2621 113),Z6600,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3463,Z7815,(R u1 Z199 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4925 u76 76),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1990,(R Z5575 u90 90),Z1990,Z1990⟩,⟨Z2783,Z6872,Z2783,Z2783⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3686,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1274,(R Z5062 u96 96),Z1274,Z1274⟩,⟨(R u108 Z2177 108),Z5990,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u113 Z2953 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3885,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1429,Z5220,Z1429,Z1429⟩,⟨(R u38 Z2366 38),(R (R (R Z6357 u24 24) u88 88) u94 94),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3097 u44 44),(R (R Z7498 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3264,Z7665,(R u1 Z44 1)⟩,⟨Z758,Z4792,Z758,Z758⟩,⟨(R u100 Z1800 100),(R Z5429 u90 90),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2670 u36 36),Z6672,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z244,Z3528,Z244,Z244⟩,⟨Z1048,(R (R Z4955 u76 76) u96 96),Z1048,Z1048⟩,⟨(R u100 Z2063 100),Z5650,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u63 Z2815 63),(R (R Z6950 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3739,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1304,(R Z5088 u90 90),Z1304,Z1304⟩,⟨(R u108 Z2219 108),Z6072,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z2986,Z7136,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z621 15),Z4123,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1494 u94 94),Z5251,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R (R Z6390 u24 24) u88 88),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨Z3124,(R (R (R (R Z7515 u24 24) u40 40) u88 88) u94 94),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3318,(R (R Z7705 u40 40) u94 94),(R u1 Z101 1)⟩,⟨(R u82 Z902 82),Z4831,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5507,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u100 Z2690 100),(R Z6768 u94 94),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z285,Z3589,Z285,Z285⟩,⟨Z1085,(R (R Z4980 u76 76) u96 96),Z1085,Z1085⟩,⟨Z2125,(R Z5732 u96 96),Z2125,Z2125⟩,⟨Z2860,Z6980,Z2860,Z2860⟩⟩,⟨⟨Z459,Z3797,Z459,Z459⟩,⟨Z1376,(R Z5127 u96 96),Z1376,Z1376⟩,⟨(R Z2318 u47 47),Z6146,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3015 u90 90),(R (R Z7310 u24 24) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z677,(R (R Z4377 u90 90) u96 96),Z677,Z677⟩,⟨Z1512,Z5306,Z1512,Z1512⟩,⟨(R u113 Z2531 113),(R Z6450 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3182,(R (R Z7535 u24 24) u88 88),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z152,Z3392,Z7758,Z152⟩,⟨Z952,Z4888,Z952,Z952⟩,⟨(R u38 Z1929 38),(R (R Z5534 u90 90) u96 96),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2744 113),(R Z6818 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3635,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1154 u24 24),(R Z5029 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,Z5856,Z2155,Z2155⟩,⟨(R Z2909 u88 88),Z7032,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3854,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1401,Z5177,Z1401,Z1401⟩,⟨(R u48 Z2349 48),Z6288,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3057 127),(R (R (R Z7404 u24 24) u40 40) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z708,(R Z4532 u96 96),Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5339 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6522 u94 94),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3215,(R (R Z7556 u24 24) u88 88),Z3215,Z3215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3252 127),(R Z7641 u94 94),(R u65 Z25 65)⟩,⟨(R u79 Z745 79),Z4765,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1752 100),Z5400,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2632 113),Z6622,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3498,(R Z7829 u40 40),(R u1 Z207 1)⟩,⟨Z1004,(R Z4935 u76 76),Z1004,Z1004⟩,⟨Z2004,(R Z5584 u90 90),Z2004,Z2004⟩,⟨Z2794,(R (R Z6887 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨Z390,Z3704,Z390,Z390⟩,⟨(R (R Z1283 u81 81) u90 90),Z5068,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2181,(R Z6002 u40 40),Z2181,Z2181⟩,⟨Z2961,(R Z7107 u94 94),Z2961,Z2961⟩⟩,⟨⟨Z568,(R Z3996 u90 90),Z568,Z568⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5224 u90 90) u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2384,(R (R Z6364 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u108 Z3105 108),(R (R Z7502 u24 24) u88 88),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z3268 63),(R Z7672 u40 40),(R u65 Z65 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4810,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5447,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2678,(R (R Z6717 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨Z258,Z3542,Z258,Z258⟩,⟨Z1057,(R Z4965 u76 76),Z1057,Z1057⟩,⟨Z2083,(R Z5657 u96 96),Z2083,Z2083⟩,⟨Z2829,(R (R Z6955 u24 24) u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z424 1),Z3760,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1349,Z5100,Z1349,Z1349⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6088,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z2990,(R Z7154 u40 40),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z634 15),(R Z4209 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R Z5263 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2509 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3140 63),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3325,(R (R Z7717 u40 40) u94 94),(R u65 Z117 65)⟩,⟨(R u82 (R Z913 u81 81) 82),Z4842,(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,⟨(R u38 Z1873 38),(R Z5514 u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2695,(R (R Z6794 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨(R Z296 u102 102),Z3601,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1102 u18 18) u24 24),(R Z4989 u76 76),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2133,(R Z5737 u96 96),Z2133,Z2133⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6988 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z472,Z3820,Z472,Z472⟩,⟨Z1388,Z5136,Z1388,Z1388⟩,⟨Z2328,(R (R Z6238 u24 24) u88 88),Z2328,Z2328⟩,⟨(R u63 Z3019 63),(R (R Z7314 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z689,(R Z4396 u90 90),Z689,Z689⟩,⟨Z1516,(R Z5313 u90 90),Z1516,Z1516⟩,⟨(R u113 Z2537 113),Z6462,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3195,(R (R Z7542 u24 24) u88 88),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3412,Z7766,(R Z164 u36 36)⟩,⟨Z962,(R Z4905 u76 76),Z962,Z962⟩,⟨(R u38 Z1933 38),(R (R Z5539 u90 90) u96 96),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2755,(R Z6830 u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z335 79),Z3642,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1171,(R Z5039 u76 76),Z1171,Z1171⟩,⟨(R u108 Z2164 108),(R (R Z5898 u24 24) u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u49 Z2914 49),(R (R Z7068 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z510 u90 90),Z3864,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1405,(R Z5194 u90 90),Z1405,Z1405⟩,⟨(R u38 Z2353 38),(R Z6308 u94 94),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3068,(R (R Z7409 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R Z718 u94 94),(R Z4552 u96 96),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1629,Z5350,Z1629,Z1629⟩,⟨(R u113 Z2575 113),(R Z6544 u40 40),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R Z3225 u94 94),(R (R Z7564 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u127 Z3256 127),(R Z7645 u40 40),(R u65 Z32 65)⟩,⟨(R u79 Z749 79),(R Z4773 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1783,Z5416,Z1783,Z1783⟩,⟨(R u113 Z2636 113),(R Z6632 u40 40),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3506,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u82 Z1012 82),(R Z4939 u76 76),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2015,(R Z5600 u96 96),Z2015,Z2015⟩,⟨(R Z2802 u102 102),Z6897,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z400 u88 88),Z3718,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1289,(R Z5074 u90 90),Z1289,Z1289⟩,⟨Z2203,Z6024,Z2203,Z2203⟩,⟨Z2971,Z7114,Z2971,Z2971⟩⟩,⟨⟨Z579,(R (R Z4077 u76 76) u96 96),Z579,Z579⟩,⟨Z1455,(R Z5232 u90 90),Z1455,Z1455⟩,⟨(R Z2397 u112 112),(R (R Z6372 u24 24) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3110,(R (R Z7506 u24 24) u88 88),Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R u63 (R u48 Z3272 48) 63),Z7685,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z766 15),(R Z4814 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5456 u96 96),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2682,(R (R Z6734 u24 24) u88 88),Z2682,Z2682⟩⟩,⟨⟨(R u38 Z263 38),Z3557,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1069,(R (R Z4971 u76 76) u90 90),Z1069,Z1069⟩,⟨Z2096,Z5690,Z2096,Z2096⟩,⟨(R u127 Z2841 127),Z6959,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3764,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1363,(R (R Z5104 u90 90) u96 96),Z1363,Z1363⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R Z6114 u24 24) u88 88),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨Z2997,Z7162,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z648 79),(R Z4271 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,Z5285,Z1504,Z1504⟩,⟨(R u49 Z2517 49),Z6412,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3154 127),(R (R (R Z7524 u24 24) u40 40) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3335,(R Z7741 u40 40),(R u65 Z128 65)⟩,⟨Z935,(R Z4852 u96 96),Z935,Z935⟩,⟨Z1886,(R Z5520 u90 90),Z1886,Z1886⟩,⟨(R u49 Z2719 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z300,Z3615,Z300,Z300⟩,⟨(R u82 Z1121 82),(R Z5001 u76 76),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2141,(R Z5746 u96 96),Z2141,Z2141⟩,⟨Z2886,Z6997,Z2886,Z2886⟩⟩,⟨⟨Z480,Z3829,Z480,Z480⟩,⟨Z1393,(R Z5142 u96 96),Z1393,Z1393⟩,⟨Z2339,(R Z6252 u94 94),Z2339,Z2339⟩,⟨(R u63 Z3030 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z693,(R Z4416 u90 90),Z693,Z693⟩,⟨Z1520,(R Z5328 u90 90),Z1520,Z1520⟩,⟨(R u49 Z2543 49),Z6480,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3199,(R (R (R Z7546 u24 24) u40 40) u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z173,Z3420,(R Z7797 u40 40),Z173⟩,⟨(R Z967 u81 81),(R (R Z4910 u76 76) u96 96),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u38 Z1943 38),(R Z5563 u90 90),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2765 38),Z6846,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3651,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1179 u88 88),(R Z5054 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2169,Z5956,Z2169,Z2169⟩,⟨(R u49 Z2929 49),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u15 Z517 15),Z3874,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1409,Z5200,Z1409,Z1409⟩,⟨Z2358,Z6326,Z2358,Z2358⟩,⟨Z3080,(R Z7468 u40 40),Z3080,Z3080⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4740 u76 76) u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5360,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2595 49),Z6564,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R Z3229 u94 94),(R Z7571 u40 40),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3238 63),Z7593,(R u1 Z12 1)⟩,⟨(R u15 Z732 15),(R Z4750 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5367 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2608 49),Z6580,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u100 Z186 100),Z3458,Z7805,(R u100 Z186 100)⟩,⟨Z980,(R Z4921 u76 76),Z980,Z980⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5570 u90 90),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u38 Z2773 38),(R Z6865 u40 40),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3680,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1259,(R Z5059 u90 90),Z1259,Z1259⟩,⟨(R u108 Z2174 108),Z5984,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2946 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3881,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1414,(R Z5208 u90 90),Z1414,Z1414⟩,⟨(R u48 (R u38 Z2363 38) 48),(R (R Z6352 u24 24) u88 88),(R u48 (R u38 Z2363 38) 48),(R u48 (R u38 Z2363 38) 48)⟩,⟨(R Z3094 u44 44),(R (R (R Z7494 u24 24) u40 40) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3261 127),Z7651,(R u1 Z39 1)⟩,⟨(R u79 Z754 79),(R Z4785 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1797 100),(R Z5424 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2660,(R Z6652 u40 40),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z237 65),Z3522,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1039,(R Z4950 u76 76),Z1039,Z1039⟩,⟨Z2028,(R Z5607 u96 96),Z2028,Z2028⟩,⟨(R u63 Z2808 63),(R (R Z6947 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z405 u88 88),Z3733,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1298,Z5085,Z1298,Z1298⟩,⟨(R (R Z2214 u44 44) u47 47),Z6054,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z2981,Z7131,Z2981,Z2981⟩⟩,⟨⟨(R Z591 u44 44),(R Z4104 u76 76),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1471,Z5240,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6380 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u108 Z3116 108),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u127 Z3295 127),(R Z7695 u94 94),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4824 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5491,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u100 Z2687 100),Z6744,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z276,Z3581,Z276,Z276⟩,⟨(R Z1075 u81 81),(R (R Z4977 u76 76) u90 90),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2116,(R Z5725 u96 96),Z2116,Z2116⟩,⟨(R u127 Z2852 127),Z6976,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3774,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,(R Z5113 u90 90),Z1370,Z1370⟩,⟨Z2313,Z6136,Z2313,Z2313⟩,⟨Z3012,(R (R Z7307 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z660 79),(R Z4328 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,Z5297,Z1509,Z1509⟩,⟨(R u113 Z2527 113),Z6438,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3166 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z146,Z3357,(R Z7752 u40 40),Z146⟩,⟨Z949,(R Z4858 u96 96),Z949,Z949⟩,⟨(R Z1920 u102 102),(R Z5529 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2738 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3620,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1150 u24 24),(R (R Z5009 u76 76) u96 96),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2146,Z5845,Z2146,Z2146⟩,⟨Z2902,(R Z7016 u40 40),Z2902,Z2902⟩⟩,⟨⟨Z485,Z3843,Z485,Z485⟩,⟨Z1398,Z5170,Z1398,Z1398⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨(R u127 Z3050 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z702,(R Z4472 u96 96),Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5335 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),(R Z6500 u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3209,(R (R Z7553 u24 24) u88 88),Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3249 127),(R Z7635 u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z742 79),Z4755,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1729 38),(R Z5372 u96 96),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2622 113),(R Z6602 u40 40),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3464,(R Z7819 u40 40),(R u1 Z200 1)⟩,⟨(R u82 Z998 82),(R (R Z4926 u76 76) u96 96),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1999 u40 40) u47 47),(R Z5578 u90 90),(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨Z2788,Z6873,Z2788,Z2788⟩⟩,⟨⟨Z380,Z3697,Z380,Z380⟩,⟨Z1277,Z5065,Z1277,Z1277⟩,⟨(R u108 Z2178 108),Z5992,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u113 Z2955 113),Z7095,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3886,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z5221,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2368 38),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3099,(R (R Z7499 u24 24) u88 88),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z3265 63),(R Z7667 u40 40),(R u65 Z62 65)⟩,⟨(R u15 Z759 15),Z4798,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1801 100),(R Z5430 u90 90),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2671 u36 36),Z6700,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z247,Z3531,Z247,Z247⟩,⟨Z1051,(R Z4959 u76 76),Z1051,Z1051⟩,⟨Z2066,Z5652,Z2066,Z2066⟩,⟨(R u63 Z2820 63),(R (R Z6951 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3756,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,(R Z5091 u96 96),Z1307,Z1307⟩,⟨(R u108 Z2223 108),(R Z6074 u40 40),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2987,Z7141,Z2987,Z2987⟩⟩,⟨⟨(R u15 Z622 15),(R Z4136 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1495 u94 94),Z5257,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R (R Z6392 u24 24) u88 88),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u63 Z3127 63),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3319,(R Z7708 u94 94),(R u1 Z104 1)⟩,⟨(R u82 Z903 82),Z4835,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5508,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2691,(R (R Z6779 u24 24) u88 88),Z2691,Z2691⟩⟩,⟨⟨Z287,Z3591,Z287,Z287⟩,⟨Z1086,(R Z4983 u76 76),Z1086,Z1086⟩,⟨Z2128,(R Z5733 u96 96),Z2128,Z2128⟩,⟨Z2870,Z6981,Z2870,Z2870⟩⟩,⟨⟨Z462,Z3799,Z462,Z462⟩,⟨Z1381,Z5130,Z1381,Z1381⟩,⟨(R Z2319 u47 47),Z6164,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3016 u90 90),(R (R Z7311 u24 24) u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z679,(R (R Z4379 u90 90) u96 96),Z679,Z679⟩,⟨Z1513,Z5310,Z1513,Z1513⟩,⟨(R u113 Z2532 113),(R Z6452 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3184,(R (R Z7537 u24 24) u88 88),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z153,Z3395,Z7763,Z153⟩,⟨Z953,Z4897,Z953,Z953⟩,⟨(R u38 Z1930 38),(R (R Z5535 u90 90) u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2745 113),Z6819,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3637,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1155,(R Z5034 u76 76),Z1155,Z1155⟩,⟨Z2156,Z5868,Z2156,Z2156⟩,⟨(R Z2910 u88 88),Z7033,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z507 u76 76),Z3860,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1402,Z5186,Z1402,Z1402⟩,⟨(R u48 (R u38 Z2350 38) 48),Z6292,(R u48 (R u38 Z2350 38) 48),(R u48 (R u38 Z2350 38) 48)⟩,⟨(R u127 Z3061 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z710,(R Z4536 u96 96),Z710,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5340,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6532 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3217,(R (R Z7561 u24 24) u88 88),Z3217,Z3217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3253 127),(R Z7642 u94 94),(R u65 Z27 65)⟩,⟨(R u79 Z746 79),Z4767,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1763 u102 102),Z5401,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2633 113),Z6624,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3500,(R Z7832 u40 40),(R u1 Z211 1)⟩,⟨Z1006,(R Z4936 u76 76),Z1006,Z1006⟩,⟨Z2006,(R Z5585 u90 90),Z2006,Z2006⟩,⟨Z2797,Z6889,Z2797,Z2797⟩⟩,⟨⟨Z392,Z3706,Z392,Z392⟩,⟨(R (R Z1285 u81 81) u90 90),Z5070,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2182,(R Z6004 u40 40),Z2182,Z2182⟩,⟨Z2965,Z7108,Z2965,Z2965⟩⟩,⟨⟨Z573,(R Z4008 u96 96),Z573,Z573⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5227 u90 90),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2393,(R (R Z6366 u24 24) u88 88),Z2393,Z2393⟩,⟨(R u108 Z3107 108),(R (R Z7503 u24 24) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3269 63),Z7677,(R u65 Z66 65)⟩,⟨(R u15 Z763 15),Z4811,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5451,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u100 Z2679 100),Z6721,(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u38 Z260 38),Z3543,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1058,(R (R Z4966 u76 76) u90 90),Z1058,Z1058⟩,⟨Z2084,(R Z5660 u96 96),Z2084,Z2084⟩,⟨(R u127 Z2834 127),(R (R Z6956 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3761,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1350,Z5101,Z1350,Z1350⟩,⟨(R u108 Z2271 108),Z6096,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2991,(R Z7157 u40 40),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z645 79),(R Z4211 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,(R Z5265 u96 96),Z1501,Z1501⟩,⟨(R u49 Z2511 49),(R (R Z6398 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3151 127),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3326,(R Z7722 u94 94),(R u65 Z118 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z4844,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u38 Z1874 38),(R Z5516 u90 90),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2700,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2700,Z2700⟩⟩,⟨⟨(R Z297 u102 102),Z3602,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u82 Z1108 82),(R Z4990 u76 76),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2134,(R Z5738 u96 96),Z2134,Z2134⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6990 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z475,Z3823,Z475,Z475⟩,⟨Z1389,Z5137,Z1389,Z1389⟩,⟨Z2329,(R (R Z6240 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u63 Z3023 63),(R (R Z7316 u24 24) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z690,(R Z4400 u90 90),Z690,Z690⟩,⟨Z1517,(R Z5316 u96 96),Z1517,Z1517⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6466 u40 40),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3196,(R (R Z7543 u24 24) u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3413,Z7767,(R Z165 u36 36)⟩,⟨(R Z964 u81 81),(R Z4906 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u38 Z1934 38),(R (R Z5540 u90 90) u96 96),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2756 38),(R Z6835 u94 94),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3644,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1174,(R Z5040 u76 76),Z1174,Z1174⟩,⟨(R u108 Z2165 108),Z5918,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u49 Z2920 49),(R Z7075 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3866,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1406,Z5195,Z1406,Z1406⟩,⟨Z2355,Z6310,Z2355,Z2355⟩,⟨Z3071,(R (R Z7410 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R Z720 u94 94),(R Z4733 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1630 u24 24),(R Z5352 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6548,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R Z3226 u94 94),(R (R Z7565 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 Z3257 127),Z7646,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z750 79),Z4781,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1787 u36 36),Z5417,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,(R Z6638 u40 40),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z226 65),Z3510,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1021 u88 88),(R (R Z4941 u76 76) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2019,(R Z5601 u96 96),Z2019,Z2019⟩,⟨(R Z2803 u102 102),Z6899,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z401,Z3719,Z401,Z401⟩,⟨Z1291,Z5076,Z1291,Z1291⟩,⟨Z2204,Z6028,Z2204,Z2204⟩,⟨Z2976,Z7117,Z2976,Z2976⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4079 u76 76) u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1456,(R Z5233 u90 90),Z1456,Z1456⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R (R Z6373 u24 24) u40 40) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u108 Z3111 108),(R (R Z7508 u24 24) u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3273 63),(R Z7689 u94 94),(R u65 Z70 65)⟩,⟨(R u48 (R u15 Z767 15) 48),(R (R Z4815 u90 90) u96 96),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5457 u96 96),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u100 Z2683 100),Z6736,(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u38 Z266 38),Z3561,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R Z1070 u81 81),(R (R Z4972 u76 76) u90 90),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2107,Z5692,Z2107,Z2107⟩,⟨(R u127 Z2846 127),(R Z6971 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3765,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,(R Z5108 u90 90),Z1364,Z1364⟩,⟨Z2295,(R (R Z6116 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3002,Z7167,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z656 79),(R Z4272 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1505,Z5290,Z1505,Z1505⟩,⟨(R u49 Z2518 49),Z6416,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3162 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3341,Z7744,(R u65 Z129 65)⟩,⟨Z938,(R Z4853 u96 96),Z938,Z938⟩,⟨Z1897,(R (R Z5521 u90 90) u96 96),Z1897,Z1897⟩,⟨(R u113 Z2727 113),(R (R (R Z6799 u24 24) u40 40) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3616,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5004 u76 76) u96 96),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2142,(R Z5750 u96 96),Z2142,Z2142⟩,⟨Z2888,Z6999,Z2888,Z2888⟩⟩,⟨⟨Z481,Z3830,Z481,Z481⟩,⟨Z1394,(R Z5143 u96 96),Z1394,Z1394⟩,⟨Z2341,Z6256,Z2341,Z2341⟩,⟨(R u63 Z3031 63),Z7339,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z694,(R Z4417 u90 90),Z694,Z694⟩,⟨Z1525,(R (R Z5329 u90 90) u96 96),Z1525,Z1525⟩,⟨(R u49 Z2544 49),Z6482,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3200,(R (R (R Z7548 u24 24) u40 40) u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3432,(R Z7799 u40 40),(R u100 Z174 100)⟩,⟨(R Z969 u81 81),(R Z4913 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z1944 38),(R Z5564 u90 90),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u38 Z2767 38),Z6847,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3666,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1180 u88 88),(R Z5055 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2170,Z5960,Z2170,Z2170⟩,⟨(R u49 Z2930 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3875,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1410,Z5201,Z1410,Z1410⟩,⟨(R u48 (R u38 Z2359 38) 48),Z6338,(R u48 (R u38 Z2359 38) 48),(R u48 (R u38 Z2359 38) 48)⟩,⟨Z3082,(R Z7470 u40 40),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z726 15),(R Z4744 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5361,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2596 49),Z6568,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3232 63),Z7577,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37996 ok37996)
