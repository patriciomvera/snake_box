import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s25480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506553) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 1134992876326158364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7315497035) (lf 81370840555540) (lf 7315497035) (lf 7315497035)) (node (lf 8389599349) (lf 7748542328248197529636) (lf 8389599349) (lf 8389599349))) (node (node (lf 9740061028098481635332) (lf 95668450738220) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8929061901273685835922) (lf 109963242799144) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215052822) (lf 134148203995228) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 828760191998033970) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 138551888470140) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 1135019264605519916) (lf 35737953542185) (lf 35737953542185)) (node (lf 1876131) (lf 945830695518486536) (lf 1876131) (lf 1876131)) (node (lf 3178761) (lf 118754235842620) (lf 3178761) (lf 3178761))) (node (node (lf 270363) (lf 113254932480024) (lf 270363) (lf 270363)) (node (lf 12953526433) (lf 1080976074177642572) (lf 12953526433) (lf 12953526433)) (node (lf 15772246187) (lf 8707745989688981749780) (lf 15772246187) (lf 15772246187)) (lf 3227973))) (node (node (node (lf 1335431) (lf 3539327) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 8855247889082935050268) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813078204559) (lf 972868785353195558) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147479) (lf 765703200144965670) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269899) (lf 837765199141748782) (lf 1269899) (lf 1269899)) (node (lf 64325255864341) (lf 963875879145439272) (lf 64325255864341) (lf 64325255864341)) (node (lf 14564384969) (lf 738665109706276872) (lf 14564384969) (lf 14564384969)) (node (lf 140754468946164) (lf 909828284765143096) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 85771907383428) (lf 1117024662070427760) (lf 85771907383428) (lf 85771907383428)) (node (lf 136351858475188) (lf 9150503893848021368884) (lf 136351858475188) (lf 136351858475188)) (node (lf 7047258149) (lf 738671708923527188) (lf 7047258149) (lf 7047258149)) (node (lf 3391773) (lf 945863680062013508) (lf 3391773) (lf 3391773))) (node (node (lf 1564815) (lf 1080962874132037656) (lf 1564815) (lf 1564815)) (node (lf 8412634141899923931268) (lf 1135039060915486832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057823949) (lf 1098959680724238356) (lf 132507057823949) (lf 132507057823949)) (lf 3244369))) (node (node (node (lf 10000343173) (lf 13423370264) (lf 10000343173) (lf 10000343173)) (node (lf 11745452199) (lf 927851484870721564) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 6376095804) (lf 6107619411) (lf 6107619411)) (node (lf 66528305946681) (lf 7748515307749944885286) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 112159850840196) (lf 109964250497078) (lf 112159850840196) (lf 112159850840196)) (node (lf 828761849185206420) (lf 1080977167783411752) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1126020317460381850) (lf 8707628889501600137224) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2105535) (lf 945857082992246840) (lf 2105535) (lf 2105535))) (node (node (lf 48929945329673) (lf 1116971880478474256) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738222026797) (lf 9150503894947532996662) (lf 35738222026797) (lf 35738222026797)) (node (lf 7986815079) (lf 8707628896098669903892) (lf 7986815079) (lf 7986815079)) (node (lf 3260711) (lf 9002956972751445442630) (lf 3260711) (lf 3260711))) (node (node (lf 352291) (lf 1116998268757737496) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 8855419053356566134862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943823) (lf 765702103586127908) (lf 16040943823) (lf 16040943823)) (lf 3277149))) (node (node (node (lf 10134560903) (lf 109964250284060) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 8855401011470265925660) (lf 1466419) (lf 1466419)) (node (lf 7852417093) (lf 945866978798223434) (lf 7852417093) (lf 7852417093)) (node (lf 1121531563521802424) (lf 8707691958588081111082) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 13892968591) (lf 109964250579008) (lf 13892968591) (lf 13892968591)) (node (lf 100617327796375) (lf 1080963973643681836) (lf 100617327796375) (lf 100617327796375)) (node (lf 2097368) (lf 74773770502152) (lf 2097368) (lf 2097368)) (node (lf 2105597) (lf 107759119401020) (lf 2105597) (lf 2105597))) (node (node (lf 12550627475) (lf 819740897712504856) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 1117002671636545600) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196226605860044840) (lf 8707691946493453205524) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3424565) (lf 115455700992082) (lf 3424565) (lf 3424565))) (node (node (lf 1026919682161262724) (lf 981897974504865816) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291179273090748661770) (lf 129755190755423) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986896947) (lf 909817289648865316) (lf 7986896947) (lf 7986896947)) (lf 3309933)))) (node (node (node (node (lf 548869) (lf 3375485) (lf 548869) (lf 548869)) (node (lf 57727112241189) (lf 864776894657429532) (lf 57727112241189) (lf 57727112241189)) (node (lf 6241755205) (lf 765702102982148132) (lf 6241755205) (lf 6241755205)) (node (lf 112434676557187077582389300) (lf 9002920925262728740900) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 79174032212100) (lf 107214866432044) (lf 79174032212100) (lf 79174032212100)) (node (lf 64325255864371) (lf 864791188308672552) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441649815) (lf 6567707497755597504520) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329235005) (lf 1062947375842558002) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161240211) (lf 1080976073842098252) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119913) (lf 1117024657037197356) (lf 66524279119913) (lf 66524279119913)) (node (lf 1892515) (lf 74773770764296) (lf 1892515) (lf 1892515)) (node (lf 3391755) (lf 134148203970620) (lf 3391755) (lf 3391755))) (node (node (lf 778267) (lf 138546786926616) (lf 778267) (lf 778267)) (node (lf 581699) (lf 981897981886939214) (lf 581699) (lf 581699)) (node (lf 68727060930605) (lf 9002902902068126203924) (lf 68727060930605) (lf 68727060930605)) (lf 3162439))) (node (node (node (lf 1597579) (lf 783715955024183312) (lf 1597579) (lf 1597579)) (node (lf 1053944579064422562) (lf 9150404801462079504412) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 130855776862350) (lf 891806191083634730) (lf 130855776862350) (lf 130855776862350)) (node (lf 16712130791) (lf 9002812839971183280166) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476885643) (lf 918829992434565166) (lf 11476885643) (lf 11476885643)) (node (lf 64324987297813) (lf 112163608428584) (lf 64324987297813) (lf 64324987297813)) (node (lf 1794139) (lf 8707601867903835865096) (lf 1794139) (lf 1794139)) (node (lf 1056891) (lf 1062950674377441336) (lf 1056891) (lf 1056891))) (node (node (lf 98966516703364) (lf 109960826650640) (lf 98966516703364) (lf 98966516703364)) (node (lf 33539064487979) (lf 8043744285419708792884) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852564549) (lf 6567788569145960087572) (lf 7852564549) (lf 7852564549)) (node (lf 3359007) (lf 972885278631592004) (lf 3359007) (lf 3359007))) (node (node (lf 4362346525) (lf 109963377033240) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 9298086866831360507980) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1080994218402152652) (lf 6272640672762163413028) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3342675))) (node (node (node (lf 1351813) (lf 117660831105048) (lf 1351813) (lf 1351813)) (node (lf 16040452263) (lf 1117002669220626460) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970954113218) (lf 909834883244310596) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643491687329514818043960) (lf 891803992664358950) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1171471) (lf 1135007172595253302) (lf 1171471) (lf 1171471)) (node (lf 1098977826827436180) (lf 1117010363385823272) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 68725718605901) (lf 7231952413996934955016) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023663) (lf 972878681561825336) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252196339615170568) (lf 7600869285471334072336) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 68723570860085) (lf 7896071256936496496698) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911047) (lf 7231925398996240449556) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 7969939306820854759498) (lf 3162411) (lf 3162411))) (node (node (lf 1400995) (lf 117661166649368) (lf 1400995) (lf 1400995)) (node (lf 110514274869385) (lf 9298276019115222040654) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040714415) (lf 9002812838871671652388) (lf 16040714415) (lf 16040714415)) (lf 3260771))) (node (node (node (lf 13355835527) (lf 1116999920441557020) (lf 13355835527) (lf 13355835527)) (node (lf 92484965266054652776169490) (lf 100059182366760) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7852499033) (lf 1062960569982378058) (lf 7852499033) (lf 7852499033)) (node (lf 8389615707) (lf 1062942977796046890) (lf 8389615707) (lf 8389615707))) (node (node (lf 2214731785) (lf 963877535526600768) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925158) (lf 1080966172666970156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 7748515291257270468616) (lf 843877) (lf 843877)) (node (lf 17249018049) (lf 108858631045180) (lf 17249018049) (lf 17249018049))) (node (node (lf 14698373275) (lf 918820090991050776) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 8855355995265201438784) (lf 516151) (lf 516151)) (node (lf 8255283307) (lf 909808493555843092) (lf 8255283307) (lf 8255283307)) (node (lf 3522871) (lf 1098993765584797778) (lf 3522871) (lf 3522871))) (node (node (lf 30239321546759) (lf 1080981565829988376) (lf 30239321546759) (lf 30239321546759)) (node (lf 113813212455051) (lf 972852292678778888) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846332147) (lf 90166933291044) (lf 16846332147) (lf 16846332147)) (lf 3408241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833158153) (lf 1080949679992438812) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871749) (lf 972867685841567780) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905641205941) (lf 9002956954059747770404) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 109960827576454) (lf 112163272884268) (lf 109960827576454) (lf 109960827576454)) (node (lf 29140480991253) (lf 864793387331960872) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108004270019068054) (lf 7453151213295266594824) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 114852675792889672658288700) (lf 9002902918560800620594) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29139004497941) (lf 1080977173353726030) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023577) (lf 900825490670485556) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990851) (lf 6125057704176870785044) (lf 1990851) (lf 1990851)) (node (lf 3195157) (lf 7453376426261984362564) (lf 3195157) (lf 3195157))) (node (node (lf 1319067) (lf 13422133272) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 981902379933450326) (lf 1630403) (lf 1630403)) (node (lf 110016824881924623630630956) (lf 7969939277134040809492) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3342663))) (node (node (node (lf 1089541) (lf 1080971122617221136) (lf 1089541) (lf 1089541)) (node (lf 33538124898341) (lf 9297996768450533867548) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583948817) (lf 93464864456746) (lf 7583948817) (lf 7583948817)) (node (lf 16577781975) (lf 828753597881057318) (lf 16577781975) (lf 16577781975))) (node (node (lf 13758505099) (lf 1135002774548742190) (lf 13758505099) (lf 13758505099)) (node (lf 134702591025331) (lf 136352864600104) (lf 134702591025331) (lf 134702591025331)) (node (lf 50033349713947) (lf 6789149491433807593480) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007727) (lf 882806688208945208) (lf 1007727) (lf 1007727))) (node (node (lf 12282159251) (lf 702640709660016656) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 9298276004821570879540) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676933) (lf 7748380189865518874644) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 1098986069003305028) (lf 3490079) (lf 3490079))) (node (node (lf 10805813393) (lf 864793387331960856) (lf 10805813393) (lf 10805813393)) (node (lf 118211393167559) (lf 9298122895628379537484) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 7305658340891777351716) (lf 1957999) (lf 1957999)) (lf 3359067))) (node (node (node (lf 13221798021) (lf 107212853018652) (lf 13221798021) (lf 13221798021)) (node (lf 16174817455) (lf 8043699236229295472668) (lf 16174817455) (lf 16174817455)) (node (lf 8929206034056095482002) (lf 107759119622212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 1098969576328888358) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956875) (lf 927848738104918074) (lf 9731956875) (lf 9731956875)) (node (lf 65424633258023) (lf 1117024657037197352) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241755165) (lf 828737104401334280) (lf 6241755165) (lf 6241755165)) (node (lf 8658067577) (lf 1062950674377801784) (lf 8658067577) (lf 8658067577))) (node (node (lf 3959660571) (lf 7527136352371890192400) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977645) (lf 1135017069743407162) (lf 35738221977645) (lf 35738221977645)) (node (lf 15503777959) (lf 828743699323617300) (lf 15503777959) (lf 15503777959)) (node (lf 3440943) (lf 9002956974950468698186) (lf 3440943) (lf 3440943))) (node (node (lf 24741763391493) (lf 138551887888408) (lf 24741763391493) (lf 24741763391493)) (node (lf 972888033719779464) (lf 9150666042126304673878) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584194665) (lf 7748461263454904713252) (lf 7584194665) (lf 7584194665)) (lf 3211625))) (node (node (node (lf 7305658333200028598407) (lf 100066497314856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816619602099) (lf 112155286667304) (lf 102816619602099) (lf 102816619602099)) (node (lf 7852466197) (lf 1098993765584617535) (lf 7852466197) (lf 7852466197)) (node (lf 16980599019) (lf 7748524317148222898218) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319057) (lf 1135014321366990912) (lf 1319057) (lf 1319057)) (node (lf 1515577) (lf 1080969471201902636) (lf 1515577) (lf 1515577)) (node (lf 843843) (lf 9002893888271801679880) (lf 843843) (lf 843843)) (node (lf 3162371) (lf 111056849027132) (lf 3162371) (lf 3162371))) (node (node (lf 10478164982626875818004) (lf 1116978477548142616) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1564855) (lf 8043708263219759530048) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 81370840268820) (lf 16040960235) (lf 16040960235)) (node (lf 3375425) (lf 134148204068956) (lf 3375425) (lf 3375425))) (node (node (lf 88859811084653856798556166) (lf 85764860084252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768011) (lf 738671709124853780) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880243) (lf 7748515306650433257508) (lf 16577880243) (lf 16577880243)) (lf 3539313)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 10920940896786378440740) (lf 7084360458003596869660) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 129756131049668) (lf 1098968476817285156) (lf 129756131049668) (lf 129756131049668)) (node (lf 1135043461982863540) (lf 1098968476817260580) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 2885902347) (lf 138549404860460) (lf 2885902347) (lf 2885902347)) (node (lf 33538930286613) (lf 1135009369000722472) (lf 33538930286613) (lf 33538930286613)) (node (lf 8120901719) (lf 9002677715489687502856) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245805) (lf 1098976173398753330) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 83417800140907063963435012) (lf 1117010368419266646) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136902151184567) (lf 1080973873812209716) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 738671706776043540) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 7969903274725300846660) (lf 3408153) (lf 3408153))) (node (node (lf 1269911) (lf 918829986595848216) (lf 1269911) (lf 1269911)) (node (lf 11953940561512599404548) (lf 1080983770759037018) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 110016824881924623227781164) (lf 972858890352525332) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3260747))) (node (node (node (lf 2483200005) (lf 10939105304) (lf 2483200005) (lf 2483200005)) (node (lf 1433647) (lf 7896071240443822080028) (lf 1433647) (lf 1433647)) (node (lf 1513271052682756112) (lf 1062947375842844722) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 66528440393833) (lf 91266444918822) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13758603409) (lf 1116999922052169780) (lf 13758603409) (lf 13758603409)) (node (lf 101716973625493) (lf 1080976068271767592) (lf 101716973625493) (lf 101716973625493)) (node (lf 137453652033738) (lf 8707610875103090622472) (lf 137453652033738) (lf 137453652033738)) (node (lf 115457138689183988937637950) (lf 7969885253729721565240) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429905047) (lf 79167790317584) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078634) (lf 9150449851752004452406) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15369543845) (lf 6789167512429386874900) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 7748542346939895201862) (lf 3227941) (lf 3227941))) (node (node (lf 1319057) (lf 918839882200645656) (lf 1319057) (lf 1319057)) (node (lf 118210990497927) (lf 9298276018015710412876) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175194347) (lf 9002758795676143108132) (lf 16175194347) (lf 16175194347)) (lf 3490139))) (node (node (node (lf 2617319431) (lf 878300893853155356) (lf 2617319431) (lf 2617319431)) (node (lf 16107700398) (lf 7896134290838605381660) (lf 16107700398) (lf 16107700398)) (node (lf 5973368853) (lf 972886377539240006) (lf 5973368853) (lf 5973368853)) (node (lf 136905641107641) (lf 828755793951522858) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11745222795) (lf 1080971125435793466) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 109963242799148) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 891787497708158984) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 909834881834975292) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361555) (lf 9298122862643030704144) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 927851487286640704) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642281) (lf 7748461254658811691028) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227955) (lf 1098989367538188362) (lf 3227955) (lf 3227955))) (node (node (lf 88255274414891845003001860) (lf 1080976068271767576) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 105015306608690) (lf 1663051) (lf 1663051)) (node (lf 17248952557) (lf 8707691955289546227748) (lf 17248952557) (lf 17248952557)) (lf 3178861))) (node (node (node (lf 22541666164743) (lf 119857706909736) (lf 22541666164743) (lf 22541666164743)) (node (lf 133603213615283) (lf 136347495268392) (lf 133603213615283) (lf 133603213615283)) (node (lf 7852302357) (lf 1062968266563772504) (lf 7852302357) (lf 7852302357)) (node (lf 16846315707) (lf 9002956957358282653738) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 119860190797914) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 113263120072748) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892581) (lf 8707773004689676255240) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 115454895603772) (lf 3293443) (lf 3293443))) (node (node (lf 10478164998020239958036) (lf 100059182333976) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 11806492703664705601592) (lf 9150666030031676768320) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943819) (lf 7748515297854340235284) (lf 16040943819) (lf 16040943819)) (lf 3522881)) (node (node (lf 127005338427527) (lf 918820090991149084) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058124478159274122) (lf 909808494965243924) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 8707745998485074772004) (lf 2007157) (lf 2007157)) (lf 3252619))))) (node (node (node (node (node (lf 90117) (lf 3539321) (lf 90117) (lf 90117)) (node (lf 8486322024707295297670) (lf 783712100156801052) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688581) (lf 1062930883168428052) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727597867061) (lf 909817290856939556) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9740061028098951421958) (lf 98966985670700) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1482805) (lf 927840484519739432) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 129749620686943) (lf 119311441748167) (lf 119311441748167)) (node (lf 70926889492541) (lf 9002839868166017318962) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12013723795) (lf 927853686511222860) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 1080981565829988396) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925351) (lf 8707809033486695284744) (lf 1925351) (lf 1925351)) (node (lf 3211529) (lf 1098997064119550012) (lf 3211529) (lf 3211529))) (node (node (lf 270359) (lf 117653515862040) (lf 270359) (lf 270359)) (node (lf 17248559289) (lf 1117004871196672076) (lf 17248559289) (lf 17248559289)) (node (lf 1941613) (lf 9002893894868871446548) (lf 1941613) (lf 1941613)) (lf 3260741))) (node (node (node (lf 1597575) (lf 95668450910254) (lf 1597575) (lf 1597575)) (node (lf 90068884532266470469812234) (lf 9150395794262824747036) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130855776895174) (lf 91265841201190) (lf 130855776895174) (lf 130855776895174)) (node (lf 8121147447) (lf 765703203097755686) (lf 8121147447) (lf 8121147447))) (node (node (lf 1400971) (lf 864786796906020910) (lf 1400971) (lf 1400971)) (node (lf 33538661720085) (lf 1080969471201902632) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711885015) (lf 7969732104954111623176) (lf 16711885015) (lf 16711885015)) (node (lf 140754468946156) (lf 972878680487854136) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 98966516703378) (lf 1135039058432458864) (lf 98966516703378) (lf 98966516703378)) (node (lf 136352328261814) (lf 9298077846437966217268) (lf 136352328261814) (lf 136352328261814)) (node (lf 7852630117) (lf 738671709728833556) (lf 7852630117) (lf 7852630117)) (node (lf 3440925) (lf 945863680867319876) (lf 3440925) (lf 3440925))) (node (node (lf 855771900466610318) (lf 1116991671687872536) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1026930679425286276) (lf 1135043458961997944) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104396091597) (lf 1062930883168501780) (lf 139104396091597) (lf 139104396091597)) (lf 3260753))) (node (node (node (lf 11074084997) (lf 112161125400600) (lf 11074084997) (lf 11074084997)) (node (lf 11745452175) (lf 963880281889751068) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020456222074355730) (lf 129749620613180) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66527500640313) (lf 882796792604295206) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 112160656195722) (lf 918841538581725238) (lf 112160656195722) (lf 112160656195722)) (node (lf 1098979476296319140) (lf 1117005965339246632) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6241869901) (lf 801715504489578504) (lf 6241869901) (lf 6241869901)) (node (lf 2056439) (lf 945857083797553208) (lf 2056439) (lf 2056439))) (node (node (lf 31338296188937) (lf 837748699420786704) (lf 31338296188937) (lf 31338296188937)) (node (lf 35738222026781) (lf 9298077847537477845046) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 9002776801278559600660) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 1098987168514932806) (lf 3309863) (lf 3309863))) (node (node (lf 417827) (lf 1135012667535654936) (lf 417827) (lf 417827)) (node (lf 8486466154191170060422) (lf 9150566958536455831630) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943791) (lf 6789203550022498926628) (lf 16040943791) (lf 16040943791)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 963877533110681628) (lf 11208302727) (lf 11208302727)) (node (lf 32439284441139) (lf 9150548916650155622428) (lf 32439284441139) (lf 32439284441139)) (node (lf 5570600981) (lf 972888576562495562) (lf 5570600981) (lf 5570600981)) (node (lf 1153058410315055288) (lf 882798990016872490) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7600842263877932630150) (lf 918841539252813888) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968418983) (lf 864793387331960876) (lf 135801968418983) (lf 135801968418983)) (node (lf 1769632) (lf 1062924286098374664) (lf 1769632) (lf 1769632)) (node (lf 17249050817) (lf 1062957271447273532) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698111123) (lf 837755296490422296) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 1135017070146060352) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196226605860028456) (lf 9002839851673342902292) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359031) (lf 1062964968028864594) (lf 3359031) (lf 3359031))) (node (node (lf 1026919682161262724) (lf 1080977167783411736) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 99740291233316286277107722) (lf 882780300131205128) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255332403) (lf 945846087204700196) (lf 8255332403) (lf 8255332403)) (lf 3342701)))) (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (node (lf 31338833174537) (lf 109961632120860) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315497029) (lf 882795693293994020) (lf 7315497029) (lf 7315497029)) (node (lf 139104933028083) (lf 945846087875969060) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 900799099506311300) (lf 107215269134380) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538661834789) (lf 109963377033256) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116164807) (lf 6789068426640514777096) (lf 135804116164807) (lf 135804116164807)) (node (lf 68726792364093) (lf 1098976173398392882) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161436819) (lf 1117004870861127756) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119897) (lf 1135039055815114796) (lf 66524279119897) (lf 66524279119897)) (node (lf 1990891) (lf 1098953083654471688) (lf 1990891) (lf 1990891)) (node (lf 3457291) (lf 129749620686908) (lf 3457291) (lf 3457291))) (node (node (lf 188431) (lf 98959536521240) (lf 188431) (lf 188431)) (node (lf 614467) (lf 1080977173689270350) (lf 614467) (lf 614467)) (node (lf 62129722466349) (lf 909808494763917332) (lf 62129722466349) (lf 62129722466349)) (lf 3211591))) (node (node (node (lf 1335443) (lf 878307490117713936) (lf 1335443) (lf 1335443)) (node (lf 1053937981793255562) (lf 7084387479601361141788) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071970524325265550) (lf 909820589593149482) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130775) (lf 828753594928267302) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624369291) (lf 918841538044854318) (lf 13624369291) (lf 13624369291)) (node (lf 93091568025198314593337364) (lf 113263120072744) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 9002749773083725561864) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056887) (lf 1098979471933276216) (lf 1056887) (lf 1056887))) (node (node (lf 3691192343) (lf 918813493921251344) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487963) (lf 9150548929844295155764) (lf 33539064487963) (lf 33539064487963)) (node (lf 7852564517) (lf 6789149498030877360148) (lf 7852564517) (lf 7852564517)) (node (lf 3408159) (lf 9002983993249698086980) (lf 3408159) (lf 3408159))) (node (node (lf 2214797329) (lf 918834384642424856) (lf 2214797329) (lf 2214797329)) (node (lf 12027664488512300269574) (lf 8043744298613848326220) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1135039063399416012) (lf 6789149506826970382372) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3359063))) (node (node (node (lf 1613957) (lf 136352529055768) (lf 1613957) (lf 1613957)) (node (lf 131403384971431) (lf 1135017067730141212) (lf 131403384971431) (lf 131403384971431)) (node (lf 981902380672499858) (lf 945863680263340100) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 113643749955258445145505848) (lf 909818391173873702) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3154255887) (lf 1135014320695902262) (lf 3154255887) (lf 3154255887)) (node (lf 1098979476296204436) (lf 1135024762163740712) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 51133398229021) (lf 7305739390291907379208) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958079) (lf 101162049830968) (lf 1958079) (lf 1958079))) (node (node (lf 84628054252200188107210760) (lf 8855247882485865283600) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064438813) (lf 8855301948771138011194) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911015) (lf 801722103706828820) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 945866978596896842) (lf 3244331) (lf 3244331))) (node (node (lf 1466531) (lf 119860189937688) (lf 1466531) (lf 1466531)) (node (lf 119310502125705) (lf 8855419057754612645974) (lf 119310502125705) (lf 119310502125705)) (node (lf 1974385) (lf 828752495416639524) (lf 1974385) (lf 1974385)) (lf 3309923))) (node (node (node (lf 11208417415) (lf 1135014318951071772) (lf 11208417415) (lf 11208417415)) (node (lf 92487031319406406334308386) (lf 102258474057768) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 6241853461) (lf 1098989367538212938) (lf 6241853461) (lf 6241853461)) (node (lf 8389615675) (lf 7453367404769078444074) (lf 8389615675) (lf 8389615675))) (node (node (lf 1224996691971784712) (lf 981891934036115520) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 9076653869361651925142) (lf 1135009369000722476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 7969876220142187741192) (lf 876645) (lf 876645)) (node (lf 2105585) (lf 1062958370958917692) (lf 2105585) (lf 2105585))) (node (node (lf 8043618171440365453450) (lf 927827290380009496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 9150503900445091135552) (lf 516143) (lf 516143)) (node (lf 7315742795) (lf 945837291111677972) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 9003074072938827055186) (lf 3359035) (lf 3359035))) (node (node (lf 56628540153895) (lf 1117010363385823256) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221707) (lf 74773166784520) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443662547) (lf 1062939679261163556) (lf 16443662547) (lf 16443662547)) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 57728185999397) (lf 1116978477548273692) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980293) (lf 90166329573412) (lf 13758980293) (lf 13758980293)) (node (lf 139104664461493) (lf 972867686445547556) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 109960827576452) (lf 117658683621420) (lf 109960827576452) (lf 109960827576452)) (node (lf 64324987412517) (lf 109963645501480) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108004270018969750) (lf 7748299118475156291592) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 114852675792889672121417788) (lf 9002920932959310135346) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946361877) (lf 1135020368882270286) (lf 1946361877) (lf 1946361877)) (node (lf 66524279021593) (lf 7527136372163099492404) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990819) (lf 6272631656766815633428) (lf 1990819) (lf 1990819)) (node (lf 3227925) (lf 891820484533469252) (lf 3227925) (lf 3227925))) (node (node (lf 1319063) (lf 112155286667288) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 1080981571735781462) (lf 1663171) (lf 1663171)) (node (lf 110016382146554406048989228) (lf 945837291782946836) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3162443))) (node (node (node (lf 1409359877) (lf 1116999919636250640) (lf 1409359877) (lf 1409359877)) (node (lf 59926403964965) (lf 900825489059872796) (lf 59926403964965) (lf 59926403964965)) (node (lf 7583932433) (lf 93465468461098) (lf 7583932433) (lf 7583932433)) (node (lf 16577781943) (lf 8707691956389057855526) (lf 16577781943) (lf 16577781943))) (node (node (lf 13758603403) (lf 1135014320159031342) (lf 13758603403) (lf 13758603403)) (node (lf 99517816152213) (lf 138551887888424) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608357357961242) (lf 747672308961034248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007711) (lf 882806689014251576) (lf 1007711) (lf 1007711))) (node (node (lf 14429642899) (lf 900805697044971536) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109995) (lf 900825490804703286) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676901) (lf 747678908178284564) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 1062957271447568452) (lf 3522847) (lf 3522847))) (node (node (lf 12953329821) (lf 918836583665713176) (lf 12953329821) (lf 12953329821)) (node (lf 127007486189767) (lf 9298140910026889052236) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211023) (lf 7969741127546529169444) (lf 7584211023) (lf 7584211023)) (lf 3391835))) (node (node (node (lf 1105927) (lf 89620667007004) (lf 1105927) (lf 1105927)) (node (lf 16174669969) (lf 8855355975473992138780) (lf 16174669969) (lf 16174669969)) (node (lf 6241853523) (lf 1062957271447494724) (lf 6241853523) (lf 6241853523)) (node (lf 136905775325369) (lf 1062940778773151782) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9731956871) (lf 963877535123947578) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 1135039055815114792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369885) (lf 828737105206640648) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 1098979471933636664) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 1080973871396290576) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977629) (lf 9298077849736501100602) (lf 35738221977629) (lf 35738221977629)) (node (lf 1108016365720617126) (lf 7231952420594004721684) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457327) (lf 9002983996548232970314) (lf 3457327) (lf 3457327))) (node (node (lf 55528357437477) (lf 927853678659469336) (lf 55528357437477) (lf 55528357437477)) (node (lf 110514207752328) (lf 9298239994716249522262) (lf 110514207752328) (lf 110514207752328)) (node (lf 8657969257) (lf 7969822192339821985828) (lf 8657969257) (lf 8657969257)) (lf 3228009))) (node (node (node (lf 1122313) (lf 102265520603176) (lf 1122313) (lf 1122313)) (node (lf 100617462112403) (lf 113254932512808) (lf 100617462112403) (lf 100617462112403)) (node (lf 7852499013) (lf 1098993765584724050) (lf 7852499013) (lf 7852499013)) (node (lf 16980599003) (lf 7748542331546732412970) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805715081) (lf 112163609403468) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136309) (lf 1116998268757737516) (lf 66524279136309) (lf 66524279136309)) (node (lf 942187) (lf 7748524298456525225992) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 111057654333500) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280084) (lf 1134992876326060056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 9150512907644345892928) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 1062930883168141332) (lf 16846266603) (lf 16846266603)) (node (lf 3408193) (lf 1099008059235991644) (lf 3408193) (lf 3408193))) (node (node (lf 88859811120682653817520134) (lf 810733698323644444) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8043708269824413548682) (lf 81368088805396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315731) (lf 7969876235535350530084) (lf 16846315731) (lf 16846315731)) (lf 3178869)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 900818891990007836) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 882796792805621798) (lf 1695823) (lf 1695823)) (node (lf 1117027414004498612) (lf 1062939679261524004) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5033517067) (lf 138551552344108) (lf 5033517067) (lf 5033517067)) (node (lf 64325524332597) (lf 109964048203816) (lf 64325524332597) (lf 64325524332597)) (node (lf 5973401625) (lf 6125057697579801018376) (lf 5973401625) (lf 5973401625)) (node (lf 141304224719085) (lf 9003074055346641010738) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 99516339626131) (lf 1135024766928781398) (lf 99516339626131) (lf 99516339626131)) (node (lf 136902151184565) (lf 1117002670831239220) (lf 136902151184565) (lf 136902151184565)) (node (lf 7315726437) (lf 7231862348601457147924) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 909834883042984004) (lf 3424537) (lf 3424537))) (node (node (lf 1269903) (lf 864790088797028376) (lf 1269903) (lf 1269903)) (node (lf 125907840344261) (lf 1117012567778066522) (lf 125907840344261) (lf 125907840344261)) (node (lf 139104396091627) (lf 9002983966861419020308) (lf 139104396091627) (lf 139104396091627)) (lf 3293515))) (node (node (node (lf 4630683653) (lf 13086588952) (lf 4630683653) (lf 4630683653)) (node (lf 11142328850567594852390) (lf 8855301932278463594524) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 184725470298128) (lf 1098983324385181746) (lf 184725470298128) (lf 184725470298128)) (node (lf 70926621122665) (lf 1062940778772791334) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13758603397) (lf 1135006073083625524) (lf 13758603397) (lf 13758603397)) (node (lf 134702591025317) (lf 1117004865827602472) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410617757850) (lf 9002758780282980319240) (lf 120410617757850) (lf 120410617757850)) (node (lf 2105595) (lf 8707755016679445807160) (lf 2105595) (lf 2105595))) (node (node (lf 13745439023113) (lf 810727101253877776) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998078618) (lf 963880283634581558) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1099008066820014244) (lf 765693304540315668) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3309861) (lf 9002920943954426413126) (lf 3309861) (lf 3309861))) (node (node (lf 1581217) (lf 927847081589604376) (lf 1581217) (lf 1581217)) (node (lf 118211393151111) (lf 8043744299713359953998) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194343) (lf 6789167521225479897124) (lf 16175194343) (lf 16175194343)) (lf 3539291))) (node (node (node (lf 4764803079) (lf 819744752848519196) (lf 4764803079) (lf 4764803079)) (node (lf 16107552912) (lf 8043708243428550230044) (lf 16107552912) (lf 16107552912)) (node (lf 6241804357) (lf 108858027245638) (lf 6241804357) (lf 6241804357)) (node (lf 141303956054201) (lf 7231952432688632627242) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 13892706443) (lf 1135009371618508858) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 1080962874132037676) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 909801896486076424) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 945863679390810172) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537361547) (lf 9298275985030361579536) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 963880284305670208) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860044900) (lf 7969822183543728963604) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277107) (lf 1098989367538286666) (lf 3277107) (lf 3277107))) (node (node (lf 88255274414894044026257412) (lf 1117004865827602456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 50033081294923) (lf 12818571324) (lf 50033081294923) (lf 50033081294923)) (node (lf 140753663541484) (lf 9002839860469435924516) (lf 140753663541484) (lf 140753663541484)) (lf 3195245))) (node (node (node (lf 22541666230281) (lf 131952334995496) (lf 22541666230281) (lf 22541666230281)) (node (lf 6863008549520194945170) (lf 138546786959400) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 47834326425623) (lf 1098997064119607384) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250203) (lf 1062942977796309034) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 131954818703472) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 131954818023468) (lf 31339772715033) (lf 31339772715033)) (node (lf 1925349) (lf 9002920909869565952008) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 115455700910140) (lf 3318163) (lf 3318163))) (node (node (lf 10537361557) (lf 105557411561496) (lf 10537361557) (lf 10537361557)) (node (lf 96718788228421268288241696) (lf 927853686846767180) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040943787) (lf 7969876226739257507860) (lf 16040943787) (lf 16040943787)) (lf 3547567)) (node (node (lf 819750800901554310) (lf 963856087935942684) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1679437) (lf 972858889748545556) (lf 1679437) (lf 1679437)) (node (lf 8121131123) (lf 9002893903664964468772) (lf 8121131123) (lf 8121131123)) (lf 3375481))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (node (lf 31338833174565) (lf 810733698323677212) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710789) (lf 1098983322371915796) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121131061) (lf 909817291662245924) (lf 8121131061) (lf 8121131061))) (node (node (lf 9740061028098951421956) (lf 100066497314860) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 33538930286643) (lf 1080962874132037672) (lf 33538930286643) (lf 33538930286643)) (node (lf 119311441748119) (lf 134148204068959) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727329366109) (lf 882803388063383602) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 963882483530252364) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 1117010363385823276) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990887) (lf 9002956938666584981512) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 6980075580) (lf 3293449) (lf 3293449))) (node (node (lf 778273) (lf 131948911853592) (lf 778273) (lf 778273)) (node (lf 1153027620231119008) (lf 1135019269706186828) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129722712109) (lf 7453376399873705295892) (lf 62129722712109) (lf 62129722712109)) (lf 3293509))) (node (node (node (lf 1204363) (lf 878287698908119056) (lf 1204363) (lf 1204363)) (node (lf 102816082649227) (lf 9297969746852769595420) (lf 102816082649227) (lf 102816082649227)) (node (lf 113813011087502) (lf 91266445205542) (lf 113813011087502) (lf 113813011087502)) (node (lf 7986667575) (lf 8707628905994274553894) (lf 7986667575) (lf 7986667575))) (node (node (lf 1663115) (lf 878307492130979886) (lf 1663115) (lf 1663115)) (node (lf 64325524299813) (lf 1116998268757737512) (lf 64325524299813) (lf 64325524299813)) (node (lf 16711885001) (lf 738665111853760520) (lf 16711885001) (lf 16711885001)) (node (lf 139105000128748) (lf 101161244262456) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 98966046916740) (lf 1135039060579942512) (lf 98966046916740) (lf 98966046916740)) (node (lf 136352328261812) (lf 8855364995867386429492) (lf 136352328261812) (lf 136352328261812)) (node (lf 7315693637) (lf 8707601874500905631764) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 9002956971651933814852) (lf 3490077) (lf 3490077))) (node (node (lf 2214830105) (lf 1135006070465789976) (lf 2214830105) (lf 2214830105)) (node (lf 1026932878448541828) (lf 8855365009061525962828) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9298240007368016167116) (lf 1098959680724336660) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3293521))) (node (node (node (lf 13221568645) (lf 112163272884248) (lf 13221568645) (lf 13221568645)) (node (lf 16040452267) (lf 981894680399265820) (lf 16040452267) (lf 16040452267)) (node (lf 133605361377491) (lf 134148203995196) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950943288) (lf 882796793409601574) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 112160656146564) (lf 981884785264377910) (lf 112160656146564) (lf 112160656146564)) (node (lf 1098979476296319124) (lf 981902372551442472) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389369947) (lf 9002812823478508863496) (lf 8389369947) (lf 8389369947)) (node (lf 2056431) (lf 8707809059874974351416) (lf 2056431) (lf 2056431))) (node (node (lf 84628054144109948558278664) (lf 918813493921415184) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723839311931) (lf 900825491073138746) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 6789203541226405904404) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 1098987168515031110) (lf 3326247) (lf 3326247))) (node (node (lf 1351843) (lf 112163608428568) (lf 1351843) (lf 1351843)) (node (lf 8486466157489704943750) (lf 9298140911126400680014) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 801730897652367396) (lf 16040911055) (lf 16040911055)) (lf 3514795))) (node (node (node (lf 13355786375) (lf 981891931620196380) (lf 13355786375) (lf 13355786375)) (node (lf 32439284424723) (lf 9298122869240100470812) (lf 32439284424723) (lf 32439284424723)) (node (lf 7852417045) (lf 111057050501194) (lf 7852417045) (lf 7852417045)) (node (lf 1153058410180837560) (lf 93464662868010) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1187857) (lf 927848738507571264) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 109963645501484) (lf 135801968320663) (lf 135801968320663)) (node (lf 2097312) (lf 1098953083654209544) (lf 2097312) (lf 2097312)) (node (lf 17249018097) (lf 1098986069003108412) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627467) (lf 864776894657298456) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 7600977398250670227520) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 882786895388966932) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 1098993765584699474) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 1117005965339246616) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 891787499385962504) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 972867685371576356) (lf 7718199347) (lf 7718199347)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3416479) (lf 155659) (lf 155659)) (node (lf 57728185999399) (lf 927827290380140572) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315628109) (lf 891802892548751396) (lf 7315628109) (lf 7315628109)) (node (lf 136905641320629) (lf 945846088681275428) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 900799099506311300) (lf 13423108140) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 33538661834773) (lf 1080963973643681832) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108004270019068102) (lf 666607515668217864) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 114852675792889672658419804) (lf 882803389674061874) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7748434236364146507923) (lf 1135019269370642508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 1080973873409556526) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925315) (lf 1062924286098735112) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 134148204068924) (lf 3490065) (lf 3490065))) (node (node (lf 778263) (lf 102258474057752) (lf 778263) (lf 778263)) (node (lf 680003) (lf 1117005970708299854) (lf 680003) (lf 680003)) (node (lf 68726792233005) (lf 8707773011286746021908) (lf 68726792233005) (lf 68726792233005)) (lf 3227975))) (node (node (node (lf 1597587) (lf 109964250185744) (lf 1597587) (lf 1597587)) (node (lf 1053944578863022218) (lf 7896044218846057807900) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7583948877) (lf 945849386612178986) (lf 7583948877) (lf 7583948877)) (node (lf 16712130743) (lf 7231952430489609371686) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624500363) (lf 1080959579020197934) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740197) (lf 119860189937704) (lf 101716973740197) (lf 101716973740197)) (node (lf 67626206978123) (lf 6272640657369000624136) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056863) (lf 7453367412465659838520) (lf 1056863) (lf 1056863))) (node (node (lf 5838675991) (lf 927820693310210064) (lf 5838675991) (lf 5838675991)) (node (lf 67624059232307) (lf 9150566944242804670516) (lf 67624059232307) (lf 67624059232307)) (node (lf 6778560549) (lf 747678906030800916) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 107759119597636) (lf 3440927) (lf 3440927))) (node (node (lf 4362346521) (lf 981884780365135896) (lf 4362346521) (lf 4362346521)) (node (lf 12027736546106338197510) (lf 8855401037858544992332) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135037413930598604) (lf 747687702123823140) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3424599))) (node (node (node (lf 11074183301) (lf 138551552344088) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959233624260750) (lf 7600977378459460927516) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771729391762) (lf 972885278027612228) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955257345633878072) (lf 9002956955159259398182) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5301739535) (lf 878307492936286266) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 1080983764853276712) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 7453313342881852227592) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058960071049406) (lf 1062950674377703480) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 84628054252200188107194376) (lf 9150395787665754980368) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723570860077) (lf 9298023806540972556346) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781959) (lf 801722104512135188) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 945866979402203210) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 131954818023448) (lf 1351717) (lf 1351717)) (node (lf 119310502109321) (lf 9150566962934502342742) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856946281) (lf 7231952429390097743908) (lf 62129856946281) (lf 62129856946281)) (lf 3342691))) (node (node (node (lf 13355901063) (lf 10939105320) (lf 13355901063) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 105557411594280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852466245) (lf 115455097012306) (lf 7852466245) (lf 7852466245)) (node (lf 8255135803) (lf 882798991627550762) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187983) (lf 1080971125838446656) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651826838) (lf 109964048203820) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 876647) (lf 882780299929878536) (lf 876647) (lf 876647)) (node (lf 17248952513) (lf 1098987168514752572) (lf 17248952513) (lf 17248952513))) (node (node (lf 1286173) (lf 963856087935844376) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 9298077853035035983936) (lf 1581247) (lf 1581247)) (node (lf 7315742763) (lf 972858889278554132) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 1098997064119681112) (lf 3391803) (lf 3391803))) (node (node (lf 88858040197222780681601030) (lf 1135024762163740696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 1062924286098661384) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 1098968476816998436) (lf 16443662515) (lf 16443662515)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 1134992876326191132) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906480331) (lf 90166933577764) (lf 15906480331) (lf 15906480331)) (node (lf 1135043461982863588) (lf 90166933553188) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1138699) (lf 131952334995500) (lf 1138699) (lf 1138699)) (node (lf 64324987412501) (lf 1080966172666970152) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108003719927611542) (lf 666607517815701512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 114852565098911132447113276) (lf 9002983983354093436978) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3556974613) (lf 981902379597906006) (lf 3556974613) (lf 3556974613)) (node (lf 106115288719541) (lf 9150449850652492824628) (lf 106115288719541) (lf 106115288719541)) (node (lf 1597603) (lf 6567779561946705330196) (lf 1597603) (lf 1597603)) (node (lf 3293461) (lf 9002902928456405270596) (lf 3293461) (lf 3293461))) (node (node (lf 1319055) (lf 131948911886360) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 1117010368754810966) (lf 1728707) (lf 1728707)) (node (lf 110016824881924623630434348) (lf 945837292588253204) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3195211))) (node (node (node (lf 2483101701) (lf 1135014318145765392) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723179) (lf 7527136358968959959068) (lf 59927477723179) (lf 59927477723179)) (node (lf 184725470298188) (lf 1062942977796333610) (lf 184725470298188) (lf 184725470298188)) (node (lf 16577650871) (lf 9002839861568947552294) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537279621) (lf 837768497676632116) (lf 10537279621) (lf 10537279621)) (node (lf 134702322573477) (lf 927853678659469352) (lf 134702322573477) (lf 134702322573477)) (node (lf 104576584825608357357895706) (lf 7969741112153366380552) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 8707746009480191049784) (lf 974959) (lf 974959))) (node (node (lf 12282159239) (lf 7526974222785304559632) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 7527136373262611120182) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443547845) (lf 747678908983590932) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 1098986069003403332) (lf 3178789) (lf 3178789))) (node (node (lf 1319069) (lf 1135009369000722456) (lf 1319069) (lf 1319069)) (node (lf 113812943986823) (lf 9150666036628746534988) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584210991) (lf 747687705076613156) (lf 7584210991) (lf 7584210991)) (lf 3440987))) (node (node (node (lf 1006706695) (lf 783715955829489692) (lf 1006706695) (lf 1006706695)) (node (lf 16174817425) (lf 9150503880653881835548) (lf 16174817425) (lf 16174817425)) (node (lf 5973368901) (lf 1098986069003329604) (lf 5973368901) (lf 5973368901)) (node (lf 141303956283609) (lf 1098969576328986662) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 11745239183) (lf 981891933633462330) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 1135043453861691432) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718491165) (lf 8707691939896383438856) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067521) (lf 9003074058645175894072) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959644179) (lf 1117002668415320080) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311925) (lf 8043744288718243676218) (lf 68723839311925) (lf 68723839311925)) (node (lf 66528037642343) (lf 7305739396888977145876) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522863) (lf 111057654480970) (lf 3522863) (lf 3522863))) (node (node (lf 88255274414894044227608610) (lf 963882476215304216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 118760746303624) (lf 9298276023513268551766) (lf 118760746303624) (lf 118760746303624)) (node (lf 13577380161132323242088) (lf 828752497564123172) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3309929))) (node (node (node (lf 13745036271623) (lf 13423370280) (lf 13745036271623) (lf 13745036271623)) (node (lf 133602945179827) (lf 117653515894824) (lf 133602945179827) (lf 133602945179827)) (node (lf 6241689621) (lf 118753631895640) (lf 6241689621) (lf 6241689621)) (node (lf 16980598971) (lf 945849387216158762) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 113263121031246) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 1135012667535654956) (lf 35737953558569) (lf 35737953558569)) (node (lf 876611) (lf 7969885227341442498568) (lf 876611) (lf 876611)) (node (lf 3219847) (lf 1062960569982206012) (lf 3219847) (lf 3219847))) (node (node (lf 10478164998020239958042) (lf 2953117720) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1581121) (lf 8043744292016778559552) (lf 1581121) (lf 1581121)) (node (lf 15906726091) (lf 1098959680723976212) (lf 15906726091) (lf 15906726091)) (node (lf 3440961) (lf 1099008059235991656) (lf 3440961) (lf 3440961))) (node (node (lf 100617059360903) (lf 864776894657396764) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634004080183119200394) (lf 105013293056020) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315699) (lf 882795693092667428) (lf 16846315699) (lf 16846315699)) (lf 3277173)))) (node (node (node (node (lf 1138823) (lf 3441023) (lf 1138823) (lf 1138823)) (node (lf 32438613270539) (lf 7896017197248293535772) (lf 32438613270539) (lf 32438613270539)) (node (lf 5302214727) (lf 891803992060379174) (lf 5302214727) (lf 5302214727)) (node (lf 1135041812513980596) (lf 1098968476817358884) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9814001136677396004875) (lf 810743601377476654) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 31339638464533) (lf 918839882200645672) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882073) (lf 6272631650169745866760) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606975724) (lf 882806686598266936) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 99516339626117) (lf 1080983770423492698) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565532897460) (lf 1135017069340753972) (lf 105565532897460) (lf 105565532897460)) (node (lf 7852597349) (lf 7453223277486374420500) (lf 7852597349) (lf 7852597349)) (node (lf 3490073) (lf 9002920942854914785348) (lf 3490073) (lf 3490073))) (node (node (lf 1564827) (lf 109963242799128) (lf 1564827) (lf 1564827)) (node (lf 1026932878649893058) (lf 1135026966287581274) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 132507057873101) (lf 81370840530964) (lf 132507057873101) (lf 132507057873101)) (lf 3178833))) (node (node (node (lf 4630814725) (lf 95668450738200) (lf 4630814725) (lf 4630814725)) (node (lf 11142328850567594852366) (lf 9298023790048298139676) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 184725470281744) (lf 107758515421244) (lf 184725470281744) (lf 184725470281744)) (node (lf 66528306077785) (lf 1098969576328626214) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85771571773572) (lf 837769597188259894) (lf 85771571773572) (lf 85771571773572)) (node (lf 134702591025301) (lf 1135019264605519912) (lf 134702591025301) (lf 134702591025301)) (node (lf 137453652033690) (lf 6789167505832317108232) (lf 137453652033690) (lf 137453652033690)) (node (lf 2105591) (lf 7969903268128231079992) (lf 2105591) (lf 2105591))) (node (node (lf 18143619751945) (lf 109960826781712) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126004372998013082) (lf 1080973873946427446) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892455) (lf 7231889370199221420052) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 945864780378947654) (lf 3326245) (lf 3326245))) (node (node (lf 303139) (lf 981890277923356696) (lf 303139) (lf 303139)) (node (lf 8486466157489772093634) (lf 9150548944137946316878) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194319) (lf 7748398213060121411620) (lf 16175194319) (lf 16175194319)) (lf 3178845))) (node (node (node (lf 4765048839) (lf 878301993364799516) (lf 4765048839) (lf 4765048839)) (node (lf 131954281660560) (lf 9150512887853136592924) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852499027) (lf 1062958370959122502) (lf 7852499027) (lf 7852499027)) (node (lf 1153058410315284696) (lf 7305739408983605051434) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 11745222791) (lf 1135014320964337722) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 1116991671687872556) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 945830694041911304) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 972885277557686332) (lf 17249050873) (lf 17249050873))) (node (node (lf 12550643867) (lf 85764591550488) (lf 12550643867) (lf 12550643867)) (node (lf 33538661785629) (lf 981894682815184960) (lf 33538661785629) (lf 33538661785629)) (node (lf 13282160193960349040680) (lf 828743701471100948) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309875) (lf 9003074068540780544074) (lf 3309875) (lf 3309875))) (node (node (lf 98967120789636) (lf 1135019264605519896) (lf 98967120789636) (lf 98967120789636)) (node (lf 99740291233317385855918146) (lf 107764958093380) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1990771) (lf 882795691481989156) (lf 1990771) (lf 1990771)) (lf 3244397))) (node (node (node (lf 9739988966106397196292) (lf 136350381572136) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8929043885775664726162) (lf 1116988373152940072) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426780905495) (lf 6980100188) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846119099) (lf 1098971775352143914) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 136352865214584) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 136352864600108) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990885) (lf 7969939270536971042824) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 1062964968028782652) (lf 3326211) (lf 3326211))) (node (node (lf 10805813397) (lf 13422100504) (lf 10805813397) (lf 10805813397)) (node (lf 11806492703664705601568) (lf 963882483865796684) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250187) (lf 882786896999645204) (lf 16846250187) (lf 16846250187)) (lf 3178821)) (node (node (lf 1035927981531652258) (lf 1080949679992406044) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5167996997) (lf 105013293318164) (lf 5167996997) (lf 5167996997)) (node (lf 66528306159669) (lf 7748524313849688014884) (lf 66528306159669) (lf 66528306159669)) (lf 3424633))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 819740897712635932) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625469003) (lf 1098959680724262932) (lf 59929625469003) (lf 59929625469003)) (node (lf 8389566517) (lf 8707773020082839044132) (lf 8389566517) (lf 8389566517))) (node (node (lf 110510650499207) (lf 102265520603180) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339638579237) (lf 1116991671687872552) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415303) (lf 1099008059235991647) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366077) (lf 97863514685490) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013756563) (lf 981896882039767116) (lf 12013756563) (lf 12013756563)) (node (lf 31339638497305) (lf 1080983764853276716) (lf 31339638497305) (lf 31339638497305)) (node (lf 1892547) (lf 972852293282758664) (lf 1892547) (lf 1892547)) (node (lf 3326217) (lf 129749620588604) (lf 3326217) (lf 3326217))) (node (node (lf 221207) (lf 136347495235608) (lf 221207) (lf 221207)) (node (lf 565315) (lf 963883583377424462) (lf 565315) (lf 565315)) (node (lf 68727060930637) (lf 8707754996888236507156) (lf 68727060930637) (lf 68727060930637)) (lf 3342661))) (node (node (node (lf 1335435) (lf 107212047712272) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 7896026204447548293148) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130855776895118) (lf 882798991828877354) (lf 130855776895118) (lf 130855776895118)) (node (lf 16712130803) (lf 801731997163995174) (lf 16712130803) (lf 16712130803))) (node (node (lf 11476787339) (lf 109964250431534) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299797) (lf 1135012667535654952) (lf 64325524299797) (lf 64325524299797)) (node (lf 136354006221000) (lf 738665112659066888) (lf 136354006221000) (lf 136354006221000)) (node (lf 140754468897004) (lf 101162049568824) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 810733704834072708) (lf 1135043458626453624) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 9150512901047276126260) (lf 1531963) (lf 1531963)) (node (lf 7315693605) (lf 9002749779680795328532) (lf 7315693605) (lf 7315693605)) (node (lf 3522845) (lf 972885277826285636) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 864791188308672536) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 9150512914241415659596) (lf 1630279) (lf 1630279)) (node (lf 1135039063399416036) (lf 9003074038853966594068) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3342673))) (node (node (node (lf 1220741) (lf 117658683621400) (lf 1220741) (lf 1220741)) (node (lf 11745419407) (lf 1080973872201596956) (lf 11745419407) (lf 11745419407)) (node (lf 120410953375891) (lf 891820484734795844) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950812216) (lf 9002893904764476096550) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 112160656195716) (lf 1080963977066709046) (lf 112160656195716) (lf 112160656195716)) (node (lf 9002839869819446395028) (lf 1080981565829988392) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241869853) (lf 828737102253850632) (lf 6241869853) (lf 6241869853)) (node (lf 2056383) (lf 9002956965054864048184) (lf 2056383) (lf 2056383))) (node (node (lf 84628054252200188107210772) (lf 1080943082922672144) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064504365) (lf 7527136375461634375738) (lf 33539064504365) (lf 33539064504365)) (node (lf 6912794663) (lf 801722101559345172) (lf 6912794663) (lf 6912794663)) (node (lf 3375401) (lf 9003074066341757288518) (lf 3375401) (lf 3375401))) (node (node (lf 1368227) (lf 113263120072728) (lf 1368227) (lf 1368227)) (node (lf 119310502125765) (lf 9150666037728258162766) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911023) (lf 801730900605157412) (lf 16040911023) (lf 16040911023)) (lf 3162467))) (node (node (node (lf 11208351879) (lf 1080953531236483100) (lf 11208351879) (lf 11208351879)) (node (lf 63225878470707) (lf 98959536521256) (lf 63225878470707) (lf 63225878470707)) (node (lf 6241853509) (lf 111057654505546) (lf 6241853509) (lf 6241853509)) (node (lf 2056315) (lf 93465468174378) (lf 2056315) (lf 2056315))) (node (node (lf 1140973577) (lf 963875884313002048) (lf 1140973577) (lf 1140973577)) (node (lf 7010591510958326464662) (lf 918836583665713196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17181638816) (lf 7453367386077380771848) (lf 17181638816) (lf 17181638816)) (node (lf 2105593) (lf 945864778902454332) (lf 2105593) (lf 2105593))) (node (node (lf 14698111115) (lf 109961631989784) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 7896125303430559924288) (lf 516155) (lf 516155)) (node (lf 7449976939) (lf 891794094777925652) (lf 7449976939) (lf 7449976939)) (node (lf 3506487) (lf 1062964968028962898) (lf 3506487) (lf 3506487))) (node (node (lf 30239724216359) (lf 981902372551442456) (lf 30239724216359) (lf 30239724216359)) (node (lf 120410416455883) (lf 909801897895477256) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577896691) (lf 90166127984676) (lf 16577896691) (lf 16577896691)) (lf 3375473)))) (node (node (node (node (lf 548875) (lf 3441021) (lf 548875) (lf 548875)) (node (lf 57727112241161) (lf 963856087935975452) (lf 57727112241161) (lf 57727112241161)) (node (lf 59929625468997) (lf 909817291058266148) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104933028021) (lf 8707809048879858073636) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 109960357789828) (lf 13423370284) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325524299827) (lf 1116992771199516712) (lf 64325524299827) (lf 64325524299827)) (node (lf 972895731106496662) (lf 7231790284410349322248) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 114852675792889672658419772) (lf 9002893911361545863218) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1220629) (lf 981897981551394894) (lf 1220629) (lf 1220629)) (node (lf 66524816023593) (lf 9150422829054728552500) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925283) (lf 9003074032256896827400) (lf 1925283) (lf 1925283)) (node (lf 3178773) (lf 1099008059235991612) (lf 3178773) (lf 3178773))) (node (node (lf 86441664369572614215221262) (lf 105557411594264) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 1135020369217814606) (lf 1614019) (lf 1614019)) (node (lf 110016824881924623630630988) (lf 9002920916466635718676) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 918841536031588368) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 8855274910680699322396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5302231057) (lf 972870984376451114) (lf 5302231057) (lf 5302231057)) (node (lf 16577880247) (lf 7969822193439333613606) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537279627) (lf 1116988376039227438) (lf 10537279627) (lf 10537279627)) (node (lf 101716973740181) (lf 131954818023464) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398212635) (lf 6567788562548890320904) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007735) (lf 7748515317645549535288) (lf 1007735) (lf 1007735))) (node (node (lf 5838921751) (lf 1080943082922508304) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 9150666023434607001652) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443613413) (lf 7231871355800711905300) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 1062957271447470148) (lf 3473695) (lf 3473695))) (node (node (lf 4362346513) (lf 1116992771199516696) (lf 4362346513) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 9150548943038434689100) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135039063399366860) (lf 7231871364596804927524) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3490135))) (node (node (node (lf 13221666949) (lf 89620666974236) (lf 13221666949) (lf 13221666949)) (node (lf 12953444497) (lf 7896125283639350624284) (lf 12953444497) (lf 12953444497)) (node (lf 1089990970752647314) (lf 107758515617860) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554777) (lf 972868785957175334) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5301985295) (lf 109964250529850) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 1117012562409111592) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389369933) (lf 7969822176946659196936) (lf 8389369933) (lf 8389369933)) (node (lf 2105473) (lf 1098979471933538360) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 900825488254566416) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 1080973874214862906) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 9002812830075578630164) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 8707809069770579001418) (lf 3359023) (lf 3359023))) (node (node (lf 29140078370853) (lf 136352864600088) (lf 29140078370853) (lf 29140078370853)) (node (lf 118760746303684) (lf 9298140915524447191126) (lf 118760746303684) (lf 118760746303684)) (node (lf 70926084186217) (lf 7305739405685070168100) (lf 70926084186217) (lf 70926084186217)) (lf 3178857))) (node (node (node (lf 13356032135) (lf 95668450738216) (lf 13356032135) (lf 13356032135)) (node (lf 92487031319405306755432466) (lf 13422133288) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5973254165) (lf 1062964968028889170) (lf 5973254165) (lf 5973254165)) (node (lf 16980599027) (lf 9002893906963499352106) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187977) (lf 1116999922857476160) (lf 1187977) (lf 1187977)) (node (lf 9076653868811560468630) (lf 918839882200645676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942183) (lf 8707745983091911983112) (lf 942183) (lf 942183)) (node (lf 2105537) (lf 945866977925742652) (lf 2105537) (lf 2105537))) (node (node (lf 51131384569877) (lf 1080949679992307736) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564859) (lf 7896134310629814681664) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 81370034962452) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 129749620686940) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120685952419553314) (lf 1117024657037197336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 120410416439435) (lf 1098953083654496264) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880275) (lf 7453367401470543560740) (lf 16577880275) (lf 16577880275)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 57728185999369) (lf 7527055294175667142684) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906480325) (lf 1062939679261450276) (lf 15906480325) (lf 15906480325)) (node (lf 9298276040563618513076) (lf 1062939679261425700) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 2885804043) (lf 136350381572140) (lf 2885804043) (lf 2885804043)) (node (lf 33538930286629) (lf 1116994970222805032) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 8707529810309797806088) (lf 1777753) (lf 1777753)) (node (lf 114852675792886373586534460) (lf 1098976173398655026) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3557007381) (lf 1080981571400237142) (lf 3557007381) (lf 3557007381)) (node (lf 136901614297269) (lf 9298023803242437673012) (lf 136901614297269) (lf 136901614297269)) (node (lf 8929278100447367282850) (lf 6789140490831622602772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 7748542345840383574084) (lf 3375385) (lf 3375385))) (node (node (lf 1564833) (lf 136347495268376) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 1135024767264325718) (lf 1613893) (lf 1613893)) (node (lf 110016824868412175078228012) (lf 9002956945263654748180) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3244363))) (node (node (node (lf 4630585349) (lf 107212852920344) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723173) (lf 7600923335263932383260) (lf 59927477723173) (lf 59927477723173)) (node (lf 184723188580368) (lf 882803389875388466) (lf 184723188580368) (lf 184723188580368)) (node (lf 2039929) (lf 882796790993616934) (lf 2039929) (lf 2039929))) (node (node (lf 13758505093) (lf 109964250480692) (lf 13758505093) (lf 13758505093)) (node (lf 134702322573461) (lf 963882476215304232) (lf 134702322573461) (lf 134702322573461)) (node (lf 120410684874907) (lf 747672311913824264) (lf 120410684874907) (lf 120410684874907)) (node (lf 974943) (lf 9002893914660080746552) (lf 974943) (lf 974943))) (node (node (lf 14429642887) (lf 7895909104260166680592) (lf 14429642887) (lf 14429642887)) (node (lf 855786745484361882) (lf 8043645207327418089526) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443547813) (lf 9002758786880050085908) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 9003074065242245660740) (lf 3195173) (lf 3195173))) (node (node (lf 12953329809) (lf 109964048203800) (lf 12953329809) (lf 12953329809)) (node (lf 127008023060679) (lf 9298239989218691383372) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449731119) (lf 8707610890496253411364) (lf 7449731119) (lf 7449731119)) (lf 3473755))) (node (node (node (lf 1543577607) (lf 878297595318222876) (lf 1543577607) (lf 1543577607)) (node (lf 12886327440) (lf 9298077833243826683932) (lf 12886327440) (lf 12886327440)) (node (lf 7852466259) (lf 909835982755938374) (lf 7852466259) (lf 7852466259)) (node (lf 141303956283577) (lf 9002812842170206535722) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13892722831) (lf 1080966176089964602) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 864790088797028396) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492372788972978204) (lf 882780298319200264) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8658034801) (lf 891820483057057852) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107389979) (lf 9150548910053085855760) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 918844288031883328) (lf 35738221912093) (lf 35738221912093)) (node (lf 66527500754985) (lf 7453313349478921994260) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162419) (lf 1062960569982353482) (lf 3162419) (lf 3162419))) (node (node (lf 88255274378863047984037892) (lf 981896874993221656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118760746287240) (lf 9298276037806919712880) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175194349) (lf 828752498369429540) (lf 16175194349) (lf 16175194349)) (lf 3342697))) (node (node (node (lf 22541129293831) (lf 112163272884264) (lf 22541129293831) (lf 22541129293831)) (node (lf 102816485367955) (lf 131948911886376) (lf 102816485367955) (lf 102816485367955)) (node (lf 7852498965) (lf 118754235899992) (lf 7852498965) (lf 7852498965)) (node (lf 16846315739) (lf 8707809052178392956970) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 117661167542358) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558553) (lf 112163608428588) (lf 35737953558553) (lf 35737953558553)) (node (lf 106994141370981130044981282) (lf 9002902895471056437256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3285391) (lf 1098989367538040892) (lf 3285391) (lf 3285391))) (node (node (lf 10478164998020038606868) (lf 98959536488472) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11806208975238779568160) (lf 9298122889031309770816) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906726059) (lf 7453367392674450538516) (lf 15906726059) (lf 15906726059)) (lf 3506497)) (node (node (lf 127005875364007) (lf 109961632088092) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634058123378647646346) (lf 882786897200971796) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16309182643) (lf 882795693897973796) (lf 16309182643) (lf 16309182643)) (lf 3309941)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 8043591149838238384156) (lf 58827831877675) (lf 58827831877675)) (node (lf 131405532717255) (lf 945847187588923430) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135043461982748852) (lf 9003074047650059616292) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1171595) (lf 819750800632234030) (lf 1171595) (lf 1171595)) (node (lf 64325255864357) (lf 927847081589604392) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120901657) (lf 6789140484234552836104) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606975724) (lf 891813885987225656) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 810733704834072708) (lf 1135026965952036954) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1116998273120780468) (lf 7896125296833490157620) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 7047258181) (lf 7748371182666264117268) (lf 7047258181) (lf 7047258181)) (node (lf 3375389) (lf 7969939303522319876164) (lf 3375389) (lf 3375389))) (node (node (lf 1237135) (lf 918833285130780696) (lf 1237135) (lf 1237135)) (node (lf 918844288368394372) (lf 1117024662405972080) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139104396091621) (lf 1062930883168403476) (lf 139104396091621) (lf 139104396091621)) (lf 3211601))) (node (node (node (lf 1122437) (lf 107215269134360) (lf 1122437) (lf 1122437)) (node (lf 11142328850567594819598) (lf 918844285615964188) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1728595) (lf 111057050353724) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 7453367402570055188518) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 918820095555354756) (lf 878307492667850806) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 134702322458773) (lf 963883575726948392) (lf 134702322458773) (lf 134702322458773)) (node (lf 137453651968154) (lf 765686707470549000) (lf 137453651968154) (lf 137453651968154)) (node (lf 2105583) (lf 8707773031077955321912) (lf 2105583) (lf 2105583))) (node (node (lf 31337759285257) (lf 1080943082922639376) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 1117002670965456950) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7449944167) (lf 765693306687799316) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 8707809067571555745862) (lf 3162407) (lf 3162407))) (node (node (lf 319523) (lf 1080969471201902616) (lf 319523) (lf 319523)) (node (lf 7896134315035445444742) (lf 9298122896727891165262) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194287) (lf 765702102780821540) (lf 16175194287) (lf 16175194287)) (lf 3195229))) (node (node (node (lf 9597689991) (lf 878307490923020316) (lf 9597689991) (lf 9597689991)) (node (lf 16107700368) (lf 8043744272225569259548) (lf 16107700368) (lf 16107700368)) (node (lf 6241804309) (lf 1098987168514957382) (lf 6241804309) (lf 6241804309)) (node (lf 1153058410315284664) (lf 828755796099006506) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13892706439) (lf 109964049014848) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 1135006070465789996) (lf 135802102669479) (lf 135802102669479)) (node (lf 17248755873) (lf 74772965195784) (lf 17248755873) (lf 17248755873)) (node (lf 17249050865) (lf 107758314094652) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698127515) (lf 85764859985944) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810925) (lf 1080973874617516096) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282196222757368004648) (lf 828743702276407316) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326259) (lf 9002984000946279481426) (lf 3326259) (lf 3326259))) (node (node (lf 125355399856260) (lf 963883575726948376) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 115461539487826) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7852679219) (lf 891802890870947876) (lf 7852679219) (lf 7852679219)) (lf 3260781))) (node (node (node (lf 9740061023700435124228) (lf 138549404860456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8929061900174174208146) (lf 864790088797028392) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215151126) (lf 129749620613212) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298289549712696230074) (lf 1098971775352242218) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 138551888207996) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 138551887888428) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876163) (lf 945830694713180168) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1098993765584617532) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575444) (lf 112155286634520) (lf 87971467575444) (lf 87971467575444)) (node (lf 11806492703664705568800) (lf 981896882375311436) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16846250155) (lf 882786897804951572) (lf 16846250155) (lf 16846250155)) (lf 3195205)) (node (node (lf 1035923583015338118) (lf 1116978477548240924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6241755211) (lf 81370236551188) (lf 6241755211) (lf 6241755211)) (node (lf 8389566579) (lf 9002902910864219226148) (lf 8389566579) (lf 8389566579)) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p25480 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xce61b78338866f0dbc19b4201838e08020fec1c703f9080e0e38202845b0724116427b839609ea13ec1cb04f911461ca845088970e5422541fb838e07ea1e1c39107850b9e1b882e685d70dc4175428183960a0213fc1cb04fd08be0e4822e878b0e441e243c187220f021dec39107790efe1c883be87eb0e4c1fa43f787260fda227c395089d0e161b683849b870e4c6e14f1f87223c7a81dc5331fc9406e0e4901a8a2b145481d41e18a6e07827dac3711f6939360278f888e371ffc38d41ff8aa207fa395c72b031d1ebe3e287ae8ecb1ffc3b24add86b22b72698cd311c99408e12180a704553c7e03785510789036606e80d9005d390600d84ff03bd364628380231fd5115e6c8845708e211b46bc4d919b2211942308d7a9b23364423c8f1e96672ccc720897d05ee2a2a720c30d20452cce4db8b3305f62a6a226c395089934c68278d3108f23902827c46508c234ba817c1c5008640bc27c81dea09b06a41a1815102e5412e2328f20a09311e42328f228e4f1dec393504782ae19b422084b2a05319d419c4d1ba05237c468d845f1be90e8e02283a2951316ec2dc8516934f056401747fd8ffe1ff24bcc9a7151225ec17c897895130c4417f8a88934f0c4c17e830f134d41160208088a02714e480944599b063cac22c8f24a087368479884631ec926be1a18a96889b17dc22642f5935e0bd2820c631076e124a726cd371c9a118c723503f9aea3bfc2318ee4889b042c226503d808e024a81dc5070046080219dc36f06752ce60218a8f80c602224d7c9af061a0bdc54749af954a0bec59c43a580a20e9217ac9af130e0bd44e050398202113a81bc01b0046022281ac54f205d40ce02081212063007c044502f80c608022a7c54f0a961b32136c1c304d940b61ca8101089940ae33a833aa05340a468f845b1a4140a623a84631c153f8636f8fe0a04f1b8c1c25025872a1132811c9a905ea26da810c53303bd407e3ea87058f861c1280ec041011d3c5678a841d1e390cf61b7833ca0371604056822c83c7071429b82b503c5171e28f855e8b87171c2e18516a0331bac27350178d861aec33146fb871615bc37d81c10136088a80ac1c520291e163e187848e2b1f0c38a50158092078a809c05103bd40460da900f8d76139267fccff08ee117c6824cff99fe1194685461f8aa2187a363c6c70d8a1b0c0fb82ef033e0932806c6c70d8a07e4126500b81ae109a804c36d0dde06ec1c250078dde139211ec5b506d6032c11e47e9901620343f450058daa0dea0f0c1c5057e0782801c387081614941cc4fd18a4600d47e850018a461a1c2cb4fff818e1b743664ff98dde3fe27fec09b04411d5e40287569ff7071415c81e1809a07827fcc1bb09cd3fde085845085a70da4169407d806e0e6403e87038e061dfa7fac037073107fe0e3806f049207fa7f9c2d70c3d3fc605283f29fdf057c0ad83f29fdb04cc017815903451d3e40c874e8e432034390466f8c46062a063c6710cde145a061c0c3002a031a7f5c1c703fd3fa605283f48c3f071c30f4dbf81c236fa7f3c0a507ed3f9602481de83170da40f385b5047e062c16a4fe3808e3e5c0174fe18b721b327efc36f0cfa1b327e2c4f71f8a165a7eec52103b13f6e1038fd983ae3f5e03f8fd58e6e1c0e40387029fa703bc0444fd1837a0a9411b81da9f9f06f439a87cf03b218142af41dd80920772332c6750d99198633286bd0cc13f3607280c09f971f7439c4fc9842a075a7e3c4f71f8b1f6440287c69f8715ac2c94fc1807e03bc0604fbf837a0a9411881da9f7b02f40bd817d03453eee3c087dd8ff21f727dcc50109f608aa7dbc5431f6717442ae47499f661d227dac63502720baa3c9c7931f6720143be4fb1803a00540464faf8bea19f413f4fad8a560aa40ed4fab8c6a04e42484fa9825a18840a5864b1f3f1c743e288008b331d8c40c87fa825319cc25e41238252005c0914093814602f2048c093002602422cac3931f3d13ae2cc84eb0b293e9e7cb811e9f4b15ac20385969f3f160405683f4800f35d415d8d50800b001c0028f9e9f47028c120822a9f2f03f407d81a28e7f3e5c39f4dbf8b92109a353c2351b7d0e7e1c7839e8d4b1a9435d86a69f4301b40174f7f83960adc7bf4f9f8bbe09b23a2c2351f251bfe37f87448f1f1f0c3c74f9d900a1e4a3c4c38f07491bce37987889f37001c000854503e11d6e0038005051e1d6a7ccc38f0a720e927cbc8050f9d3e261c78f889f2b20143a44f93800e000c2b682209cd715b42b58e6a9f23002400087d18a860eb237ac6f50fa11d6e19485df04dd1bde37b875a8f171bd43c54f8f838a0ae40ee4f8d871e0e8a37dc3e10df61d327c5c793100a1f627c4c53507493e1e0e281dc8f3703fc09346fb8df61e6a0efc1c503bd3e16402873e8e971fe43a545af838a078a099c133026e00ba2d5c5af09f616aa098c135026200ba7c1c15f0979187e037820086fb0d941be46198c3e13f430c4f7f81fe17b413e4dc382b6057c1fb428988e6116c76341d7837a075a142c2851efe0a246f682871d150a166e1829b050a0a5c6e44f818d821aec0ae833a85130a2414f8dc49eff3dfc6e1cf81051e0a946e14f819bb60a2c7414f7f9b963a041498eaa9efb3a9c2e88ea89ef7019c03581a29eef012c7bb4f79808e049a7bbc4130749) (q (ReplayFast.packedGroup 6 0x16c1d750d78a6a0e8a816c483205943560808124a1a70f341d150d18146089a867c37106e6018c0fd50bb893a42ea866c3670cd61f1a839d07303ad17c62fa85f0a1971bac7fe50c983724062863c0811faa07627d0c1a3020a3e82862c1690cfa12f2861c6e71f7d430637084e4900b2014386c70d06fd42fe0dc84e6a17b189409782d4865f0d8c10d832ea17704b4310847e84e704c4017827305d53f8e05181c91fc542e617f812b0c460b5285bc139092942d63108646820b042408281a2a16706b41aa86d506060dea858c36f02ba068a83dc15d0679415611585c120a940462e480e108513be602781249663028c597c57704552cb601f80bc965701640f94b278cd21a4a590c13909251da63b486b896370e541c984ba962b05740bf43eb87d6059c25f4b0f87ce2b7635d86bf097e066c21349a3a0ca1a424a6c047017922e60cd84be8d9f1bd43bf44b39346426c25989a3036a42542728b310dde2b72259cb2f134612cc4a680b9164242c434085ab0b0e133c78344b3934622e4219843116422c6c59381b5212a404427284e316621b3c37784a1162a2cac0d7837d0eee1dbc83d8b2d0cd211042628ef909661ffc7fb814f06762c3a858d095166142be838837ea15b3e5c0924add95ba2c52855c0410e5e00ba76ecf031ada11e476e4a878e5e02224d1d09d134606e427286e1150e2cc2854c045073d429e38d877506fd41562c084269347427485380c3129a2c544d18b2f14471b7c2d190a09347288c45c843116362c9c37084e509c2064425089a302462cac0899055165a131c2208d6f1b260d0c7fb902b161d41563399054a14f2cc4511909d162a06a438c87770e4a0d6c4d184d3022605e2852c1690675428e27d850b0c35405629b90149f733e1c80a80151f71428635186c50bb5427e0898170a13b1bbc0dd84e4a13706d4843509986fa05d484bc7250eed42563708ff49fdb02d47f6509382b2056c01750918256052a847c5eb205917c62f886cca11b157c37a8736a117370c21550898ce61a8a38cc35b0e310cbe0a8866b065d421e37584e4a10b14d47c650838daa42061be907f8d2641f63fa8772a0f7057c82a50798dea1f6a83bc04b073d41d63708ffca0e71cf43c344b58cda0f6c25a50719fc2052a837c13105d941b633e84c0a0d7044c0a350698c4a04bc24047b1808e02fa38fc7b10e3d419e390872aa0cb1c9c40a506380c63faa830c5310739417e096814a8e331b541be41458e32051282ec5332029416e0af84bea0b315441e1505782a6133433484b4950f288c58a8a8713460c94091830d0226134c6ae505587ce12fa829cfcb0b2d41461f38dbea09f05a433e84bea08f044c0b950358b7e176a386c70d0eed401605280c48fe31de43f84ffd8372139238cc7210e313fd60da84e49fc31c743bb4fdd82a619a422084b29fb716dc11f4fcf8cd212ca7dfc1b509cd1cbe02f806103451be637c872e9f7b063c3e54fad8b7a10a27d4c03f017a3e8e00e8088904316f42ed481f8762124a40ec0431f0d206e08585f704fd20662948fce902f011c7de480d838e40d203ec38700f919be17e866e901700d47ed4807893a3ea222cc45708b120160d380ea8fff136482346718ce23f8237dc09b0df50bd64bc82f48ff30d9480247ef870e3fd23e8c56f1ff91f161c487d08f8700e47d647b98a563efa3bdc1bd1fb9110e0e48fa284d3070c134437f86ca0dfa111c1c1044508860e0822087cb0e2c1f243a987120ea21d7c389075d0b561b482d483e706fc0f941ef837e07ba0f8c1bf03e107b60df81ec847f0dac11f43e187160f8211dc36b047507660de81d883ab06f40ea41db837a076a137c1c304dd09ae0e1826a86f70d941bd437986ca0de21bbc36506ed0e661c3839887570e241d543ad87120eb21c6c38d088512d626c84b48e531dec39447798ef61de23b4c77b0ed11d563bd8754831f1f140c747258f8a1c923b7c7c50f711c363e2870c8e3b1f1438e40118ede004239ec76f0e791c1e3b787068ebf1dbc3af46f98f861be23d2c7c30f491bf63f786fc8fdb1fbc3f647538fde1d4a3b0c7ff0ec11eb63ff87ac813b203404e47f5901a202a3d9c80d0f651db6406876c8f8f20643e3470990321c223d8c8190f611eae40c87aa8ed720643b5476390321d8a3f2c7e50fe91f063f287c08f431fe43d047978ff21e5a3cfc8070f3d1cce40287328de3201437846b990421ae23e6c81b0d711f2e40f86b88f93207435c47c7902e1ae227bc7c909ed1cce3e384f68e631f3427b472f8f9613da0c7c731031d1cb6397818e8e531ccc0c7470b8e5a063a384c729031d0276384809c8dfb1c2c04e40118dfa004237cc6f900211bc63788010a073013c3c4432f86ce0cba259c4d9096511fe26d847e8903136c24043df87160f7a1f1c38b07c50f761c583dca0470724811502986de40a21d1c38f0745409e1b69026874b0e3c1d2502b86de40aa806c39520713fce2a88ff283bb07140ee40dd81ba40327f7c3931fdd3fc61c98ff09fef17dc7fb4fe787263f9a7d7c1cb1f5d3fa61c98fe89f1f01347c7424d86e60932113c1c9044d08ae0e4822a845307241144f7787263dda1d0c38f07410e761c7839c87f30e4c1fc43f387260fca174c37105d10bb61b882ec85df0dc41774449872a112219fc36f067d) (ReplayFast.packedGroup 6 0x64425e523f893e2e7a91ec1b11de148ee252865ca05709c4815523984e240ac91bc19905dd48d609582d2a46712fc25c8163204948c63108480a45f04ac0a349a78142140427f80b5134d48b63fc907d164d407e02d901f224945fe01a917ea457041c0d1522981ae02840528ef124221092913c68b0d0e3b3a912c14b1f3e191a911c13905d948862518662a27344e439a5169803e022a0bcc03d02f1151e2a39168a0e7064c24941838326139a0c0c1a906b61fe20bcd07323c105de0bb818102f1053601c81d6829305340c18148a43f061c0b9521d938a2d5c1888b82a4372d7c59e82f7139926fe18989be80d701ac100521992fa04444fb4e078b12162c5c24def9bde381c6fc84031c2d485e0378fea8e071c0c042520380d6480a90ac5890b162af2909c05923f91cfe2a291990e7e1572908c06d09120f0a907cd7f241b47546d2520b8c4604ac7de520980c60184177518980264622903c30b14cd481620287eea4070b7410052018eca42f28ffcf950fa1407e80f807e9c07009405e4def9c0637d42038dee9c0710142078e02a3fb00dc03f91fb8e061fba8fcc7fd0fd547de30183051d5547d65368a7b068a29aa8f9c0a301812bbe5808ae7068a2bba8f4c76323d10b6616c810304f92a46553834d152147c62a2855d0f9e1f547c287851f360e628f7c5df01ee09ba8b8d17107311bfe8ef86ff233147b6553836313e947ae07b91c4a3d31fec32351e7803a08aa8f2c0a9045544ae27e84f905ae455400f8280a227149c8954805835e20127d9c51b1f65433e14e9112901b433c40651bb8a4246ea8e0c039238119961b786649f6f146c7db510b8a36442a880c36b220112d60ab84b49fbb131c7ee51e18a5a47827e4c0351f91454e10791528e3306a438c47d183821f423e1c1bd0f85478e06b8faca3c300f41cc51df8a3e1fba802c04b0826401280ec065079640728dac51f007a46d2590c63516410ac62f682b10c350b4e31182d2a3bb06d427151db80da0efa2bcc57907f1476603481a2a3af06c406981a2a3ab11cc23c8d9ca3a715140f851d18be209fa778c0d7034521260d68146818f071c1c88551018d211e42388490a2d3b6676c840f080a3bc276ccedf080e3b628e7c5c10a2d2c3e1f38b0f09ca06440ca84bf0d8a109a8e6c5ed0c29472e051822ca39306cc1c251c7880210745d25105889613f488243a58a720e928e2c5df04d9470e3d587faa3830a740ec51bf8a6e46f23c7c78f0e7546f602181dea37708540ec51b98f0246de3ee858ea36b084c0ec510d842a44328d9c0a3045546c62bb8442a35f1c1c3c850c780b2431a8d6c063007e3f4a1d0c53100960e828d5c04b1f1946a63e7855aa34f10745c551098382146c88451a58606468e0a38fe106f5468602490dea33f01340ef46cf804a005409045c78d9e171a7c3c04d1f0d202e02c880aa33b03e4137519b883a46428ccc54500b2083c0f84fc98a423f228cbc52103ad12be0269020895b12bc2568fbca32b15dc2d342b78bda03fc15b827e8df314b437c51938ffa1f228c8c05d0a8e0eb2873c04b0a62439a403c313100d463e27d822ca23f13e488f518d8a6240e28c5c50504f9462600e80bc83df0bcc0f75187a0fa1a3a092c0ff024946162f6861ca3071b6c1bc5181a0fa1a428bfd103010945f61e7808e9fef0e547fb517b808640828bcc2a903b145de3708fbea2eb19f40b4833c93630d6c1a789b0a1031b543349080a0b301bc82c51738dca198a332c6df0cc945c6367855ca2df190c106855ea2db0414812516b8dce3ff28b4c05d03e1459e285822ca2cb1b9432e91638d92176a8b0c4a52031457e33984b8965f0904597515d8a063faa8adc58107ed45660af84c0a21715ac2e8910aa2af150c02d83aca24f150c893515585ae08028a9c545165545462a1855ea29f0b5c13e50b78c6a42da37cc03d03b507ae1bd91490c8d07a60df81e903d61be284cc1a921314536297861c801b0034137514b8cb218628a4c7791005451e137875f0e61451636c91438c8e200c3bc837ea2831b641bf4aeb86b62baa89fc101024144f627d913b8a16185237fc6ff0f0d44e67c281f0a26f005c01280c0a26b15b42c95133807e022c898c01d018144be00b8025017d43fe20a90fea223150c02d9110a25b1cf40ea512b83aa3f2e7e58592a24f016c893512980fe407c2ae5127883a0eb2892c5430ab941e628d85430ba2157483c8592a1eb43d40ec5123853e0762890c217006e1e1c3bf87070dea020417f85c6a23f140c2d6511d8a5e185428585a4a23713e428185a8a2333e7c0a351178aea3fa288ac05b0101444e01c813f0422431a30bc50b0c2d44463e2807f08621572887c36f06e61604056822ea21b00d4149877aa21710042c951098ada1cca883c56f07c1441600b8788a11b1484846877aa2073f540eb510189ba033c0c750ff8aea3f9a87ec5310f110e8e1e483a2a1f7149c0ed8fcb1f4943e600e80bea1ef14b401e81db21eb1cec3c28398a1e7425c0b943a98a860ea2878c6c121df065c27250ed890643ae03283c2a1d3026c2b783e295c70d3c57150e7882e1e22872c5eb0c29438e08585f7050143862ba85a48eab012c3c443a1882e0e8211dc5b504761d5435c50df8a6e077a86ec32915d5436e21383c4863f18dc18f50d98a86))) (q (q (ReplayFast.packedGroup 6 0x18ac40fc3b1103e4cb60cf8428a65704b431086d906fe1dd438d87ad0ffa212485d84650c8d48c6096849d24614ca625083b107a93f867f092d0a64f0bc480446718dbe19c436686731fcd4c960159024810b18ac2494083810a000404153238dce129427053218a9a1b3298dc60526354c7e2988f8ca63b14e47c6531b8966181c56a5319838e093298bc4f91f1901a603483bea62b06bc1be53139eb63dc42558f68a27713142208f649e473cb422f8f22963b14bc89d85a696230e4c1c7850d09fe169c20c4ad996222b64576835515fd2c469898b1106b22c72989c35106be2d8a988c0d904b92236446888f005d4c3e27c85030b4d37066e082351bd14c3684e825ea617019404652c9861e4b22984c04f073d4c1e2b985a6a60b1b1435d85daa6071b9c27352f987224be2977c52d25dd4c0633984bea46b0bfc91a42798cfa09e28ddc035237549f6373927ca5ff19cc82d52238c6a488a90bc551242d12b626c84ac9f430e447d051478386451a11dc36b04754bf62e485bd04b14bee97d843ca5f3152428b4db59b6a4bf497c8b6aa5fb0c3c18989b8a5f71e7c3ed4ead88023ab271ace350412376a97cc30d13b5245e48b844112392c861d88b20a5ef116422b846f08aa365a25bc14b1fc20dda0b5c0ab096e05aa87ac52d007a43d297aca41148e10b451f52f3a5e64b4290fca9b15620c444be4e5384e240a270dc52100b63f5a6d5c113243d34365368975062229e265cccb91ca6386c1038d0c997336ac6548209197136ae10a8daaa5e71fc496652f195a22a8c1888984a20f026c8835027945e2bc20dbc1b7204d34867058d2108ca3862824cd31040e41226ebc391071e0f4a653cca7064536d64bf8abb06222a726d5cdb7041e386a6accd531ac611846ac4cb785964b3c1614cb18596329e16b82c8993f36ac6588ca71936083464f4cb19962084c1028cb6996332c46694dab9b56085c10582111b6936ae9788dab041e375a978c215040e38c267cc3fd081633e2977c5250a3e386a976c5210a4e14b4799454b8a963faa658c20919614bae10491d2a5d34ba423c84631d8d4ba675b84651d5d4996023926499d333a46478c9308c23262674cce908f2118c6824ce999e2119467452db840e4b6a973c40b255d4b969728ce11942082465952e5a5ca37a41078daca5cb081c10a8e38a5c71e4c1f050499a62083c70e90491a454b262ac92c8a5c308547eb4dd3999e374c1038e2ea5bf17047f392b6a5bb03c435f84e49c47388c10782151b51388e6e082071c454b6e02c8fd68497092c9534fd7806a3f5c0ec47038fde00dc38152c58bee4b1272dc52703b1392e20e8e4a997b32f41198c9e8c27396c1198dcc8a77184c29d52d995f210b457b4b3596d628d44dc8b69166a1b5c08981a512e30bfc940496192c225c2964c6d925920dfa574c105089528be5748a11068228ba4b0c31112c14b5e00c802701894b560d681a912cd4b4e6c984611af94b4636d837e82f314b40bc52cf81fe048284fc1a5213d47e68fc85d48fdb1fb42ea52cd8db61752965c60f0cbd2ba61ab834315d14196089899094530e441c783d08d2719ac0a890650d2525c651482f712e14b268a48648a08f134c823472f8e5e4b0a963c5710b494b16085844ea54309c4950833aa0e741cc27352c3807e022a915c19109c9440e8818080a1f3004c87c519d8bbe46724b0c96505f22582081c10324554b0636d837aa57f1b641bd52bd8b0e3dca95dc54907894ae62f6827ca56f035c21240d381a601c295ac5250816484a7ecc0351fb14ace2a483bca563034c09a8070967704b40958b3aa55f14948fe51f786aa47da930c1a924c14ab6470886106a622da955c0a1013e068a954c04b01794a9e2bd822aa54b02a40d152a382f60312950c19905d54a7e009801d01894a4617f9290a52f0c4494b529d86224a72384c7090e2d4a7624f9282a5370e54862891ea5331ebc3bb529786ae044c263921ea4bf04b4310849f0616497a88cd1190c954a560898a32a5231b449485293893e497a948c1a5093e044c3009280a51f0124049528d879a1062945c1e721794a260d4835b0ff24524934470982a61c22943c4dd096a19b4937521f834a487c1bd528583261392941c113035a0d6c26987f9243f1dd43bb871b0e4a487a940c12b0c46495293fc303096542960c9849084f309e485251e58672479419d527d894a42fa93dc11324a949e62b885a6a4ef0574138833aa4eb071c0e582e8a4e715ec8d9521fa43e051a938c4db1fba19a4937c7b30f9949b601a8fd71f91473e2e291cea4d728441ad8b0aa4d31b443008646a4cf006c01480c4a4cb3e5c09051a38606468a931c36114113e7e7cf8848a4c3134436b86010b0e0d6c34b907d06f5468e0d691a2a4bf04543029254a34704441a991a2a493011c090448d872a0e44246483b907220ec28b464da492262c08b895e8c9319343558648a4bb0d14335925b8c021a4292ccba30c0a2c72591cbb90c0a2c8a832d06502e5495e30384b2a4a70d8c089925282ef044c0bb5255a232191a929c58d09aa05dc8328696a033128480c525184e23ed2927c13905dd49360dd90c0a49704bc23f4a2182260454510523b8d7e1b2491d52498226045450252478632197a8d7c05b21b246bc03f524580ca1092921c4e52483) (ReplayFast.packedGroup 6 0x12c26e8c0d086a10346094be58a621cbc2e88be517d243ac7d284dd086a319c3ce83c90de60ea462c50eb89ba0fec209843518c61e747ce8c0697cb1cbc2e884f909ba2f941fd839b082610d43ce86f31f3a0ea46038be718ae3194875845d090631825f2c04b17ca4d9e1e6839e97cb1744025936707522f941e3839ea6cf13743c687a1086a10345f54fa5881a31d2606c79d0de60ea49b28c0c8e5f1cbc7d2536581de1efa7d2c5311f4a300c23b8c7e9f4b012c63f913f08ba31ba60bc01f02411cbe29c8531182e2f8427e91a918f231fc7d29365180605ec0be8c43054a46ec5f680ef079a1cba9b2c2a923762fb4077935b879a02428d4c46918fd3e9639a86f30752317423b846908ba300c63c902d18dd319e26e935a98bf1bac2ed4c338a860ea431e86f32351305602287bf87924c2a3dec0e50b96097a3ccc3c9073d024e1e18539182a14c4641851902aa137426c804b0f7a0fec2098c7d18ce1a1460387990f2a3e743e0879f0fb2135c21b8fa502da0394119809318651ef61e1804b0a62320c0aa84d918be05b49b28c7d0d0a1efc26b8095014a1ef46338f9d07c51efe26e84d90d0a135c3df879f1f9a10da9b2c40d18f9317e1e1804b0a62320c26e84d9018a02540528c670ad610041f287950f3e317c21b51238426448a9b1c5d118a130a600a808887870f0c6148c5098bf03940614c298786313c0aa851918520fec20683ff18a6312429980a51816317c6269363188e0ea43c886f30e0e1f3c7e08be3006a016c10a807f086644929b1c4fd268f117423b8c4b205a2fda975d1bb054a30f262fc3c3185f313c23481549853313c6148469189930a66278c2908ba312a616c78b0752311a614c4fd189e307c62984fb09ba136423b8bf7201a40b462383a90f1a1e843cb84371852312482783df0136472c6134c29882a039405280470181308e20a8c21814a030260fc4dd0ba2117421a8c4b0f3a1bcc1d48c4708ee11a45fb902d18990f0e0aa8c5f0786307c01d847309fa31fc5ff8c0908da1e7463a86f30752316c230902d18d9307e1e18519183e0e64801840918fd307e3bf879f181230762398c7e981313742059364878714cc1e18409182620642368c7508c231b427e902d08f22ffa40cc03d18b6150c1d486f3103208541048beb235a308a1e1c53309f6137426c93550efa1bcc7c28f9d07520f0c1ec83df0016025404d8c09183e30a4115844304724bac60e4c1f88c211b427d8c21268e30b4115844304724bac60f4c21985e08ac221823925d630829a3c4fd09f6120c224904f045a11cc6184c0989ba14cc9aa877d0de60ea423684fb09b2136c6088c0d268e3024241822d0456413c6df8bbaa6ab47842398c1287872ad4236935526be0f0c230847318d94d7e2398c748787146427e84dd0786120c3f7877f0f3e10dc0728415226e40929abc2a923754d562398c648787120c27e84f9204a007c1e183cb08e62faa643c483089132163c686f30f2e1df41ef8003073118163028562990312847fc4c7b8b5631ae84a80c28bfb17f43994c5f82aa11cc63e4c5580ca0f3a622c0a5005d2ad62398c5a82ab055455a8c4518a930661fd839c956b055455a815517df0fec3aa4ab58a62321c2068c808757027c052842682ab4d5462a815517de32141d5879d0de63e741d48c5f21ce321c6038c6b08262ad410a901318312ad626e84db15522ad41d88ab6980f137426c856b07b90eae642935518aa137421a85d126ad055664281550f3a1bcc1d5935518aa01141d48c5f0792023a1d4c4dd09b60ea20aacc8509ba10d49aa8c55008a055460385d1190e4c7c1e68c7b08d632028e0c21323814d560aa8c0708ea3202920c043011d0556642815518aa4d549208c6b26be1e7426e9363190e4d962e88434a6c705548738c54a6bf137426c8f9d07ba15ac9abd0e7190d49069aa815518aa013c26e8c8126ae321c9af93090f1213f464285d1086a1e74379936318f64904806845318e54d8e26d83cd078e2fbc86c8c5ea6c30c4492a524189c2477427186bb227e49029afc155082631529aec6eb09c14d6e5c08b7b26b31bac410535782aa3154027853108221e229aac3fb02aa3154640840d231a321a9a9c7a10fa505569a98c1926aa2fbc62291e10f0e1cf4642821502aa3f229aacc4500824d4c60c84dd23c21df43bf86f30f3e10dc07280890757137426d805300ca0eac62f534589ba4d129a9d35317de3214622804d09ba45ec0778c870ba210d43ce879f0de61dfc8018f9118be0194044535389ba311464291df0efe1e7c21a903b0ba2321a0aacc4502aa43d2622c40919010556296803709b20e643c187c1188a0d741af84d7190102667ca80990446055437853518bca09b21f1c56b07c544862a280590efa44847c28b2aa69f0dc431686cc900f06ac03d8806a2b702b48ad534b80de4d2a9a6c6eb0b7a13940ca8428a69715441e05259a4ae49629a4cd9f1b02100c6c652578c02495a2f7c5f30bde1b326f8c45d1be14d1e2398e0b88c2382a9a2d1e1086a4d0e3d08780a68317a42f386cc82eb069c1b18174a67f19a4262868ca67b046c08e80d8a6770cec086867d0cf211227edc0cf1fb505ce0b987210ee60dda99cc6290c4e145a99bc3a720214cd62bb91caa6671ba418d91c8a663188424e864aa65f)) (q (ReplayFast.packedGroup 6 0xc445f58be6828b129484e8bbb0f4e125c1e1809302aa136426d81450dd61b845f5869d179a2f445ea83ed099e161c2d28c7e8d3b136c30089ed17d22dda0a2c4e5036a3ff42528bbb0f4e125c1e1809302aa136c5f5869d12ae298c26881448d3b427426c84db0c022a844f389ed07da19cc5d2869c9543136c5f3831306222a825f5c47718f92eee0aa84dd09b2136c5dd8959177a18045df86a18dc219cc350495989b613742528b868f4f0f0c049815509ba136c3d383e717ca2fac5de84a512b12fae1e18c7d0f4e0f9c26d8be509ba42745b7849702aa136c26e847713be2fa61888be78d6e06140c686ad22311e9e3d38be589422f8e1e1809312b2055255ac0d70851256663e847308ee314460087c1809e3e323d3c4db09b242745ba8497078605543d38bcd09b2136c35b818d0d5a18045e7909513ce297c08983111f3e192a3d3c4d909b612945c84145831206140c684db14c627ac564811302e201ec0a24795977a18045df479392b218044ab478b89b2136c5c845f78d92107c24a444b973a18045cd43e5803200ac09043df978618045e243dd8482485a1e1c44b07ca024c1ef83c718320f7c1e1844b07ca0f1c1ee81550a3a024c1d18f8d17d601443c543c388960f941e383dd02aa147404983c317ca11dc7c6804f00a22fc21e1c1550a3a0f742e8868507860f9404990d31eee2f9a1efc15507ba0f7c627815507ba0f7c206845d1896112c1f285d10126137460f84350a0a17dc3d38c1b186e1cf45f1910d181611dc8cf8bf6889705541ee83df0ba213742258c4f188e10341d485ef8bde10d2225c3dd0ba21f0404984dd17de10d43ce86f307523ddc62b43e582aa0f742e883e50896174426e840d086a1e7437983a908d23162225c51d18ea30cc62d43e582aa0f741ef85d10a3a024c26e83e50c7a112c21a879f0f4a1f6c3ea855b08d213b42c78687187a0e8c8098beb0f172f94609444b87ba05541ef840d189e0fec21d43e587ca31d440c815487d71e7c21a43e582aa0f741ef8c4d0a3a024c027878907460fec5f48be5202630421efc5d10a3a102c60487c10f3a1e7c379877f0752400c239803118ca11842398ab518da02941c984730fde11e49aa8bff17d607140808065005d0f760aa8bed07ba307462943dd87be2fb46178793189e105462483fb02aa137426c83e50aca142c1ee9347185a1e521f2cbed07be30bc3c98155189e1174625847717ee04041fd84151892024c26e8c41184e0f943ca878b0f3e0ea421b8435188e03942e593470906169c2f9844b25fe0fac4a64c31809202f23c9c41507f6055428e847308f211846328bff18da30d41d48c5b205a14142858c1b18822fac61887ef0f260f9261ac4dd09b23212617cbed02aa1816617846d0c0930be9af8c4c97db0f7c20b8c2f18f2024c26d804b186a1e543c590d31f1a2fb41e390d918b930d61ef8413185e31e41fd8c6907ca30d426e84d907ba1594620c4dd09b2136c8e591b3209e36fc61fcbbb09422e22617c3df02aa105c8d44bfb8dce13825fccbff08e231d240cc46908ee2fea338c5750a2d17be3d0878c87bf0f7c21dc0930ea90f7e21d83df183a05521efc15501260f7c20483fd18ca0e4c2ba8fe90b5216b42de86df185e0064024846121e219c463685ef1826145c2a688188e5f175c36643df8126055426e872f07be10dc0728c6a87bf147423684dd09b21e743cf86f31f3a1dfc1d4839908f200c4001847308c20f7c5fc85a918ca30be0528c2ba196030260dc3cb21d92fe6285857518c2315c631902d17f11cbe0aa846d0126137426c85ad0b56159428585750b9610d43ce86f31f3a0ea41ee847918ae318c5fc8461205a318221dcc5308761cba607c2b302490f9626e84d9013615bc1f2443b8126055426e84d909b62e942b285030ae615c42ba85771892309c04d83e50f2a1e2c3cf83a9188e10ec0da909520b616ac80c9161179e30363008bcc88771374061929f01ca402c21d83c50b9612842d58c078dc242fa5d2c5a90b5a425486580c28e5f314c81d81551816135c5f192eb1816085401a81550a3a136c39a873b0e6e1bcc38286f50752311c6178c4d0e5e312c2418b7d20b2306c2a280590aba10cc03f472f88ba313a302c469189d135e0778090878715ac6038f8b0b1d024e1e185390a320554049872f174a17443e084d70c0a012c26e8c1318ca0294606873b0f4a3f3421d4c0d9fa231025f2c2150ba2137421a87a70f3e1e9439e87db0faa46ec2b1855d0c062f1e276858e8f8313742008c070f4710d43cf879489af174426e84d9081a1a1421a879d0f461e7c3d28f9d0f821f6c3ea8c0709ae163c0b684ed1f66401410a8c0e8c0b174426e83fb082610d43ce87a70f4a3e7439e87d5180e303c10a860523752e961e1815501262f945d2849726b92ed637285da974b024c0aa863d092e0f0c39785d109f22ed45d2804b20ee0f545e3923b24fa4c0c3738195036a197405f90f90c56029486d4bc789ba136c5e3932917a12ed626e84d90736104c5c58b9915ba13825d2c09302aa18f424b83c30e5e174429884dd09b630346338bad174a2ed491d932e981b055428c83c30a72024c3978c0d0c7a17442008fa5187e08dc34382a51f82028c615856d0b221f7c3ed87e50dea1824277855a9f4b02947e04c0d8ba2) (ReplayFast.packedGroup 6 0xe3684e82798126051404284d909b609e45ba88e911ce10ec40f83ed09ca179c28b81950a9a10a213cc6b70d3a1ab404285f902aa191c4018779030a0dfa0aac49709c1024e26d8093028a3fd4532869d010a17e435b8185031a1ab44f6849f02264954178831120122dda049c0850d3a18dc4e486150bce17ac2f485dd239a186414181450bf21adc35984d90d5a136c0498b0f1fea05544aa84cf04f216f49638a610b0e10cc3468c6f187224dc40780f9217e1ff41c6849712da191c3d482ff0ebe4d4213ccff50d6e1ab426d86cd1fbe0db41b88197145a28e451384e724ba0be424b880f0ffa49a20aac0850d3a18dc4e486150bce17ac2f485dd239a186414184d909b605543668bdf17b203e41c687a90ebe09bc1a78bda82ab055427041a185f24a220aac15501262c3c2de89c9258e021434e86370c2a18640a285f90d6606240c286ad09b62c140d0929d129e0d3c13c8b488343134c26d89e90b0e31fa0aac49701262c3c34e8145010a17e435b8185031a1ab426d89a315fa2752049c69d028a136426d809307f63fd44aa8a4313d6401c5ba409393921d5426c814509b62eac042869d0c6e272430a85e70bd2142c5ad85bd0d9a06840aa90ff01252d6e26c84db175602145e5911d0b0e314c1fe8fe718d12c1604285f90d6e06140c686ad09b63fe424b8afd13aa27a42c38c830ab2260a57ec113264e4952531c3152011290e26c84db03762dd44f5d29d13cd2726042852f0a6a1a740a284d909b6139484e83a9036a25544d18b0f13ce2dd494e8bce93472d9c5d8929d13a9255626c84db14be2c3c52749338bd217ac7c1478b82d22a84226878a925305a43c5c67d06751a760a280850d3a138426c84db094a2f344f58b0f1fea2ebc53184d102261e2c2728bff0322423c094478b89b6298c4f585f90d5a2f549298b048d3b05143c58ff50d3a138240fc6730f6343bc366469d810a2c3c2fc86b30312061435684db16fa2e5452186591392044c40f869d0f61207e4a7835b20122d6a40cc35b129d1e2e0a2878a8f2314bc2ed4145828a17de0ca84e489830dfc8a4864487ff1404289861487532f4c627840b18fd05161ff84e1092e02145878ff50942128c22a8955125224cc049814510322f4c260815597ba102c5f0414587de021430c828308aa16f420f911d17a6051430a85190a6e31fc04285f90d6e06140c686ad081605546238c511816291c4e68ba10752044c92a92530f220c4c8964145883e16f41c980850bf21adc0c2818d0d5a144c2f590b70bee04cc0a28155148e273459e811305fe49520a2cc6f18a6118c0238c028127109c40f81450b7a4b1c049493389c224a44aa83ff09423fd4499494f89a6268c8234933961e2e1451f89c5253a42745ab492992aa02141ff8b0f09c212842518ff5092e17e435b8185031a1ab484e84e51ffa06440948483269a24a44998433243a28fc93d89c49267291c4e68afd16bd24a64998929129e2bf6089936092ab0ffc58784e10942128c57e84e51ffa06440948483269a2e0c5cf843312a92f4e204840d18a52bf627083ff1fea021458784a1094617e43568b831492273c5d1925315f9206629786718c2a18168789340898302149a086150a6e31f46278c7f18261744205934488ab14d41ce43ff89c21284270849709b2128c5cd89cb08aa0bc418883ff16b9115626c8b9b010a17e435b8185031a1ab492a81131fea29121f8cc5318f211bc22a8c03201a31ba1e1c3930a5e19c20aac40b26c50516042852f0a6a207c049cc6907fa314a042c14509c2130404281450786024c0aa86bd0d7612345f191dd09c606440c984bf097a410424983b90c0a0fc41f28818903f10042058c488f271afc35e881e898302140a284dd09b613043c986e70dd62ef45e88b0f12af2ebc2198ba512ad1e4e0a284e08983051427081550c022f4c04281450126137426d86eb0dc22efc5878bb10f26402c260860497a7051435f84e08f2718dc300879308662f4a40ccc7708e23002260c3e709821e220b1c163005d0fc622384450a2e0fc401784c1809e20645fc442183361084260444ba60618ac852437ba0fe0dea1efd09706f502160a284d909b602141ef8bbb179d0f7e0a284db09b202140aa83df0dce30321efcff909b613645ba8fbf14be0d6c1ef87210ee61c621efc4d909b6279c0c48185208d02160a2844b0786055404283b117ca2fec1ef4be5828a2eee37084e0810b3fe426e84d91776064c0ca81b509260214364842916e22f0c4f08a5b0226127c5f44bbba606139c35e86bf0dc2124c99683de974b06e4271444b828a055426c84e10dce1b842254b91884610943648495833e125245cc423084a1b1445c4aa182d241b23d8c43b154105160a284a517c51e5637384e48cf70c6c1c2414597ca125c1e1815509b2136c0a28bcd13ce18045e790950dc2297c0898be705e20c445ba83ff83760e120a2cbe5028a055426d843b0cf62c3c1ff87b08cf7137426d879488771b8433d43ff828a10ec1ff8c49081231921ffc3fd07fe313a550c4db172d1ec65d7860117610f7e26e84d907bd19ee91593008cef19dc33d85168f4f16f4213414597ca05145f1469d89b2136c25386e709ca3ff40da8b9114860fbc26887b117fd051684e87a7092e0f0c0aa84db094a05145b38baf13aa)))) (q (q (ReplayFast.packedGroup 6 0x7ae028931c831b0074614418987fa4b8c8f041858826012c05f4167a272075a0aac68f0d6217520a3c1b502fd024e3848146810b1374042809309b2059c26d8c3e810b059c24b8093010a17e435b84dd030a063435684db213a062425084a516de2ef44ef831102aa495452c81a1821e065e0da815f02fd062626e8093213a2d640b381970946062484e8085034206d484d90951fea057c1ff86bb0d822c6c25e8447090a068c05d80b92621068604984dd03d6068452041eb812613744e341a182ce065c2518085012617e435b84dd030a063435681eb1719065e04984dd09b62e1a0c4c279012602140c490951fea057c49986bb097e185427d8fe8831309e484e8167012602142fc86b709ba06140c686ad03121b84339843b09ca064425e81970342445c1d441a18bd614d43c48455002e12848124197949a274c5b281eb174d062613c909d02ce024c04285f90d6e1acc26e8189030a063435684db032e11541c683a903410e36297911d0c2a1bac2f485eb248509e60b38093094625620f5c31102a9065e24b84a1094a2efc52c89df177a2bf440c8b6e82cf02140cb81eb177614d427184e103221b9c8728166832f065c0f5c4dd012613647fc8b71010a17e435981850d5a477427089e114b61b9c37586e117862f0413c8bc4832f3fe404984dd177607ac27f85010766138c0c8819309c2059c35e86bb0dce12fc1c684470926065c5c78b59171a4a744e3419787ae0ee40cb43b389c6021404984dd23ba29041eb80731ff228dc26d8a590bf21adc0c2818d0d5a06444b583b31f56112c4b08a5d093e48921d9c4db23ba024c26e8a59088e07ac04984dd23ba29041e783d700ca140427f84e10d76065c25f438d97763fe404980850bf21acc26e8189030a1ab426d838c83d747745dd8ff90126021435984dd0312061435684db07660fb45b78a59177e17e40f543ed810a179c2f585e90922066425e41a1834229321d9cbbb010a2fec30a438d96de2efc0f5c81913bd06865b28ba91032274a0b3c4bd0d7613820b1c16702c5065e01f8c4482ab044c24f9254812706840cb8093010a1b9c37586e1161e2b741f6815503d60ea429a861483d707ac04280930d761b040cb81a10dce1b8437784df15ba0fbc1c684a1092e2c3c2fc86b7030a1ab45c18b57243a450a1c6cb0f09b62ebc1c689551f0640948b6801701ae03021c6c4db134507ae0d08b0f01261bbc37086eb09b607ac1c683b3175a2d9c5d880850bf21acc0c286ad09b647744ea8a4f04f30c441ad8279230e4afa1d9c1a1161e024c37086eb0dce065c0428615223a14d41d4438d83d6068458780930dd61b9c26d895717a107ae04280930dc21b9c0d086eb161e44743c984550dde17e43598189030a1ab48ee83a9147e2d5c5c288191389068604986ef03d6068426c83b30ebe12841c643b381261bbc0f581a109b2136c34686ef0f260e364e5831116b907ae0d084db01261bac26c838d17961bbc5ba8279010a07ac2978c830ab22b121c6c0930dd613641c68b9909421e4a1c6c0930dde068404285f90d6e1364356838d092e128432388030ef22d740c286ad06fd0e3604986ef0342065c04284d90f262d740f585350a5e0fc413cc0850bf21adc0c286ad0ba213020f5c0930dc2068431b81970c2a02120d0c0930342136426d86e71799068604984d90dce06843c98b9a8343024c37384d909422e6a0cbc0930d7e1af404285f909b217b42f581a10dce1b843778279092e07ac0cb83b1173609e404285f9012617b40d086e70dc21bbc24b81eb09b20e341788fb507660c4417c89ac876726f417f8b36871b024c37086e7010a09e42fc85ed03421bbc24b81eb0d7a1afc2f58197076213641c68b5c83d71adc26c81850d5a136c5e78b75179a10843af81ea84f3024c37786e7034209e41d9442189b2136c1ad834514be3e045aa43e78d2241f495f43b389b613645e68b7513ce1d7c24f8085071b17e435b81850d5a450a13cc093010a17ac35e84910326138a0d0c0930d761afc04285eb04f20f9c8628f83097a06440cd842909fa1b9c37586e10dde138c87083b307520e341d88a3f010a125c1c685ed03423ed41788b850842276c9418b6a8843125c04285f90d6e0614356864710061de421089d9137226c49604421892e02142fc86b7030a0634356927a8343125c04285f9030a1ab459a81a113ba2ee45a1811306224a020d0c0850bf21acc0c481850d5a0d6c21081a1129e276a0d0c4970d6e0682210cb41253a26aa1d9c3c708a90e3626d8baf1346293a13cc4230842109a0cbc4950851055629785a4828b0c648e44093810a136c0a2869d012642540aa8955213a3ff451c893712da10cc1888a610b7a1e4413c4155828a1a740498155010a17e40cb86c509ca42740c8838d163612f42f590250056473c29a853a871b1adc26c8185031a1ab426d875f24f6279a0cbc38d028a1a7404981550c6e021427084e5213a06440ca8197084e10a49a084a707260ecc1e3853b0ebe19cc1f684bd264a145a3afc4d909b61a365ba831113cd14ee84e808509b2063435684db0a6e14bc29d83a90d1a2c3c5948b752346279a346c18d0d5a136c58f8b67234627521c6c093010a0e3429790890126021429b85350a5e14ec34e81450d6e13640c2818d0d5a136c594929313cd) (q (ReplayFast.packedGroup 6 0x16c2359c6230b61123e1ad86b28307060c247849b1081123e24c848f092e212a1e8c38f072243241e841838306125c28884ff0a1a141c423849f123223dc425d27d1645123e24d884a891b43cc98a43d1a06e0f420c1c497091a1af41c883950306123a42fc02d00360482415c2bf00460e3c00d839122f91ede31682e88f67057419b46fb871e0e441e74515806a149c7e581d688f72c1445342bf8f6e1ecc514847b0a2a20ac37d88751c9e082c10382bf1c251bee43a8215042e083c71786fb1b6520ae5148875196a341c104820d19461bec667447b945221d4415847b1a0e084c7208ca288f70e4467a8a29072a42dc47b8cfd08f61ecc6678315062e08f442088fd035a1b64857482b94520e441ca90b711ee1ecc720882b10be0c5418b823d1082124c47e485f945220ac43a839107263af475c8dd31b2210ac41fc41d11e920ae43a8211042e384a37dc4ff1ff60aec37d47b794520e3c6758875071e3ca410a8e411be51ece51487b30f6e20ac3d9883f10ea217c5828d911b66083c709485f916e0dd41aa92ad22ee240241fc7b31bc920ae65187b7945222dc43a81cf111d1ece27f801b0b5d1db629292048ea714b40eb472b871e0e4c1ca8f1908c23d22394d1fb01011c9e25590e88df70e3c1ca84571e561ae66cd84631ebd16c646590b7123508f6530823d20ea23c223ec49725ed08f611e885f0d0228dc47185b10d7223b41c8839308f91ae647688e3085a23922d8c23d10be238c52188eb036a1a0428884ff07260e545a088e507b6238480c916111d223bc30a84410c023d4223ed2b7086620aa11ec6fb160a22941b58b43047a23bc56e86d10b6211f435c87cd0eda0cbc44546b989b213744758b0f11c911f65a486fb072a0e4c4668aa111d6054c11e88ef0da22b7458288a506d616c426c86b908fa1ca4393927111d11c9e1c88395216e22fc095883e8df70e4c1ca866b14bd16c658288a507220e4c2d885b70846239223ecb05114a0e441c980cb019e2cdc415423d96aa23b453288e908fa23ac11e8b53105511f63738862847b054c26c81a7160a229406585b50da62d0c1fd836b07220e4c1ca8fdd088249c43db87b30e4e1cac3a9834f08fa08f42188f3906c61bea5aacac516a749f44704b4382da499a5a0c391072628e259bd2b711c92c165a08b05049e23c459b8b4311da10ac47284ff0a1a0e441c9888b0b4e1624775841d1de92d260d2883e966f2c1459b8b41049e23c442f836311152d0e1298b04968341d45824b37960a093c21588e504a623b405c842d11c52cd6421881e919f0e4c1ca88cf154223e2594c19107092c8e81b8a28960b42745304157924a2374489891f124e213446585b30dae0d9c0ab84dd019a19b40d5920a95fb0c6c8044ae78dae201e2ac88068f770e4c1ca915e8e4f1eec3939047107d2b761c883950c46188445f90b711d12b1684d8029003602f2532c62b09461232530c38f072240dc1e988e0885717242154a5f919a19a455088ea88570e441c980e1085529760cc819302fd296e7b084631b3929661c883930b7a10aa353c6a71e0e39941198de68d4f29643538e1694b308c411b8e7a90d31b7c8504825a13620944304863a4562c6a412d0cb104a1bac41b909d09c206ac42f8497094a1284434886306224caa521c15f1635290626784c3123d28e62de8422946f426c5884a2d9ad235bc2558d6a82b3056408d817e944f180424f928093df188418890bb2386191a4f6c1b302fd27ae29785a8851f35cc6f582a91e1d0a3614682a5103d0a361468d27051e3452146c28d054e37224f4d3430871279e6af8eb308c63b0a4f0c271064902ae05583f893bf06e498145718ae215cc36649cb861629fa4d0c5eb0c3925be510896f022e26824e4c2bd06490ece6df83b28c2f13ec30b46638d921afc33149bfa5da4bbc6fc851b1bed26f676e89bd1aca11b46ba49bd88de11c477249ad8156068a4d1cd8308d235f24b6c22b044e15fc19d496b8dea0e324aac4f304dd0afe15f896b12aa0aec764846f1abd25ae23684791b3125566d2846f1ed90afe15c82bf12a92586691828d1b8d25668e682c092af00ec1cc40d181ae03441fa49559d9211b4769494f8a3e47c249bc51f0a8a45c2006c329001a088a484c6e7094642fa3f4c7e90ba9239e31a924e8b8f171c8ef48778a8a45ba1d9c3b31e3d211605685810455210e14982a50552351a40fc81f05220a8c745481f9aea0a2c6a7481985064c6a3d4cf0908f23b7a3c8c4fb0a16187217bc2f721211e262f882808ebf091c7f546cb8372029480586bf0d96171491490be8e1306c40bf46c18482457422146b783320cea359c6d502a6133484c46ad894a3fe233dc6e90cf51a760fe81fb0a06479a346c227014f029c95245a59ac2118c75a4597a5d2356229dd2571645138e4228843005d137e26f927f13b5137e1828311133d13060d690a6892b03e49a841d58a4207521fbc57507ed124e0d6932a892305ec0d1445589fe144443b890b1212243448385590c02185498943ff87fe0b0a225c44b16020d14573444b86b20d045a944478a4a147c2948f7488770c3c4df442193de0c345bc43f187e22ebc24d89da87e3126424f89d487df143427f85a487db072498c43b39f56187a1d4c3730dd616fc366438d8a8a157213cc56d0b2d) (ReplayFast.packedGroup 6 0x478c12984b7005214341158d91035a080c016802300360e4c1ca887511ee223445388f51c4604b41a881cf04360ddc46787770ee244043a78fdb041e38342588e04896f06b41018183005a008c014801b11ee223409684b68b3308f40d68203030616643ba871b0b62052c09688f68b6320b403d88748b3308f40d6820306ee0d4c41244e39082136609384a50df512de1a884b68857049c26c842b094a23ea215c4e3024e16c41ed8d91085640dc2cc45b1a06e067c52c8599898621d4420859900f620b22ccc20307220e4c665883f1999138e26c8127094a006c011808f1c82094c6c88c9f10e9137665e8cd489b3060c41544b59c82327a101c4b504062104261c38f072240dc1e944b58406049c93e8840895749f4093447f8dba4b2a1f7c1930709080e1f78203061a209c22ac12724fa21d21f7c12704060c340c180e5206e0afc252887487b718b417641758196419c0ba409389b2024a0c3c0370e51024e0898092824f22fc0934157888211fc0c38fce824f0f6c093851109fe1854016838f00360e541f7845508b6055a22ac02d00360e547b284750242365a1f7c02d00360e54239846108f204846c943db824e0fbc28884ff0c2a0e441c9839508aa06d484d84e50d7e108c1ed841d1e82116c7a143db87b62c444814127824e0fbc28884ff0c2a0f6c1c7839107260e5452184551e623c5479284ab120e243c5a08b1088ab0f6c419860109b9049e1f7851109fe1854419838f07220e4c1ca8455024e12d4300886b2536131c7908f13088210743b5891a896b0e3c1ca8f311e4a12ac43284d32535049e28884ff0c2a049c419838f11ba235430084c51e61115628884ff0c2a049c419838f07220e4c1ca8aa11172237446886011e290fbe28884ff0c2a0e3c1c9839508aa3c5c78e845d07dd115628884ff0c2a0e4c1ca84551ea2116c1f744558a2213fc30a847307dd0f6e1ed83fb0052006c61543ef871e0e4c1ca8f1b1e9611847ac42f98c460be432343db90960e541c9812708aa236455083fb1066144427f838f07b6245c84a8615124a0fbc3008f6b08163c921edc45507b6138c48843db909611541ca8393024e2364550891d0306144427f83db0986245c25a91770e5618547a944c388aa0e541c9812711b22a8448e84c31e95138e1c88393072a2e4225ac4a111f511561fd88330a2213fc2cc861507de12d422a84e30b16226a25ac3fb0d22133c25a886a8b330fec27f850d0b52166433a86e10d4516663dd812711aa130c2d88599071e0e4c1ca8f4b1e4210147b14599824e1eec46a84c30882234c2cc858b111116661c985991ead16c61fd88e28b330e441c9839507b62e4446844e3871e0e542cc44558c024af2197cee307fa3bd20abc1212085049e0938157099e20cc30083fb0a2213fc45f86150a1a0e3c1c98f591e6210142d68f7284070bc4804823c824f20cc0ab851109fe22fc30a8391072a049c5218203120e180419790b722762412197c20302ae049c5218511117e13fc30a883307260e54461832f105e432c22a432f9486241c26286010da20e3c1ca9043030600b401180290036043c27181ab12e1080e45f8a37024f049c45f838f02ae20cc300823d068a144427f8615072a217c81f4127805a006c090832f06ea2c1442b851109fe22fc30a8023071e141c1ca812710ba080c69881e710a1049e19788370a2213fc45f8615024e20cc1c78395062a165c1898850824f055c419832f0c02144427f88bf0c2a00b41c7801b072a049c42c8349207d055e19788bf10d6055c26eca371219055e45f8391072a055c85b891b065e21ac41984b509ba247c3ff84410f6a1eb485d884c89bb22fc1978a4310d512d65218a4082af0cbc45f886b1486055c4868a41117e0cbc4358a43123e20cc1b385b1119613744898157121a06d43598183096a1ed43d688e1123619b44929019120119b61b386d711c9055e4198367117e0cbc43585b11196290c48f84dd064e426c43181571069137626c86b303060e441c9839508562d04459892509ba1b5c3e587af11c22e4448d45b187260e54333866d22b2247a26ec5b70b6a244c5a08924865f20cc45f881509ba0cbc36b85b089bb0e4c1ca86670cda12e448f432f90660d9c45f832f102a2244359839107260e5426e891308562d0458788b3124a2e44445891f0b6a23b448d44dd917e205426e85b1919a249226ec8bf065e205426e88631069137626e8833117e205435983670b6605440d380cd1f7a16c4426489187260e54263891f163612e40c8900e902b0d3c419816d0a2213fc45f8615005a0e3c00d83950c02048481f476b9722244a197c8bf065e19ac477890c865f22fc197869189a2134c486432f917e20cc477890d0da20d3c3008691101220543b587790e322c14455832f112123be0b6884a91db49bc3ff48eb835a4b42474c6d9062236aa472c5b3250d238e27f850d0b512386220924a906720cc466d0cb158920ce4198b11117f00a400d909520ea02f2419c921121622fc3708ffd086620ca45fc51109fe18544858921071e0e5449383ef099e161c2cccf631e5e11847b942d3a16a166416946b387220e5431086b2914b0c1c18984b2911f1bb48e4488b89b6136448a447b86ca0dac23d4863a1962c42425c3fb24cd211e2ac93308b630e441ca812d0256))) (q (q (ReplayFast.packedGroup 6 0xac0e381c900320f441a4802710da22640f386d303d21ecc19c88530cce022c133888306c2044408f8d2c83d30f4401388990da606641a4886d03ce072c0e388870cd6022c0f4888304c6389a045c19910da079c2da836b038e087c44b88390ab2188c85c8c250ed1009e1a483d10a02143c01382550b4e06640e281c70392022c168858908aa09940f3839085a3022c1a485010a1e009c12a85a7033207140e381c910fe236c0f3821b1c42389411b8da881170d241e885010a1e009c12a85a7033207140e381c9011621fc0f383e503320d2401385010a1e09542d383d1011621fc0f381c9038a071c0778347197208d4711408b8396072419c86670f66022c16681990b6a07140e386d30b120b4417383919b6e08c471242d183320dac0e581c7188638ec74481e705a221e442787c7099a2024593434983320f442da85010a1e009c12a85a7039607140e381c90692022c3d983ed118a216c43888c9110a13341b186d30b1238ec6f5820907290d261e885010a1e009c12a85a70722232444283490b1211521c8c19907a216d41b581cb038e239c1d7886d113220e444388930da619ac26d8391112e18843e487fd0ab20c4c99843918396071c1c843af804e115c43f83af039607141ff44578a02143c01382550b4e0f440e581c50b1211541ffc1e9043e0c541ff4455833207140e381c91c7637ac73480ef0436338c103887287a31404287802704aa169c0cc887b124622541e881e7118e0fb446b834d075d0fb60e581c703920ce419b86c3246d0f460e581c5038e07241e888d70f66219c1b183e59c4236b41198e3a87a306640e381c904360d3471043958fd22c9a1c8c3190f6d0d26464834d11790d1e0e281c70392326c1188cac85cf0664132836303ce216a133c5130a02143c284883a804f009c00c80bd033208e484d825a84cb072c0e4886d06c60d3443987b3109d087e99981cb038a0c6c1f282c083d307a444188b5069a22ea0f4c1e906920d7c44341e991320d1c46d41cfa59a1fc48c141998332073c06a92dd07d9074e0d792d0839f06640e7930c83a33fe412f41cf838e07242df86eb0bee09320ccc0270032073c05e81990a02143c83a90cb0b4d073e0cc850f212a140484d85a68333066412b81d3039e07140e88deb110202e4454858b219622b20e9c1cf038a006401380bd01de071c972886e83a3066412b81c7039e22040e982331c7603bc0e88ce283a7066412b81cf0392071c71080ef197e0746103886e839f22040cc88a306820d6445083911161052603d814883332204437883d039e227c23d81991142208c17d82e703a211ec18d84591139074641e847b0042071400c81d1072a095422a882883a311ec01081c7039200640e88e21040e32fc1e8808883a307440e988230332228423d81cf113e087c10e8457041211f4133826503d111f60e58e8688af20f423d8021038e00641e88829011201ec65942e7839607140e381c91b963a0472c847d1c55073e44082e7062a227443781cf08f60f4422b42e78396071c17482e70d7a0fba255c6d30b121a3a23ec21f043a099c13281d303a207a223dc47b249a22c223dc19911420d34440445990de073c0cc88a10396071418c889f04c6371222bc86f105200840e28019107a1156044807b19410f4643783af838a071c07792e4872b21bc45781c5115a15646f44393804e006405e4199839607243d9885507260cdc0c883390d760e1441e81c703321b0c177889f072222c418d9291115d0e4e0e581c90f6621542898501113a40a419b88b10322066c1b08393072a18740e581c5103e37b21cac36d00323e9a1c9c855113a0d840e5802b038a006441e811f0222210c68c408b82d2022a1c8c1cb039240a21c7c42b0cc218b418e433f8d2e1aa434a42bf8d861af4594833a84d7006c05a909283e707cc277826a84a715fc8d9423f8482096211ec64f0caa1b32101c4ed2371060e2a285210412157a093c6c90d7e1972067c6290aa5032622b845908fa1ae2046c0450119024e36a918106f1022e0e581c90cfa0cfa03cc433085a24b2014c1ad1fc22122011d07504bd006e09381830046006c01482bf13be2c8c04540298052080c093818307220e4c03c86e714ca129447b847b108220b40968431086606ac47a88f3161e10947fa88f90192024c4304079a2d6049a016d04919d100a603c8029024e12941e8402980f200b41d780290406049c1c888c1105a478c12988f5114e033c2db81e7047e1d443b290bd14ca23da03cc8fb005a12ac418402d81ca40dc6eb80291182006c01180e5011a0ebc03c80290a0e080425a81830036008c072808d057e141c10081270a2200b427f8659071e2c1411e88a70636079c13e85af116e32ec64d8293195d0e3e0c1801b004603940468203024e00b41c78395035e299442088f71676052c3128ce90e2e04843d58a4311c223e21d7c87508aa130a03cc0731bae12c401180290a0e08041c888fb10ea2104460825300f2229c0f383af1c9208547208db0875f00a446088fb04a6229c0f3839123c623d41c984b71c96147c1d744b7871e0e4c20e8e3e875f079c10181270c6e150c2ad87cf1fb61bcc3a89201075d12c62d8884088571b9432e4029824e10ac18b831907220e5485b84d909c623ec45b84ff003616bc11e83910b32) (ReplayFast.packedGroup 6 0x824753401b876e0ee400d416382c612ea46ccde719be0854782426b911628641ac8a2482ff0064135817e87570eac1e248d795660d6454d40c98592113406446118ca2184246ac52f0c29041e1b88131005e068c08382ee91a70f2c06748d18a5e230a467ccd11d9608546ea46118ae21842466cad513122a9c56583110925230e9a0861486032294461830106122702461c8c30965232e02293648c6318c42a948c99c5a37341048eb2918f08341098dae918b081472a48c386260c3c4cd48c199ae11e464648bf9b8208dc6e082331ccd228e4518ca8917b148440448bb9cb2372c1198ea891731af48b148b785da0bbc1568324916b0bb44f082ee9167323423c8ce4916300f42a282091025228e4518cc0914f148445348ab9156327411a8ca0915f404c65048ad99ca11cc66f48ab846e08cc65f48a7806a229a404c20f101122a627c85050c29229e10a901e914708c467148a1881627a4801489f8a5a081c909489d82620c8a44dc313061a2d8244cce6104623aa244ac059040e4b9a1a6c895113228ac1a68a3c860b25dc4bd8305130d22661a083591461225e17589728897112c5a3834d16d922561ab836306962d32449c89316c60d345a2489386b20d045a84891854a098a446d3410be20b22445c35106ba0d7c51e4889809e4c7a443c62f05dd221608884b28c971b5c325488388e23682284c0470a11220673f91071eb521fe25b865c89b302bc26c487b8ae219fa43cc52f0c2e169a374d2ab0189143e28785010b4d109e1f484268b1b1ba42c648759ef607ea439d18b078121c631786cc8cc702d42614127824e198c308831c8dbb1b749a7486f8a9e0802436c6cd0a9e18bc100486b85be1b32433cf9708ad219623a84791cf9218e4288f7290c311d435c485f8d7211e482145738ae619e419f485d809247ca1ffc5bf047206641b9859f07fd216e42d847508ee3ada42dceb108f23b3a42cc4731ab911c6237847108d63cc2317c6330c5e0cfa00dc01b097f058c25f4487890e3c7a42bc49f24d1215627d91ca90a7194432b86cc90a311e423b8f2e909f15dc19f484d9b9a375423a8d169097194c32d86cc908746cc27d8fe4907b28ec1a58b4a8c8320f44218f0d0c823c02421c63f0c863c0a420c0370a3e407a41fd1b70fa520f67558ea70c7a3a8a41dc0a312d920e605080bc906f14cc8ca483588e63c32171d0f10be20b8c2b8833e90671b7434f44c38402130c09881a29063066c0ca817e905f1b0c35d865e902b20bc40a8a32905f0d641ab8a4a905b329c192482b948e0d5c5af4829a3da0d5c1ac8a00904f27a48ef48259d560aa46a843d187a247121ffc4b707fd208e34d9340903f378420e8dde902b0d8c5b148138a3e45c2404c0590a8a44a2150c2a11bd91ffe95580c08fe30ff487a47e98a3e0ff420e8f9107311f2e8b986610a5e12da3ddc0ff005d1ede07880ed03451ed602f92448f2f14d44d0410d8336067c0864451803e114225cc01b097114ae295803922f109f62f8827c845f0cd4117476b8466373a3b4c16502c200ba3aed1752589166659a85991a311d4e03d81ab061a41c40e942bf84e20afa3a8c0d904991cbe12088448e57066c7f78dc30b8210a2394c41d0869021e030808700be205a393d22308991bee14a91ea8807100c39346b98d721bec6cb84731af11bee22d845d1b051ae69698da08d6703847d64649893e41aa2c6c62d248d15f62ac83130c910fd61fa8afb15ee161c57f43f59c0e2e042c68ba087e70fd41f9857d09791a8e368925a87bf06a41a183df209903466df9054815b406c4228581015a072402584131fce40148f9859501a243140b481b11f42404234bc4ed07c11a5601f80ef1f460302349c7370dea44922f2c5e504dd1a4601a908c8cfb00d410390c68cef0094116466d846609e21c9c39323bd1956126825689bf137c5b589b906162c4a323c50b09fa16a21f7c0132261073e1878559039d0bae4d88963068a25920abc8130ede203c3d68156857f0c5415f92a105d61aec1f746258bb21cba30ec59d0b420cfa308c6110c1a0cfa2e1d175050116de3738ff4863f0c7c2af45b18dde3fd22d7c06d23b10cee0b4867d218a113419d4255a4ee09c409882548b3337b414a8dc48ac7037c01745618daa16341ac922c8a93485c6df934a8a2f104c7f484fb1eed1446052804b0826030429885750a1b432c2d4450981424a8a283c04f21a913fe2b184e90ac1138e2a4932089b7127c22089ee8037006c33b41638036058a26cc01b1fd9130e00d9092896f006c99c44b580364cf2258c01b20dd11f600d91ce84e7006c139447b80363f8a22cc01b0b85115e00d90aa88ab006c54443ff80363ffa098c01b026104ce00d8132805f006c017433f8036145a0c0c35b030241f419f43ed9abe082468b43d187a21d721f2c52500f90f463d28438875f03dc2ef9146872b06743664393841644821c8c52122450d2601e8752868f14848e04185814a061206cc01b0472066406c4339869e1a4a173d2df15690b460d2904684cf085493642658bd645b2131c2151c35095636182ee843f14942c74019843e425400c421f803241d41c941e98dc2422208fc4e503260bba045c3370322403c19c40278f2e441a00cc019033208e4013802ba196095a013c1990472096200cc1990396)) (q (ReplayFast.packedGroup 6 0x286617a86eb00321674317928505d9082e674820b1a611a269138ed50d123b324cdc3331335228e45588a290b715b44da485990b6354c42c8d62940b3eec1cc4823a076327a0d3c8230d32138c0d349ef94e22a741ac8abc8897112c57748bb9d4e331c74e8e2b006e24da101c3990406204a45bce0f08c634922d2c5a51d89223644688b71175270e29291b9200526ee7598cc9042a37324dac5271f96076a483c30f1375225e4838ead1d690bae175889713860d0c4da49e99ff22e9412f43ab8c3e07dc09c83ab0261272613f828c928b2514538807b132527064ec89a9925610c44e9499b8afe19fa4cbd291156125369a5894c93172e944c5900904be1764270498ba012049c12f496583ea095a4b1c5d109fd253691183bd23b61534176450387f616aa15fc5c9057d08a6114897c85f70bec1898b3e857f0384126422995160bfc558422784821a7412b82bf0452140c113483990720cf234ec2410d390bf64d482fd139d25260098c16925b18bc174490d84ae097c06a824c916f08d411b8dba914b00dc01d8c8a87670ecc1ea4899a1e203f692486cf01fa03ec3db894c911b22646ec4883939a16244e848258366097a406c0a30189006e00d900c8caf243478f465584a2485a30dc52f0c8e186a328c5b9229909160518245254d11f623e900a8613252445289970612262a12cc8251b9503ce081827e819f033c40e82ad04b2194419186550122490407992090d7a139a32ac0ef04b2033c80989648ca30964067865113be0242328d01324fa2592319c6bb1ff909660778259019e45ec12f88b9116d0966067917b0cb603bc4e040cf819e0dcc12bc25904ad166632b93410b3111c644184708c1b406c6df40cf819e135a2dcc50b125910ae5b0855916bd0dee1ad837a819f268c0678127a19618ca067c127111a268c8658257019e272419283230b7e14bc2ec93410b720e3e2df80190b3a187431781f70aa5036622f8eda819f196432883cf008a14d404480cf0c1a17b44cd40cf8112018c48b80d900321164429824d0afe033a093c127064a268c252838e867f18043fc412781de095c4d1812704ab22e498283a8824f268c093832301de245c0c680190bae095c01f91ad165a036412682552669049e077888d062e129498186e7032a097c00c842b22ca049c4b183cf0c4e18a4298880d067e15dc32a495192a210c45b249e58b46097a4c1c49f1305278637991909397045c08a89689383095c81a825e8b3319fc4294259a1960962146c28d0b3126c648a8de8911b22344d1c0ef04bd21c634d869910e126268ad8dbe91874bf495d46b784e21adc45a488d80ca432c01f80888c6722e498283a904ad16e62ec852f111a16e44618633034d246e6df8f1e90c341ec14043b38766485a41eca2f107a409a42fc91b0b551ae642f86b908ee218232ec325063a1b9c316865c929714bc2b886990b4d252653c920712e92486907898912410c161828433085a2522182c94b085e2c92180c301060a268c188927e9347272c552486fa69e21ba4d0c36306ae2c5a4cdd2090639263e2bf857b10a525ce4b988449313483c8ea84751ee123c64788aec90e30dc4438497b9252456a21dc55912e91086978843b084125ce808859492cb010c62a808891fb15fc47e822c92c71b0c35d865c819f006404480cf067d184632b8610925b13f42d3492794f625d453c8a69252227c2492c6c50851248e5548b830ab22e0244dc89b243d248679a84771e59247e529855914a924760d692c8923714bc34d85710b51246631784b0922f005c8184915922a0a8c1458d4c922b3a1c1488d70810f007404340ada21e02b2348c2150d21136e36c84da8ac313242b04157898a055a488c6d1122923be0d689109117222c47743ff8b360ffa336c5270cd90be636c82f88c3b006430e41a78b3e166c00c833e82eb069c0ba4173861a05ca246c1a70919245617f8a268133070404c4913835a4692488c4992655243e0b0933a91d3127c474473f841e1cfa139d27504e524366df9216916f0c8c0c6801900862ce444e88b692170a8c1528d6291c7238c686490788160ff475f488388ce220a238c90708e2268a483cf271e5611dc6bd4905920e2412441c46d1105218622f88611e49241e204840d1d69140e281801d1fd50c3e187830d13c90f9e36883e6896349d425849059d9a102c758490393ee2acc1ad8a9a920309dc19b437b83521b541bd47f98daa461c3fc48fd86660b2242fd04310be412c35c40718266120c03848f395be23cc56b48ef91de498c57a404d809a303a47dc5eb059123e605780b5005d23de2008ce6833b057c0ce48f586862baa479c35b140921ee9458a068c930694324411d8236047401740cf80c6033a0cec19d072a057443d48f195fe0d6c50548ef86aa0d4c50a48ed91da23bc6f4821119c123be1098217194123b67538dcb042a331a473c8e719c2082c71c48e7842e083465948db91b6372c6d6820d1bd1236e46d8213040a38e2472c47908ca3b6a1bcc6d906f116ee4cb8113142516e631285710a5e1a642d641278b7216ec09348e391c62bcc186899691c70c3c189898e892729b453c8975092629d22a7d0f10a9d208657f899115da4a0c50545798bb620842bc489b913626dc18789ce91c3147440448dd99ae083c71b48db9c56) (ReplayFast.packedGroup 6 0x126c49884a509ce074c9ae8a1089cf0974507814b0bf228242518a1309ce0c3424d8931035a1dd438d868d20bd0c3618689f0894706b424e8621062245120a5c25d141e052c50987bb213a28220a5c14b1262126e93e8a0a8297128c178814b140606ac12e8a0f093627c403d905f0e2e1d8c12b858d10f5128e50584a50cc110a632f85db0c4e18a430e414b9416128c49889f100f610a4504830d035a0974507812d09ce1d4c0a58a110e361dd41bf86d913d6284a273c25d0936283a251c4291412097450790cb14221b6c4f8830d11d61dd43fe8a0b24fa211c50944298852094450884a3142609742e48a0e89473fe42528a0a8853093c498425d894628442148a13141649f4498825d0762201a251c4291426128c9ae442990ae28443758a0b094213821d8c4a107621e4c273842890af2834503862315be282418888eb0eea1ff450584a11776215c50a4a0d941612845908a0d08622e944984adf9902282a12eca0b04ba257c35f909d09c2282425087bb141d0976509825d13d712949ae425d9422284c93e893104ba201e2188a0c84bb15ec35f895f0b7a2844507825d142617247fe89308b931b5c403425d8b7a172412e4807900e27c22bdc3b10af51a3603d89f08af71afc36484a120e5097693e86ad04b90cd62ba89ea81531a3419a80a90af64792111c56d044513de29187590dee1d5c3ee84f70fe6163c56ec5550c111d7601a91028e4f1c9c3ae4295852a47ba56bc241044e3ee2071c05f01c518c624186309597292c5508a3e958b0b7c0fe4abda42636b255bc0b901f92a9e2bf822a954313542648a449533227c6964a1f907605748684a1d9bba38dc96d8cd6940b0f0425083c4936329245b08b9b091e2e8a4d0c6db1225266e9358af092c312148b646cd8be2266c366490f95c62bd2228c4510789235e3578644872b235c540422f84ee243a054c0a9072a15fc11743bd877e0ef40099316929727dc5248559148d18363068a04907f146c2e8883f1f6d036623a80d8922b071c037802e91ef397c6ea82331d9923ce64b82151a49233e29a87c0867b006419e46778cee233a435c24910d503ce054833122ce03ca445c44711163cd42918f329117146c28e8f3684d7222c13540ab8156106246bca6f06ba27da135c26b11e523461028e448cbb24544b089b089c7416412682bf256512ee36186bb1295103e7ef82db12510d061a0835915310fce47b8cee84fb103c2028d8a84d72684135427b84f609f20d3c3f30975047e08f81a70d5a033a0d3c8d7023f4c342eb85d921e2047c27181a704e20f4a271c11f21e2176446843719ff2033a13ad09d0cb9047e08f85a318d5047e08f8271a13a033a0abc4b3144a287450f86d124ae18840ab411f823e4274192411fa1362a2c84e832306e20f5c1e98019018616742d0862f15421bac25084e5023e06440ca827504e2113430e92f909c600ac33f824d203612ea550d09d064640ec6584a8b9176492251dc38707123c4219cc4d506711c360b1867e81d706bc38680ea931332346b882151a31047e08f832292b3256416546778cee34241098ca4821b0934086875091df1b644c44471892e11c23ddc31111dd124e37384928397072c3dd484f8392213a331c1b10cc5130e0e384c280e3004c038417586d605d20b9c1a902e505fe0d8817e85c7072c17143af852a0eba4c4c49f252d109e2e483b5884e036e1da80da82930c4c0a4490ba012097a199c2891d6d0a9e1aa8eaa85430ccc366429b93120afa12cc259053326a414c82a11a310a6614d82991a4d096612c890b1bb60a9c68b433d8ae60cf24d4c29d052e0a7c6ba498393062b2424d8986930712644c145f78ab228ea212c4a52185108e21184250d7e17da4a8c95116d101e603c89a8811b018c04640df9b7e485c06f4a89a29e14148aa4a6588ee29921b7c01722d1036e06d842884f70dbc13d4427805e036c21344e7832a139a48dc2af1251197619284a50cb9152e48d83d281bf109421180df0a9529a62418f1e94cb11cc6b24a619aea11d4772456396be2e841ad8a4681b7036c2b14a438c46451251dc6d723f2192a049c3450125059e2a2816685df04c41774a31947628c45214a5f894a128c1df4a59a53248c2500ca0109a6134455e4a019402133c4fc499795162acc4fb899712f9290e6f88dfa948320d47704a3d899e13445254a3b9c32382c6fa47a98f5235ba51bc15f097505ae084816a946311cc22d8e10940b404430f82be920f0c54067475d8eba438a47dd2c511f6113a187c30f16e60c4c4834789940a164a33bc211042e3852199c57f066619dc3c441df802e00948c781de945308e439f4a19a2b6431480d415782ae4cfa4f7c03b006e3232481d1b70e7122ee00b8e02892718ac91043db91761bac249928507b5124e45d900911ae2ccc24948d7894a0f5a45dca290926432c41185a1213a2862249c49307f6224e8658823a136030a410c89315da2b941a28afe902b235c53744939452208c86585cb0926030c84a88bb201227ba249ca2910461bac2e5909b0b46138484e8497092612944108815117523c640a88f0892728a484e85a32136208c2e58493120622ea249c6eb1452138424b909d2136168c41185cb0942124c41488ba94572a745548abb12fe12844778ab694530954513d00904ad))))) (q (q (q (ReplayFast.packedGroup 6 0x488a172c2bd024642548a542b39f3a1bcc02d841d0d2e0eb2034d059057e01a4271411b9e3e0ba2035ca8b03ba0ae44c581dd057201ac08d824d911e096a08dc25700d7077408d817d02f60064878806b08ae0932144c28906663b3a144c2891d821184758428985121174757424d8032077415c90f102f605f4023811b00d600bc7bd876b261901ae00c81dd02fa43c40bd84b503460acc0f080a3014a1ecc0358fe5207613ec27e86a50cfe258451b406b814600640ee817d21e205ec25a81a305720ec41268fe509f201ac17283a912150ec6051801903ba12d408d82b9008e09241d84511a4b22b6475544afa1ce047a1d8c4392392223c35f83b08873097c12b85bf049910de3448eab1d4a1a1475443a3a196220c4c84347918e23221a0c53107ad0c8620d843685e714bc83a919485c315b47e3913485b7096425942d3a19629da13cc1c702060b844d6802e827b044c08a89f2821f0d048fa40998d8a234c80b4097812e2b5c73c82351dfd025e7f285391e4a3da404b874d0f0a477c8d68d04812f2b5c73c856d1fca14e47928f690a3213e404c80971a0a418c11c8f9304b902660058053044208e47f540978a3631c46398387006e0f9495791df042e1df43c08ec70eae1f747f284fb021e07747c784431dfe14441418d971cf2070c07b813d027608d42b68099001a09e437891350bc2178c36980970b9a3ef2129c6c30d7a153c56241858d7a0b6c13d41678482110c113869d04a649cc3c886dd214504be29a91aa821f0ab40ee4083842a0d1c09f808281c723e436740839faa020a02ec52f260e49e44298878800312bc6e48e990a2238a41048545000233142908e8b00ba172c2ae873f0fae08e439e8fc9046e08c43468e9a80bb3a640008cc5095e37242888e290a42017439f8239021d017674c8001198a038c6a784af1b9214447148209006a3a2c02c805d0a42174474d810f0472059c1188e57266a40f47c08ff4821f017412d40e3895e372474c85111c520004662810f051a016429090cf0a8a08248dd867d0d221cd439b81411f0a1bd4595855d246a188c2e991e8800312bc6e4812f007a3a3c3a984af1b9204bc01c8d4f007a3a3c000803100ba00642888e291d3215141048521187617442ae87cf0de63e147cd82390f7e3a448cd83ad1d26106c0528413030a038c395817d10cd04be2888e291d3215142578dc9041214840978e9b0ba215743eb873d232e08dc745412f807e12bc6e48e990a2238a4104805d0af6308c74990e71d1e1d743f8405d81de3a641d18e910a2238a402e80e50a8a12bc6e482090a423314190803500fe4b6c40491af0e021c1c2e98f850fae2cac8a8812f05e60b4a1d1c55f1d1e0e8c022804f0871157e07285111c5212bc6e480ef198a1e4c44f43a38746232c21cc4af1b9203942888e291d321484662828d25b50e8e07284af1b923a6429085111c520e8c6628321006a3a5440483c70ba24c7c74d43a38a2238a474c8545095e3724104852100ca0e8c1e484f90a624c241e08e9b07f6106c2e8855d26a610e2190c0e50a2238a474c8545095e37241048521198a00d402c807f25b61c0438382831f0a1f5c595855f10ee0b3431b83211d051d7625782848ea7439c74d468d9662395a288ce990a2212bc6e491ad198a08543a982411cae12bc6e48e8b05860a141188a668a231d4c1208e57095e372428882311d1514462578dc9235a331410a80350a423f2439a873b0e6e1bcc38286f50d1a12bc6e491ad198a08543a982411cae08e47e487351f2a1f447498a6f014a1cec3c280350a42091c61d85512406144474d856d0442002c3ae826701ca205c6a781411d2a0f1c8018e8e8a23144420a8e8f14e21e4e2048e968d27148410a86931f911d4e84e82568d1b444474845c98632095a257c1dd0ea61a3486584af1d36172474180ef15ae3a646628e57042e174453b82351d151d4e34680e5095e3a6c2e48e831c52404c7478e99041a03bc95a8cc48d1b1e4c3a98049095e3a6c2e48c3b1fca404c12f84fb1d1e47240d98e8b058a3e040bd91cb150e395c66282350d191e4e2e48e831d321e4c10b8fa919891e4e3a984af1d36012474c825b1fca13e412f80bd014a3a4c8c48dbf0ba22b0420e8ff9140a3a423a9c5c9058a01242578e9b0b923a2c3a980c101862174052888f0d4a3a5c3d98e93080e112a3a9c0490b92071461d875302f605f408d80b3005e115c7bd876ba0260f6a3a9ce8b095e3a6c81e8e57046a3ea48098cc51d1e1a3601b868c8dff120c32b44af8b9212bc16245c9a07607742e48cc50572353c0198e8b1d363f9474c90130a323a3c37f80e50ba2102c80188090f0238a43ee8ad71cae08d489a46ffa0263a3c74c80490b92331415c8d4f00663a2c74d868d046a395c4218ad723e608e471483fb0dfd1a3674c90131d1e3f9428c80490ea60fec34691df0ada1df472b8f8510862b5c11c91991c511d4e06080a51d2610144a2468d87f60972313c15d0bb727b406745c9903a404c74782b91a9e11d474b457b89ae03bc08f8371879a0dc21cec4130739139e2b6856b1ce5128e20589c2893739743b58eba84fb4d2413e8d7d080e35da1d8c75104b50c364b081a285631964158425d8ba21e220e9c57b0761052e4af909d14162824186825d141e052c2fc84a31426) (q (ReplayFast.packedGroup 6 0x128455744918e9e1d8c3374131815e05ec09887b688f7054c84f44718d52235a06dc401081a3d52038c01d00e1008601080da88af03bc1eb4087a1e2021a213d0f108f50616364818487d7019c3af416182c224021d8c38b147503f686580fc817b011c05e83ab82fa43c424841c7838e0eaa1d4c98311990e3e0e386628407146c10143738a4a1e22198c5a1071d0bce0d884d880e3008403840db8026036a133c52f10e1089622e8c9283e334840f88d2708be38420f8c45d08ee347a07ecba520ea16ac0dc91950a6216e441b8b310482093c06a837303e20bcc7fe916b266a1af411280b701fa099c250916d0d71099e07e81c9094e04cc3db88b506620c8c17a82c10a210846241845083e3425405c85aa83a306dc12b40df8ba21452055c8d11bed023e01f80ef1845000e0018d9b011e11c2003c40b02f1000e0f88da71b4a17441088d8f011e360c2058497000e000c0e88c99030e34dc2a480df09c5000e6d2800303e2369c0478d830816125c0558c99030e34dc1338d2715ae0ea2133c1f11b4e099c001c1f11b4e08446c7856b011e360c20580030a4a09746d24003811e360c01e80371a4e000c64c42119b4a07c46d3808f1b06102c2928211076232643f787810fba125c2e881871a6e1cbc6a1845722690ec60478d83000e0f2c0e842118762084404781f11b4e001c6d283d30ba22bea1d8c1f11b4e023c6c1840b0422326424b8da5030e34dc39783a988ae350a108c08f1b06001c10843a181de0f4a0c3c059006e14948ef820f0a8a1df449b91fd030e171c7c285cf035625c48a941f1a076023c6c1800703e2084605581d083e3023c6c18d27193207c46b182110742096487a43a1811e0fac6c141f19932023c6c18da503e208548d88d43074203941d483d3076205e41f5c4091b410ea6003842704550e86047811f0af50ba601a81d710161cd421889e0811f0ea41748c99008a36941d08da70ba20fac0478d8f000e01943da84e3a34e36221f5c3a905d2326420990a887530ba40558c988693174420e840122160fac3ed42e985d20ea46d242e985d2404c693826706910ec61ee855f1a850ba66d283b1000e085453b400785d2369c2ae8d430ada001c6c185250a2e326401b85cb0816138a2aec2e91b4e145c64c85cb1b4a157469381f107ba362413386928abb001c6c18517193236941748da70a4a172c56b8d370e7e08e44214007800e0ec68098d26800f432c1d88d43009647cc1748da707f6001c2098d8f0ad6145c64c85cb04ce14521d8c00705d2369c2b685171932432c2e590131a4e08cc28a8939085e4d6453940079b4a145c64c8215042e083c6938d3705d2369c28d85171932404c56b8d831a8600dc2b681dd0816001c11a825c85d3145c64c82e91b4a085481d8d2685d3369428b8c990b9640ec69381f10a4246c46a185bf05d215743eb873d0abe3f22174cda50a2e326481d8d2703e217642eb90cb0a7a150c6c492170c3e0ec420b85a1082a047c174854a8b7f40ec693857b94de157e1188d748a2f432c05580908763432c2e583b1193209046a181cd1aea08c46d282150d26362430f8cb114ce0a3416b8258876302ac89941d181de36940018d2703a2369c2e8826715f507461d880031a4e0fec8f0877d1f3a1bcc01f84151b1e07449858d888763369407783b11702174463d8da6884f0e846c184151b1e0fec81d8d2723c2227c3be8d37236215246a18d890567026c159422b8b5641d463541d1883a466c8838d371a863ec459740ab8156360c02280ef045607443e786f30156360c1e48d89233646446c7841b0a2d07466d280ab1b06011407780031a4e0744104822b951e34da0e8cda50156360c1e48d890006349c1e680ef0a42074489240ab81de36940018d270a420e5c0558da7023e358c109822b0796362421391250b964c32213c22b079636240558da701de36943e787d50de61e143f48d8f007e308a115c0031a4e36941cb80ef0156369c08f8d6304561f5c39e8259236908ae0018d271b4a0e5c07780ab1b4e047c6b182131b36190c27f81d18b960742055c0ab0006099c69340ab807e03bc0018d271b4a102c044817900c6082469b40039b4a010c8108da70ba2135c02190211b4e404c6c180ef0816000c12d823904be46f427d81c51b4a30148d68d370456358c0c683811f8202f448b8a87084e057c055422b841a253a001c0432042369c8098d830816010c8108da71b4a146c2e590131b0646f427d80031a862b5c69b85450456358c1068813071a1f3c4218f8504723e6a115d0cb031a08ac2a7c251019d000e02190211b4e369428d85cb103a153c001855f1ac6001c1568235000244d419487d91f2a088a2afc54f008640846d38da50a36172c86582f11aea08d489a87d91f2a1d1411c82570dda47247d4454f808640846d38da50a36172c8098d830ada138e3c48457846a35d21d8c3fb07fa363c1d6c03f18410ea62e88349a1ce369a0f8cd37041e15140f88da71f661f5c39e8fc904cf08dc6ba41f19a6e07c48738d8283e300d4107854500b20ccc0f8823904ce05e449b85d11b4e35d459882311a85099e02c820f0a8a0ccc0f882390a42102c6d38b311a8635d4118834904ce1cdc219896a8667016410a8521006a1d0c7c287050f0a1f3c03f87ef08660e32174cfb505c6) (ReplayFast.packedGroup 6 0x39e15d804301ea404c67884751a15004602182bb00760044073901319e1039e073803b00220aec0f58f3481cf07ac15d903b0076004435280e71dca3cdc3458f3081cf004401d903b057607ac7728aff156601941078ad71c8d00460f5801101ea0aec15c84770f51004614180f5002200ec0b7826f069e021403a82ad013b11dc74640758ba20fec03a851d0d0e11dc04e8757052a0c9c19492fb07f6163c2b291cb1cd902762e8879d087901d607b85d10d0e00cc28e80e701d2027408c813b00f601d40c787cf0fb22f1c7d9418f8bbe03dc0e186870a3a1d5c14a86fb06ce0ca4195818f0e5a1d9c196858f0fbe1f6c3f286f50c120e3485c432d89ea15ac37e86f0813b039c2ef80f70386174434380330a3a1c3c38987110e2a1d5c3ee86f50fee0a542c7860906ce0cb4194832b09da13d42b585670c7218ec7d987cd00ee0274378434f808600ec0f582d581ea11dc676426fa07603d415d81eb08ee218a0b7c03b01ea11dc0f58f2c807703d423c82bb01ea0e5c15c84750f5203d415d903b072e11d4431839701ea0ab415d800101ee0a0c81d844708de0fec4ab877d0eae05bc01d87810fba1dfc37a808505e209bc1cb816f046a0aec07a804308ea174468583fb057603d423a803b0696219415d8ad71ca109be2e8825d09d613b427985670ad21a0c2ad826f04da188c9348367232505be15d82b91241020611a83290136088a008c0f5057602040088f0d02de3dc2008c0f503d611e4008408185060aec15680f52076010c0f5801111160fec16a808108f2343a040c9570f021f743be87570076174423c800119ca03dc04042d581ea07ac008847903d600441fd91df0efe1e7c15d80f5207605b416a816f08323c3c05285d11862039421e42d585760b54784434b841e24da16ac0f5055a0aec00080f703d600441fd8283207600ec4458f7323be1e043ee877d0eae1744040c081094613ac279834b04dd02061b1834f12aa0972008c16d01ea0aec008816f1e6203d40b6801102de0ab474680f502da00440b7903b1e5e05b400880f502de3cb40b680110d0e03d40b781c30bbe08741e88033010a40ec15d888b07f60a0c178836d09da13c42a0853f09ee1bec14a836906960cb480087e10fbe1c143f28609022618ec2ab87c901021d9402b82d486db05b400886870bbe08740b6801120760aec44583fb06da029435285d11742432c618436d81ea03dc14183e906da0e2c1d885491c7d0fa62b58e6b15ae38fa1b6c1c306d90f460218cec843b03d40b7804319da03d40b7903b1e5e03d40b78f2d07f61514107821c86db451c1a58fc4843b1a1c2e88fb30f9e1f4c3ab87dd052a0d2c2754011a0760aec445804301ea0ab466b8e851dc63b9477080330ba2004471b88dd0e7e23841c680e50f9e4a3c3ab8e6314de086c14a40119dc240ec77185d105763b941568e850bbe03d407b804319ae00cc44583fb0506004476b934b06da15241f480e5186100462e881c30712016c2a18ad71cc615b41708731228e0874008436d8c3e4d2c166841b07a10bae08982ea8353239481f418d83524502021c0430d29019673782351e6d010e07780912026010c81d80cf01120db4032818d251a0f3a13ec195210d03d607a82bb0572000c81d90131b0211cc6cf422d90aa3f92006cf950eae177c00640f581ea15742c19013083103d615d855d057208b407a90130b061a94001868704fa2c022aec55d0abf029402482b91fca030406284fb1b861c222aec2bb0572000c15684130aba352c2398d488abb0aec20982b912420aec15c80030bbe160c352841307f608b434380f5050615742e884eb0fb23e543ab855f1a7a15b4006455f8b0246cc12a8b0a8abb0aec15c83fb000608b434380f50a46160c2398bfd0ba213ac3ec87e10eae1e148ef8399192a1d6c0678d3f1086093c0c6422d85760ae4001822d1ad215e46b285391eed0fe62c0897b239508b611682bb0572000c07a856b0a46404c6b28d7113de101412e422d85760ae400182ad1a8e177c0e180f50a46241c11683f91ad20e2c8178d711a5a151439987d922150fe615c8bf501de160c0c6c18d00920ae40678b3901120e047f2806100be068c61884fb02ba472c1fc422d857215942b6822d1a7506fe8098d6481eb0ae407a8d71057203d415d80030abe06fc2df8c8c845b15ec8e541bf95ae34b429188430472174439f40f58abe0aec15c8003055a0a0c8098ad7037e34bc6a488431fca177c11c8d7f09f613f48e58327125215ec64791990e821bdc137919d01ea113c6bc41bf8abe2b5c15d82b90006148c15681bf0bbe34a44218fe50472353427d91cb0af632248cc87430e7e1e142c591de837f157c56b82bb0572000c3438523055a0a0c1168d2910863f940df82391a9a13ec8e5857b1912157439f422d8abe0aec15c80030d0e148c14181c3045a11cc2e6855d15ae210c11c873f1a65173615d82b9241916fe077818d1fca15ec8c7422d8abe0aec15c80031fca028c27d822d0af611cc64a457b857203bc313928e8abf0ae415d80032026157c11a8d650af311cc6b743f9920e03bc41885db0872057c1c183f90af2183412d455f85760ae400190131a7a11cc69f455d870e148c2c5858523be1df43c187330fca2b7228bca1b02262672288c4a7217d138e84a92f489b3))) (q (q (ReplayFast.packedGroup 6 0x3bc07a40f78a7246f207ac0f5219601546b98d710ba2404c4c48aae81eb359407280551ae635c42e880ef191a27bc413834b083634b49a58d671082262410b80951aa1015602a8c8d01ea011407b83fb21f903d607a80f6827734b46b3811987ba34ea07bc055191a023c6b480ef007e35c48bd8d190a42046420b8d65007a0e643be8f851f3a03dc09d8d3b220e10749858d668277015464680ef22f634646b891b1166234b411c92c30412014c8e940f78232105c6b88055191a45ec68c85211aca00f41cc877f0dea1e1c39e877d1f3a3e14047803f01ee354410991b505060a64143852f1a8e17b409d91b11662213c69682390a7a07bc0c1413b9ad2006469d90e9220e12a4516841d10363fdc6b383b9076e1da419e411980aa1a546464055a1ce35940398d712076346402a8d2d0666466411c81191aa20f6c0b785030725046681d8d191aca35c402a8d2d0666466411c8b311a7601cc4c480f7023229bc1fe821b1ad22a4c8ba90fe80ab01cc81d89891ae2359428f805501ee03a4554813b082a47f42a4805b1acd015e02b800280ab03a402a405788c235aa02ac0731aa246c469d903b1312346401b8d710a3e2fcc00c87ef21ea1df43c3877f02760a6414386f31f3a1c1c37a91fd0e06351c888805700aa0c2c0a18d6f0bda359c2e384ff0aa2150429f85d3078635a425690e8831f436488a849d22a105be0e8825a827734646468215027634b41c981191aa104ee6468d1923c21e1c39e91bb042a03943bf86f50efa3e7429689ef072e46c469d816f09fe204c892853d1ace01bc09d84151ade35a420191071ad6106c53483d7078104ee87891b11a760a0c00c80c3226e063c20d91071ad243fc09d841f22ea17648e8828d12660f0a0c7c06f0c6e0a0c1e0811f1aa20c2c26f888f13b105be69d80e50b9604ec6b48431220d04ee1418c23082a43fc00b8647066a45d44e44119991a477c3c3873d13de1dec141877f0dea1df47c2851f0a8a454c166909d063d03de07b83a1023d03de07a811f01de359408c80f71ae1046608c80e71a3104666b2811f01de323407e8d3b01ca227c8f08d2d0efa3e7420a8d6f1ad2100c8838d6b083629a41eb40f7991a432c07281190aea0cd42d480f70a66093c68c92171531046687890cb0c8e446c28f8c8d0fde1df47ce80fd1a7635a487491070952106c84e80f710be28b4245845081ef432c28f8c8d0fde1e1c39e80e50006039c68c8989237611b438191fd153a2ae402b89a081eb3594074c4091add039e000905c813b11c434740978b12052a04ac00103b902064ae811712ed01de3e084fd205901d6260884880cb14bc3e58455047900ee1f68d2a8023018c0779044801f003c11b82311a81003e69282351a2500362e481fa8003000403a807701ea0a0c040803b00221a1c29185df046a0ca42b68295001a1d643ec87f30e96164430482230aaa003c1d74051a1962612008c01100a203d403a847908ee39b2008c0110572019442e822d03622c5201dc03b01ea01d423b80511e5902068098080807700ec03a4081a07601d442880f480eb40ec15d807501ea00447b98475012901d6028808100ee01d407a800100220ab415d885d01861ecc04b8e6f08ea39f204bc2350652250c4c6807b14d5020600883a520760aec44580e501ea01d40198011012e012404090f11e6a3f9407884f90ba22024723920300de1ba44d387b68103025c07a8475010206c4057804901ea01d401982bb1ee2056448a840b0275020607a800100ee0aec23a8075002201942af8e7d01023d6204bc2bb008640ec865801107a61a941fa40818eda1d240404095874a3cda03bc2bb057201444de805100ee0aec81d8f0f1dca102c03b82bb1e1a014477280750022477c3be86f31fca13ec04a8eed22ae106c7f491271ded025603b82bb20763c3c03a80511dca3c3407a8033012e01dc15d807500a23b9478691df0efa1d5c00080110506187c16684950abe1bfc77f4077802203d415d82b908ee0e943d4407581ce03d423c901300860b52032c0491019000615682bb0002004407a8479074a0274000405180a200447cc403b88f203d2008c03b00ca03d423b801120263b7a008d013189e40ec79782ad1d1a010c67682bb0d4a019403b8049002203d415c828307ae0f4c20c80a500ea05b410e8e430d721544901861f122a120c18a822f05d501de8098f2c80cb012481d82bb202603d415680010022010c1e980e900ee10640528095122a11d43528ee50d162b5c737806502c2437204ac07701d240ec15d901301ea039c23a8094812f046471e409588321a944458ee51e6a391c34585d1041e1cfc11c884500ca29ea03bd03b0576404c44580e707f601dc3be87ef1e6101de80982bb1e621d5c008901300860f4c1eb804901ea039c01982ad0576000407b81c305060e1c03b86f1012a063c0b792170c3e2454166826d04d212542ee832703be025c77f83291cf1063e15d8f7082df03a415d80f501ce00cc1fd813b9ca204662e8834a80ef1d5c15d80e700b23944008901300860f4c07a82ad0576000407b82830c3e0b3413684951ee21774008901300860f4c90b80e707f640ec15d888b01ea255c3bf86f501d20f5c03b8097890629a4828844880ef13bc04b80771f6503a680982bb207603d479b84751ee5) (ReplayFast.packedGroup 6 0x34016802b0c16166c34c8064805700b4865801900561f2c2ce90c3018500ae84e802d21960064372800d0c9e087406e80650a5e16b430e90e7005602441ed81f70191024604891ad01310326006852f0dca193c10e85ad2196006406e802d00ca199c30e90e70bf2160c1ed855107a6032440a8ab3153624f40d78b330ff1032600686e50c9e0874873852f0b5a037430e802d07b615441e9802b03f2453481d80191666032433b89bb08ea21346af821519150376006864f016717a4116402d8dca003432c84e0801b439c00c88930b3a168425b822d001a00b42b99335213a432c13e8438805b00348658019112616742d084b7045a175c3728429023e21fc20a802d0aa6427412b8dbf0166462452f40b38aa640ec05d80b305de0c740c388fd021a18c4034400da196175c37288930852167400c85a1096e168c01680dd0b1a0e0412881fd04d20034282819d23110376865859d0032168425b822d021618742f9909b2312037409186b88217095c8d880190b3a168425b822d0d8e07e418e80dd80320004064c89901660472016c5d70dca432c06e83ef005a20bc14c869507b500b686580dd226e0fbc2eb86e503be40ec08f8695005a2a2413d827f030a0c64207866504ae0a6c56c810a805b175c37281df21960c6c18b8257050200b4332862907fd00b60ef831705020c6c157811f223e4554016862b0ca60322016c25705423f7c15f810b102a4b14016410ba5ca2aac49e842f155103762eb86e503be40ec8658019082a168c2ce84290b42187425b822d069e0c6c18b8257054203741b180bb016600bc13b810b0e190d8e157831703be22ec2e188fb0d710d3e86585d70dca10a42ce80190b4221fc25b822d03be18742d1909b231222ec544827b1f5e154c18c82d504ae0afc52f434d8cbe20bc3168860840f0f1c84241d78aea308c20a850c80c300d410381d680bf018402f83aa80ef0f1c03b43478f1e46ea19ed0cb082a208a0f9c2cf050e07ca199c1f5144d0cb6882844880af1e4402b432b845e0efa194c6b50c950c7e25090be861b149c82981d68047288c926802286172794352422599fe000c1128c94815723241a380aa826343c40984065a1e2019217bd0f1247909e68788278815343c405440a7a1e2029a179d0f1156d0bae878926481e743c407942d5a1e21b32169d0f110d50a8687882a0859343c43ff4103a1e2040a162d0f105e50aee87884ba857343c44c742ada1e245b214cd0f110dd0a56878861084df43c41c7426da1e2212a134d0f110e909968788f7a84b743c4261423da1e21eda117d0f10b5d08b68788624844743c411e421da1e215c210dd0f12159085e8788ae8841343c49554203a1e23bc20fdd0f123ad07be878826483bf43c42f84105a1e204120e8d0f11f4d070e8788f96834743c40d141bfa1e221b20c7d0f10619061e878817b023a05f42d7416f869a05ba0c1c1ad05ed05be0a588f5121d04ee2158a9a81eb069491740e98222010a056c16d0246018c29d86190005018e0b681131396267a02ed0f100b9015e87885990c31000616480010589010e0218d7080ab104c61040439ade010c68c8057191a01546b98527000e35942e8840d009603a47e491bb04660a0c69d80ad1ad215ac03187cf0fa61bcc3ee91270b1e359c3408685000614d43cb8d6b08a63e341e38d6c80c7010c68c8057191a03a47e4898900aa35cc1198d3b0ba2149c7db838d00c503a60218057131201546b98d191ade10342e885270e721cdc3ee86f502323edc1c6813a80c7359c1ee8d2c80af015c0038d6501d20f246b380551ae6174403183fb1f6e1f5420987a50e5235a202bc0071aca01140218d1900ae08245478d2c81d3010c68c80071aca015c074806307f601546b980071aca35bc2098d690ad603d4001868500ae20fc60a8d6681eb001c86b8d6481d308240468d2c80c7001c6b2804526ce001c6b280450f3235b402a8d730ba2001c6b28045008634642938d670a86018c2ad863d1f12000a031c0551ae617440218d190a4e1f4c3ee80631a7603d408c4063800e3594022805723e5010e0df80079ae201546b985d10816001c646804300c614940b78d1923c21e043ee811901d105be0038c8d0086015c59c40e98d8234ea021cd2d1ae203a40038c8d02de01546b985d11fca20748df84fb0086000c1628d51041a253c23082391ad646cc393416f9a5a01546b98d191ae2050e2058182800f00dc02a8d732006001c68c877f0dea35c402a8d73234202540018d510c7e085c4b14007806e01cc02a8d730a4a07346b88989000e08cc69d814323be1df43c3877f0de61c1c37a816f1ada063c6b383dd1a5a060e2e888b082df35c40a191df0efe1bd40e68073131243d414180551ae6001c1198d3b006e015c24b816f1a5a0904221825b0b96080c27f86810c6e180c30b800282df477c3bf86f50efa06f42928387116215140c381830b0a17f20a1c0551ae6001c1198d3b1ae21494202858b1ad21cbc4228a291a59001e0e68073131201540038d72823308cc89a405780aa35cc02b80f5881a35ba02bc05701de323468c803501ca01546b98d711312174445e88a71a5a359c16982330231015e07a80ef202635944f780551ae6149464680e5009235c41eb83d30ba2209c404841b1a5a437c534805681eb)) (q (ReplayFast.packedGroup 6 0x129484d909d0846086c25980ed00f20c144a887bb163d000e084809f0eaa13f40258003089e009400f817f0181000e0d7804b20ee439c3aa8519013e13ec7f386a5094212940018cff00660282084c12321ce1a9404f810900961d5427d8fe70a3241dc0d7849703e2089401a81630942129400181a724ae06f47b984d302ad069e51281131349058e35284a1094a000c15182a9034e0a3a084c75509fa0cb42278485225e042411e40038006010c0fc868702c6036c6ca8bb308822ec20b1c6870ba2058c68e8c91046a36120b1c56b08022ecc5d88bb70b1e110486587d923e6058a0fccd8d1a4a368c64b8d87054a07e2050cfe7009602840de8f5d1c3e3c3c6878f751e8e0a8c0fcc347224d06f60d381bd01b610042e88e091e7608d467d41bd837a3d6c70e8f45046e0a8c20e81db0e6a1bcc7ce919b1102110c72a41bd8ba206f40fc82311c123cec11ac2370d2508c62b5841d1bfe08dc15189b483f333ec20e8cf6837b174421a879d0f3e1bcc3ed81f922ae33ec0de8caa83f33cec6ff81bd846e442a0d3cef71e1a3bb46728401083a174406fc5ef224d02867f384650142039486582e701be069c2e880db1df6383434382371601069e0d38eef238e3b9a0d3c68716162edc11b84011c01037e7078efd1e7e3d9c4488d02814347cc06f8f4f1c1e3bf479f8f671a0639dc2b78027037a0a9413187b90866028206fc4e702c61cd43e787d901be036c45f90011df5037e27385d101be150c2ad86010b1e164420088a326ae38020b1c16301b63d3479e8d01056639d20b1c4e70ba2037c1c4854302c6442439981bd1b79058e2ff85fb12b62ee45eb842f14722f2206fccf31bfa3ce406f8e7081431cdc37a873d0712150c2ad85fb0e61027e050815f009606bc3aa90e709fa14040d3805501820fbc0b1905b013e4c14412818e834f057c07680f1015e063c7c18925034d028602592d70186031494f900501da03c405084bf02c617cc0c741f783ee2b2c26684cb170907de5bf8aa1173906be1e39076823308cc42d410fa6ba27a204cc417023d023e89f844d000101e64e0807913c610bc497405580960152046c10f152247d201dc08f1aa6439c6b081af0232345c6af8d610a3617440478d5303ee13ec29a800303f2104c04c8d571aba15ac342858f0fb61bd401d84431a72037c64580ef011900ee08c8d5f1ac2146c2e88d2b00760e320fcc08f1aa6012c1cf808f03f2354a0fbc08f1aa61d540478d531abe104c04c91aa8233023c8098d52811f04646b0903b03ee04646b085cb011e0fec1fe85ab1aae43fc19a86a0811f04646b08d5f1a2e09dc8f0877d1f0a023c1188d38811f023c6458b31236208e48cc8d2a83ef0e5c0fb825b1abd07de134808f046a34e48d88d2b03ee357a11ac2351a2e08c411a8d17007a14b413b8d61081615b412e8d5e84ef345c0478c8b04d205e410a8d5e84d310246ae4235846a322c0478d6102330e5c08c8d5e846b09a481d8d61046a3542134c04904d2102c1fe8d611aae14cc0eb42699abe147c8ef87810fba44d481d8d6084b7358408cc1191fca14dc42c41f7991622941a541199aa6102c2e8851b1a2e050c8f08d2b0f021f7408c8d390e5e355c0fb910a813335841fd8d57083202642e8856b083a096c3c687c500161e8c1f0425b8f4210d2047d17b235a023a11dc69b0f61023e01d808f1a72439c6a9917b1a2e08ec0bc823184623542047d0e71aa645ec68b81c901fa15dc11d8d5121ea0a0c12c828b0a5e351401f80a32362246469592b906de345c11d91e10efa1bcc12d8d5b079635548cd808e84b7119c6ae423b87fa023e0478d5683f335840fc83a51916357c2e88d17009608ec04cc0991aa908ee34988a7046603948f98d3883f335846af8045079203bc6aa80f71a2e47cc1d68d391aae08cc1a441f7846e35420d7c40d1ab9009e893841d004e1e3206fc56f042a08cc20080de82ab0a0c30c88190246000a0a7c1f703f2259a094c55100de096a08dc04703862452075cfb5078a153408d40cb861e06ba00ec013003a25942584099878e262a04bc23b02aa025c865893512d206ac0758a4f093a27e403d905f0e361dd48a08a350e2e1eac85d843f0e3a2004096862104a2285c1b580cb013249a4220814f14ae04a4528409781d6293c11d8499047627e452980eb149e025c49a8ae712d1025e5298155047603ac52786210c6e27e448f864b10061de41348a35047627e40aa80eb149e18841278a170b6a41d42fb809714ad09a60aa88eb12d10556134823a81d728fc64081d302aa24d452680cd146a08ec4b483110db203ac0aa8969126a01ec4fc41558476432c52989690c6e128418f8c070dde295c0aa8a348477295411d89eb147d08ee52a823b04be49f451f4155835a295418892d10eea1ff4300849f0afa27e204ec6d302aa1ff404e864510221ad43f641558da61fac407815484d325a418989f884771ab451f421d9c6a3b4a0fec20d1b7107e60898117133907de0898115143506be54f8ac313021eec55f419d8a4e14ac3428902830b120c25c417581462cb2007c00f0462118c73b410d81da0b12085c23903321162042c08502e9037604290cc8193021411d4099810a1c2a048c0850f8d0196076806a805b0b4c191402b84d600ac5328a60805709ac3d4400d8032) (ReplayFast.packedGroup 6 0x127c08f8ae105fe03d438d8775031a06f208fc6e11612070404e8adb029606940b28a6315e2047c41e81c706fa131c3ba8b070e3605220e3ca2f11d1059633a902b2472394c3d8816504950526584849f0296044c37081c10ce61ec496e8149128d03d617f80f48383052c31a862b15c22c2409582ff249a2bc40c687750e36192204ec283013e02740ded24d15e106ee2508afa8367047458a41a794c6097a0a4c14914ed04f61e7808507a5020609e808083173b641974181830242540c5419f823a065a0c5d09d0302062c0c8d09b04bd062e0c0818b099e427455991dd09420ea20c5c18103621e520c0c3fb140213440c0932313ed0606370802913ee13844ae84a113f642743dd89f482eb0a4466141598646262a096d0cb00a22a8c4fe929d15a504768ee909b025a4c3400c817b02fa02bc077909d064a04740c3832304ca4ac20a8c00307a504b632d817d09c903ce35e84e4819f3e7420383e2803b00741394027998e3a8472c8ea7004e3a7a04ec35306a2052a012c015004900860cd809c803f007c01040cda0f605742fa833681930704170406d80da071a05dc0af04dd02760c880f2810b04b404280ef213640ca042c0c909ae03bc04e917b025a01cc06785d90796095c3598085094a0b2c014830104b22a0c49d8a7f019a1b644028ff513e502ae1658300810b02748bd80c909ae0f3406791ad010a02ec23c80aa825b268c064c2712011021610e8085042607f205dc03b0176084c1068d108177348c1028d34813b135c13880ef094a02cc80489e5013902ce58e88d50bce02ca056c0ad1b3a35fc22d8d94815b3c8c23a8a5a813b425407780c2810b231470e4029a13a2ac455280290966021484a8301064a2b5430c8819054d02162598aa513fe0d4c09180ad008500a60428ad1013a27fc0ba8029157610cc83a89408053261c0898aa5010a2b4436d907521822eec4a08191092e12842188ac9158604b45878029159e0bd40a984c7205626bc246409d810a2b4443e81b5013a2aec7fa86bf017605641da8ac3086202e44a0409d954a425456a808515a20fec2c384cf0b5629e41ac8f06810b021484d89fe810b29e40b690cb12822a941ab808515761344558898702ee1c8c39087ad0ee64c54355842f1586074c5648983025a12041d3934c810b27fc04284d3098e2b540648ace810b27fc4c381130dd602140a88153152e2b3c270909d092e2a940648ad502aa4a0c25982f105ea494419d408593fe261c0428acf213a2a9404e8ad50193168c0f44085810a008c56a408593fe261c865894101922a940dd825114fa29e4042812d15624064564417595aa2a944ff87190eee1c944c38ad5154a27fc1ad80dd89a605da064c153013902b64c3888513fd027638c835b212e0b42031c06305e24024449825f00c6271493e8db5264e018e04e89c500c649f4064409d80c61ab44e24063813a025c03180ad02ea276c0cf89d50c422774300889313b21b4c1f890b50ff620043b78fdd13ae03743b1874f0f5e298c4bf89ab031641a499b899881bb224c4ec806313ba1b4c4e985b301ba26cc8ba85950f1505d604e809700c627744ed860109a6224c4ec89b9034e060204ec9c5084a05d42d8897f112627644ed8559013a264a0d3c589132505d64e2806313ba180421289da813b276c03189dd112627642c489b91b6a0d6404e40638dc23ff403180c9912627643de892a80c725fc44989d900c615640ba89da80c740241c080c913b619ec03140c98192018a0cfcc811389032644989d90dae402417886e3062a26ac3118c6b049e264c4cc85b50922079c3a387e70ff608642ea86450466160c2fc80c90cce1a7a031c99f13264254091809706ba018a0bad3231389058e250810e8113028c9544025804a028c3a8405f8a6a0ac2003c29d052e001a01fc03f02ea017c044413784d60112031c063008502fe29980be824b18b4258411f8db21b5c57840f78da6161c19c40a9a0ea16aa053ca81072a486402140118d3a090412b801111da0b7416f82d707060e0405380a912d9022600c903d014605ec0be81cb005e20ec12181c2808b135c07b80ef008a021c04440f781ee049426b83cd008a04dc08f85351f12008c0ab411f8596047a0abc9590c3104de26b83cd17f504961b884d6823f190433082da82131a6411d409982120264084918d023d042686582f30b55034e091814f007503063268123007502fe02481d681433fc444b409f944201e60918042806703fc1578ef88007012c0198079013e4d6c0018a5d207213e4901909d033e47cc21c40038006012c04f91f300660b240ca81b30871000e04f8079074a00cc0258f890eaa000c27c83eb014205f400083ef22a902860d190b102f6028204fc0ef00f2012c7c48033015e03c40768019074a06bc3aa800302b200bc04f823d01a642c428480a1a256000204fc04b006601e4057801922d6427444e40798066426c98680ef006602bc0788019074a012c8738f890d4a000c165817b023a04c411e813704ca327c8b5909d07520bd421b4033874a012c03c80bf00660f347d8407981de00ce019804b1f120422019c04b101a030c0789077094a427427286bf1f1203b407882eb219632dc416890c8007027c83b804b035e1d5427d8fe70212000c019812504ea0a12019c17d0942)))) (q (q (ReplayFast.packedGroup 6 0x49e7858ee108160564087c28321ee089c45f40eb99c200d497288ed1e16031c90b83dd1fe608e473388bf1d0e0a4c08e8193200a1cd48ff8ef2818f011402788d9018e3c041ea908508d23c32063c04511b223b402782e51e1a047489f845d1df502160068126802f0af40ac400d832a0034075801702a100360738017005a224c1fd85a321ce003420a80c7010a0f6c3758ff511e2226c8d88026818f00b48044017821e005c07580c7223e4d7401683cb078e04dc1ed4017805a043c9a5819507b614c43e08017018e1dac165815709260ef200bd35d021e00b4042905d002e0f1c1ed80c701d6447c09bc06f1409005e08780c7005a4d2c4a683db263e2224009801710e604da087d35d010a04f4087833d0a91043e2ec935d005a0f6c0018411021d04f6016935d078e0f6c32a833d02a9031e9ae8019005a167c2d186df0b3606bc09e85bd032a0f6c03780c7037d0656042935c827b4d742d181af005a04f404283da827b4d742cf8487018e08b2087c7a7032a0e140aa40eb8bb2175c87385a1005a04f4087855100de187c1f582e301d610543d3410fa1ce04f401683db0796043a09bc19b005a0664163802d20121bac7fa826b026e029e47680a68337105c2d54199805a06840cc819b034200b416093230046186a0cdc19b034300b416085d70bb218148a6802d0b46000c4c5419b805a0b0483080230ca106661608650832306a40214101a42e0542070c8f31b4501a6034811d201101a680e82570472066403483c7084a038406a84b5048e097c19283da81c306d40bd822f04ae08e40cc81c311f20402034c1b502f608bc0c88257065601a40708426832305ec0da84890346095c06a81908203421c12f401b8202006c81240f981f2179201fc0ef007d0636051818c8327149c0ed418d848a095c55383830f61062e2bf913d0572088c4c5418586f21dd43fe82f8807300e408c41819fe2062a0b2ccf907e5056e1ae809e828b048c4b7803a82130c4c02840e7805a262a061d065029500b60168109261900b684d802d0212030a016d087032a064c84e85a10b3a168c37581090032175c0168439266a05143178fdf01cd051684e800d0645039e31782d5110d00b62eb935d0b42168c375802d0cb219c2016d09b113210549ae86eb0bae00b484e825701ce426c0ad81090a92003445d83230b460cc433c816f1962051428b804282b70424257402d8f6209b412982510059056608e81228213432c07e909d25ba24348b5832301ce056416f8109113220b2084d0cb02122c720acc0b90362017484e825701aa432c07e92dd121a446c90181a302b6057c1fb85ab02da402c27140e986c203a20a8c15107a905566df8256828b0a342ec85d703be453a096c19b21150446911811105da129c0c98794822318b4253405182aa0564542816502aa26140888a8d02b22a14028893f035604544888029028a04b4551414582aa26140888a8d025605645428051127e06ac08a891100521b540a2891313fa125c861411182aa05645428607130a0454028893f035606040888aa30daa42cc18187750ec20aac130818500520c9492f8fb5158d06164c2815502b22a140c08111154605144fe90c3094a2aba0a2d0b30eee1c9406e41118dde04444fe814500a205644c28a8502aa181c3408619127e06ac01486d124be2b1c24f818109b23c0a0c0c15502b22a140b2c35f14ed05660ac8051034d05660ac802900a22bf412f4163823a40f20acca8d02aa261494889fd0b622a340aa8aa3130a18dc300816302b22b3455784db02c9058e0aa8051127e26140d581a1122105560aa816282cb1284563416380a2097a0aad24d15a50446926898515a604b401481112522298c546412d8d5a2aba088ca85022205b40aa405180a24274551405186ea058c014812d212a2b4c0288a85064a18648fb405182ca2a340968051152a18cc93b405182c600a4096909515a618040288375084206b4335834507ce060405c8ab882cb058c014812d212a2b4c3008051093e0dd421081ad148504b60b1802906ea41d40964163a4fa2aba0a4c1ad14b24502043d00905e901060208fd3010e135a04ccdb51455017631980ef219641d428785b90132058c29883d300ba105405b9233077212fa02ec0ef0132058c29883d300ba262c83a90cb26462c742dc8c870291058e02e898b219641d428785b9261e169c2ba80a902c603bc1e981852465058e077809901520f4c865907524f2169c2ba900b00ba262c9918b1d0b724c3c108814981720522054c4170133432c054405da0ea432c2d580ef00ba439c1eb83d3082a02640b181652196143c2dc930f08fa084435c4165a19602642dc805d01de14c41a083d3190e1ae20b1c0ef21ce0f4c86585ab01fa058c84e8ffd161e3c7c35f890c80bb41d429790cb0032017498785b9052a185202ed0cb00b9052644c86b8823f04cc11e40ff81fe3be207ac52f04ce169a04ec09d24fa2bea04ec09d1611024e3358092813f2bec04e93231611027604e909d15e1027604e8b030f76265204ec995013a06ec8ee409d82960274585809f15e2266c38c87770e4a134c0bb814a813f052c04e8b0b01ea2b6c1b0809e81eb402404e8b0b02960c5418d8ae125222c2204ec09d15b603d408f8afd15e1047e1ba890904bd03d6584814b0226) (q (ReplayFast.packedGroup 6 0x2d3a03cc9cd00ee0bc403e8497213a2d7c0d686d506fe1dd438d8079173e0c5c8b58051167a254c03d818280f30bc44e6807d092e42745af81ad0daa0dfc3b987f500f206d40d98b4f068a19ac35184c5023a065c5cc4079948e4a0c03c407d939a01f45cc84c500fe01b403c407f85e206d486181b3173e3fe45a7860101262d7a03ec9cd1ff22d7c03e8b9f253a067c523407d9ff22d7c4e690c300d901de4e6807700f342745af40779632045403b8a4700f20474021407986aa42545d040779632056c58c811702da01e2039d2e500a101b60d686d50d020dd42b1837d0eee1c9406e8a4680d303bc75a8ed11c663354107806880d73ad4034c0ef01ca33549098e3280c3011c0e181310241016e90b80d503fe03c4023811b00da082202cc2cb010101062d285d113cd00fe0318497219602645c08b83123a2d5a01bc22905f60bf201ac131024500be44c82f3015e061c0a8401b805e006c0738dea8037006c0259085005e37940228ca1006a010c0a08de70036160c6f686a5006d00d66f3802f1bca006c4678034806f1a144e8401b808a00bc1ea804b1bca00646f38037007e3ddc23584530086378c2f5801a807f00bc6f280351bcd00de0178de50a6a00d62348dec805f0114650800307f6105c2098deb006a0f1c0178010806b379c01a8043025e11dc6f640358006379c20b8deb08260fec0258045194200440178077040e378c22e8dec805f17446f08ddf103e037a008c0111e16002c034402182ba051a008c011005e01147708021117e00fc09b8042802300bc0108de9008a3b8401e80350022172c00688b91e16102c1b990f70ada001c7338ea70a9e063201ac041005d00460178011004237a401780451dc2002c00390f707f6102c63d8f0a805f002c98680211bd2338401a85cb001a3c2c293802f1dc2102c3f780590f02049c97287dd06e644d42b284431ccd00be005800d1e1600bc030803704aa016a030c037001a3c2c2e580211bd2338401a8e67117e15b408c8515018e197202dc00b143e022201bc021001a3c2c01b88bf048a317a01bc00b001a3c2c017803700aa3bca01bc0211bd2003478585270b9633842b58fc30a2a1f6447692e502aa3fcc73382b31dd100be02a80da8043404c770800b00d600848d08f0c804311e4021401184e23a9a005c00b01523c2c008840d1e0900460059013001602a4785804519c237a401a8011024e4b9401b80430042104c05c8ef31e0a052c3268283044e064c87d8e670e6a133404d80ce8043002c0228ce10006018c0a08f00802337a478580f101da008402181c3005e22fc0088427023a2522017c52700160114670804b01ca00647ec805301c600ba010cde90a4e018445f80210016011467080e51fae4b6c02d8e3907ba3ba2030c5270016011467080e522fe3f640a0805b1e023ba41e38a6e806f37a40058045018d002e03e80370016019a01bcee100e60394785840b006e37a444a8e3900b223b4093810f21ee018484e831c80c303b407882d705ba197411e804702f6074202ccde902f2018487a403780163b8407c8f04801701f40748de900163b840398037027a3c2a01bce3900b200dc03983fb01ca00b402e8ea711ce484c03f84e90a521c047868f8503c22cac02180b9059e053c15a8e8681d3002c71c83fb1dc20394077889f19c1002e005807d81de3382005c0e91de601f40928ee100163c2c07e8e670ade026c0c4903b1bd1049620d841d26963ba2074c0e900fb03bc03e8ce081d303bc20a8ce1024a3c2a03ec05d1e16002e770852508161fbc3c087dd0f0e1cf43be8f9500e6039400c812507a601bc90b823901aa02c405b802f1e0a03a41ee80f100fa399c08d8105001615b435c822121be22fa092c073024a3b8467080e51dd2016c973813f026a4b9209fcee108160394670805b07ca00dc80187810fba1e1c39e8f0501d302e4770840b0b0610643978e67027e37a445f866d021e052c37c812301d104fe8d08a40824b04949a5413d8a4a102c67080e51c7222549098de9026b239c04a8ea6824b3b84670803720061dfc3cf840b01ca0c8207cc40d00c60254753813f0086078441a4069801a4c32033c00d0455018601088be8023004405e8f0a802337a401f8ce1006a004402382450a4e0184221872f0482036c868832700d200840ec80670e6a3a1c50f875701f244fc77d40698aca338401a830d0d023c14342818b1e1901866f48527007e338401a80111c72262c02c8f05081a04940308a710e761ce43c287dd0fde3b842098ef311323f0c03482e91dd104966f485271d4e00840ec80670e6a3a1c7c28757059e07b40f98239064e434205ec00d01fa4c32008c01111b5019e6f485270146011c01f81cb19c2049c029803503b21cd47c2806701ca3f5a033c03f024e028c02381cb207a05f40bd822f04ca3ba471c85470472093412b4021814637a4141813d008e05647538287053e3a1c78681cb00423dfc09a823d207a02f484a902300ce049430b413d850637a4021865d053a0aa40108ea71e1a17b409e82d9047904f614e8ea705523c34141813c82ab0b5c34e413d82b2010c05181371dc24aa429a9095230904de23a8f04824f23b4972802d1e1622fc075c24104a60632063d2e511da049c02780c701d63c3484282bd1c9a081c28384130765) (ReplayFast.packedGroup 6 0x3c1658075213a08fc180888c801f262c00482f3016e06e4058907509420174076916b000e07bc0b386190506003c84e84e50d7a007417a803b00260054765845f1d85005607790cb01ca174404e849b09ba23dc131845f1ba1004e07780e51da233546ec82631d75003e30f806f01e609ca004c0ef1316128402e80ed22d6001c0dc90cb0006004c12b823f001207bc0a8854b1e3e01bc2a8805b014a106c05d80c5006200544718db50842162c00b88b7001e3d9c2318da2801f432c210858b00ba03bc072800f0086020c2318d02802f017407780e51e66360467780831bf1005602e90cb01ca01042d2809d1142184a004c0ef1316001c0098003094203b40dc8009055a113483a850502a201bc02d80bb058600aa004c98b000e004c00184a122d60024144805b0155004e077824f020100264c580032196095c80882891b6a108421680ca800f03bc0049223002e49f40dc8007004203b402e89bf005200cc01183d3219600940098015016e427483a88c3121a22a450c80d1078900960dc909d09ca095c35e86bf004a12c2006c1b9016a02bc006403381da00640304029a4460ab4226850b09fa144c496402381de03945188ce91a6226a496d401780460022003c009000e005a011c1111315005e0888ba4800f017400b8021137e49f400390cb00a2262c0118905013201ac0db9214804749f400380290012488c4ba8a750f76402453640178042001c1fd805d219626fc00b8050804300240dc804b1316000c058800d81e612c2004d16b010e003402e916b000e432c004898b000641d405c8051124e42744148f7c8013003402e916b000e262c4df84a10011005e02e80ef01ca01a42e88cd31c62484c7594009a196014484e890520ea002403483a901721624493400da2d6001c006806720ea02e44cb400d801a427486592dd121900368b5898b094e072400381b901da00a400680170076008483b812f01720162010c03b21960144077897d00820414038811311f227da00bc0ed0146072402382eb05e61424213813303f500368048978801302644c5400781de327a002c0051942404c66b80051942001c7c390151165001e66b80051942001c0f088ac800f001c0028ca123420002003c005194201340028ca103ba001465082b519ca23044578005800a001c05e801711720034004801119c617440e6804b23e60914036805502c60fec5da8cdb0086337c2b5802125ca09040c64021833a339429a90e508be337200bc00d001200440028007017a338c2e881cd013e012c8f98245011201540b1805f07f6336c02192e519be15ac0ce8ce50042472c011818a801b004400280bd19c617440e688ed00a20014003800921360222004d0cb0022001405e8ce30ba2027c8658011017a338c2e881cd0012017c0394009a19607344768050800f00140e6801919ae005c671802d001a00242bb88ed198e43d414f8287000e33946618f7f0a5e17b407a810b1661005e66b803d000a00440e685d10286102c8018cb30f0e1dfc3c082410e7a1bd43ee80172366159410f868100be23b466389631cb60e4431b82830c2e339200bccd7007a00440a18cb30816174400283730aca110a002c011039a32fc0028cd7007a005c67188a30ba215b42058372802f073400c802d001a23b4663800921ea0a0c14f8287000e339466180471efe0adc15d803520f620e2004c40919bd001600290e719c5001665f80110a4207342e888ab0ada01f42c9807f0fb21f8c7ca873d000a0024476801705ca011401c8042802f14d4008801719b20f541a4839d19b5005e0088521242e3fcc11c8cc31f26005c0ed82910085002600885210ba2164c3f1873d20f205340258cd90086081c00b4005802232fc2b685d1039a22ac03e8ce5000a01e488940058022148465f81cd1156174403e807f0ada164c3ec87db0dea339400480330a8633643ab88ed0c3e3fcc1668cc300f6001408c4033802217442ad40098a4215b42c987e30e7a1f0c021863f198e00cc03c8cc303aa04642ef85570012032203fc0110a4215b42c987db0dea0734972838d196501f62068cde80f7012c672828305260aa46618043023a1e6a02fc0eb11550116022807919ca0b9402f8175008501e6141804505520a4c02180ff1985005e00b898a80eb0c24060406d801a21a2027c077009e01b48048b5e80db01d45d0806d1399013e2db804e80eb027c027807b0c1e01d403c9075061501ee03a8b5f212a273403b8b190606051203cc075212a20ac5af89cd148e06940278077170213440bb87210ee60ddc90d83030c5a11fc58c4075939a4254027807715fa2c640a2830700a1013e5cf807b16be1b6403c8a4700ee273444d923f02261eec0a2807500762e4c0958b3d24a23ed45a792cf056e0d0c1ef804f1d3a11cc755407b80ee402203ccb9f139a04245cf8077139a48fc84a8ba10c02262c253900916be06b48a280790c460d141aa8b3d169e494458c4079836a18044e6807706f206b48a281850ee21dcc3578b3d0e9e1fd435181392446133c26281e517022e640af8b0f03462e2c7ed8247161901de03c8ba100ee49345af4077939a01dc5cf807917424254523802d03d22e64477809e80ef01e45d09095148e00b40f48b9902a6131c4e6811300ee2bf4307883316be014433a81730686))) (q (q (ReplayFast.packedGroup 5 0x16cc3b8877325e602443fa92d906b212ac31c87951705005683a800d0026001c00082f1085a271c5c481ad0ac22be2009cb8f085a2e12007d07521960fd2006d0752196003c1fa800c801f41d48b5800105ce0e9c00382f111fe27445ce8ba311d605243bb8b970e4a0eec08681f708f6292a006d16b001e00342628b7e801f133c006c001213a0b9c36580d7000e41d40dc82f1001a003c05a81290536095a007d09d25aa29144789080801b05b41ad848f06f626c455686b1039d001e83a909d16ae26dc5b1842d0b0e2d6400392950002427436588df016a00348ee8ff502be196c44e82f6801b000484e8b6316ae06e401690cb16ba13243ca813b1edd001e84e8b5720ea2d8c2c380070002047401691dd0006367c2048d80800f000484e8b57085a2d64077809520ea2d8c2c389b7037200b451984d5034a03dc5a2800707b200345ae81690406003c0708a9a801f000407d891b1ef100360a990570e3e05c2003c1b920164adc35f85c50b8242fc908820302d2003a000c007000207ac00080072196003402780ed0026005481d8f7c802b001c0248001201207140dc8015017242540578ad91042061c8588017032e04cc8ed915b01a1004e00680ed0002432c0278007009240240dc80131efa005405c9095015e0fd456c8ed11d6a147c410801715ae25cc44b8068802f000400381c503721ecc83d90b1019a05840f186bb02660d342884015a18223c2009c001000e402407780fd00ce02fc83a83fb017223c4013400d8002402444d8b330dce001c024862d21be197a000c013000e07140dc80ef009200341e983d700de002425080d70c3e077401791a10cae09e4000400d802603bc1e9800703ba001c00984570942005405781c5030e012486f8001089a49f4804800d05ea165a00ac1b9000e004c22b80170942012400a90df011d005e03282ea802b001c02490df20ea004c93e90090b2e03bc471820b10520642009d013000d003e0dc8fe709ca1afc80540099e3e4d2c1db8a04800f001c8b58009002a005c0078283016202e405b90751316432c25382f3016622a400e806f009e0ccc01b803b0026030c1d185890226292a00ec2010c6a09ca00bd009131604bc03385f901da06e412b824920ea22a489e80170176099403781f502be04b417a80a1007d005e865804f113623c47be4015a2d6002400a8067002e4024180801d212a034a00ed0cb07ea2b647544017a0120a0c00a82cb0012019c8b590cb000e016c83a889b07ea004a00ac0ed037202e400782eb0595003e05c80b720ea002407681b903a24024077826b014d00268b580072196017400480b905e6) (ReplayFast.packedGroup 4 0x6e43ca832312ca00040dc879506460b7411e80eb05ae022c04a8ffd0d7e00b40048ab52016016c802816b02de002c02180d90d4d00265d28009001a001e00090cb000d0036000802d01d606e43ca832305ae022c0b78011012a002c35380ef000a0c9414180e511320f4c0a8882d0086006c1cd90e508be098c773400b83721e54865809f0296226402180110b76044c21d400780ee001c05c9075001a42748b58ba315661564478800a801b41d484e88f1001e004c0068001005a134c7834013a2d6003c000909d20ea23c41788a330296292496a85890c020cfc3579144801f125c5d2400da0ea000484e82f10b120e8c9418aec800f41d4865800707ea003a003c00d000e41d400082f1170a274400988eb0d961ddc392916b1746274447f909d0f762e5c00a815f016a047a00aca4b11e228f40bb400f83721e545d2800d0372129c0078ff502be1aec25e80ed088a063a007c00f000e41d484e92d5099e005400082f112ce49844e7401591e2000417892d10eee1c9486590830d624bcc06e894a801f2e94003801500022e0c178806311d61dd43fe81ad092e003c19492f2801f003c00ac06300020bc437389df1fea125c9418096801f432c491400d800e1b6c1b2907503720004178800d0026003c00a806316fe2dec0d688eb0cd2)) (q (ReplayFast.packedGroup 3 0x141fd8003012a02bc05a909d0032425401680ef001622747f88181216205946f7808d042a02b2002c00901722e940068ffd0d7e2e9484e8009212a06c4000802d01de039408e80950006065c418817f14ba26fc10b90b100a61ae468d805708960a0c00892e1000900362508006801700240d880af016a035c12b92fd1b7e404400f812911f20afc08183f8801341d484e80191ffa1aec35e81b90f2a2e94000802d012a03b40048007064a0c8c00689bf00161adc0b7400b850603bc0728a1d25ca002a006c0ef0006012c1e380b12562041a005c0ef000a000401680e5001610242058f06801743d455e40098002) (ReplayFast.packedGroup 1 0x213a000484e80848003097c003927d174a0024000811d032e06c407684a1042e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25480 : (runProg 6 (evenMask 217) (s25480,get4 s25480 0) p25480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h42 h70 h76 h84 h86 h88 h94 h104 h106 h110 h112 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s25480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3863,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),(R Z5072 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1927 40),(R Z6159 u116 116),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u42 Z2977 42),Z7266,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R Z165 u36 36),(R Z4254 u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1287,(R (R Z5225 u36 36) u84 84),Z1287,Z1287⟩,⟨Z2214,(R Z6699 u110 110),Z2214,Z2214⟩,⟨Z3177,(R Z7567 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),(R Z4588 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1405,(R Z5389 u86 86),Z1405,Z1405⟩,⟨(R u113 Z2529 113),(R Z6871 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3351,(R (R Z7724 u94 94) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4929 u76 76) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u88 Z1649 88),(R Z5758 u36 36),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2745 113),Z7135,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,Z5112,Z1046,Z1046⟩,⟨Z2016,Z6275,Z2016,Z2016⟩,⟨(R u63 Z3024 63),(R Z7296 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4322,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1304,(R Z5262 u84 84),Z1304,Z1304⟩,⟨(R u112 Z2273 112),(R Z6753 u94 94),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z7635 u94 94),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4724,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5557,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2545 49),(R Z7049 u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3452,(R Z7755 u110 110),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z754 79),(R Z4976 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1761,(R Z5787 u36 36),Z1761,Z1761⟩,⟨Z2791,(R Z7169 u110 110),Z2791,Z2791⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4084 u36 36) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1156 88),(R Z5149 u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2084 42),(R (R Z6519 u94 94) u110 110),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3087,Z7356,Z3087,Z3087⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4432 u36 36),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨(R Z1335 u94 94),(R Z5289 u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R Z2347 u111 111),Z6791,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u127 Z3252 127),(R Z7674 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z580,(R Z4782 u84 84),Z580,Z580⟩,⟨Z1502,Z5623,Z1502,Z1502⟩,⟨(R u49 Z2596 49),Z7080,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3503,Z7786,Z3503,Z3503⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5010 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1814,Z5829,Z1814,Z1814⟩,⟨(R u127 Z2846 127),(R Z7199 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4152 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1235,Z5180,Z1235,Z1235⟩,⟨(R u42 Z2144 42),Z6607,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R Z3121 u116 116),Z7432,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4516 u36 36),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1381,(R Z5349 u86 86),Z1381,Z1381⟩,⟨(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R (R Z6836 u94 94) u116 116),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2501 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 (R u112 Z3293 112) 127),(R (R Z7694 u94 94) u116 116),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4908 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,(R Z5715 u36 36),Z1519,Z1519⟩,⟨(R Z2672 u36 36),Z7116,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3566,(R (R Z7837 u110 110) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R Z914 u84 84),(R Z5031 u76 76),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1894,Z5947,Z1894,Z1894⟩,⟨(R u49 Z2927 49),(R Z7240 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3873,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z974,(R Z5077 u86 86),Z974,Z974⟩,⟨(R u40 Z1935 40),Z6175,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2987,Z7271,Z2987,Z2987⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4268 u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1292,(R Z5236 u84 84),Z1292,Z1292⟩,⟨Z2224,Z6735,Z2224,Z2224⟩,⟨Z3196,(R Z7586 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z450 65),Z4612,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1409,(R Z5415 u86 86),Z1409,Z1409⟩,⟨(R u113 Z2533 113),(R (R Z6878 u110 110) u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3363,(R (R Z7729 u94 94) u110 110),Z3363,Z3363⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4936 u76 76) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5763 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2768,Z7144,Z2768,Z2768⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3990,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1071 u86 86),Z5125,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6315,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3049 127),Z7331,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4334,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1308,(R (R Z5268 u36 36) u84 84),Z1308,Z1308⟩,⟨Z2295,Z6762,Z2295,Z2295⟩,⟨(R u63 Z3232 63),(R Z7641 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4741 u36 36) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1452,Z5572,Z1452,Z1452⟩,⟨(R u49 Z2549 49),Z7055,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3460,(R Z7760 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4981 u36 36) u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),Z5795,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2802 u86 86),Z7173,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3706⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4100 u76 76),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u88 Z1162 88),(R Z5155 u36 36),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2130 u106 106),Z6539,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3095,(R Z7367 u116 116),Z3095,Z3095⟩⟩,⟨⟨Z300,Z4466,Z300,Z300⟩,⟨(R Z1339 u94 94),(R Z5301 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2356,Z6819,Z2356,Z2356⟩,⟨(R u127 Z3257 127),(R Z7679 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z589,Z4818,Z589,Z589⟩,⟨Z1507,Z5657,Z1507,Z1507⟩,⟨(R u113 Z2632 113),Z7097,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,Z7803,Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5015 u36 36) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1848,Z5837,Z1848,Z1848⟩,⟨(R u127 Z2852 127),Z7226,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4184,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1256,(R (R Z5195 u84 84) u86 86),Z1256,Z1256⟩,⟨(R u42 Z2148 42),Z6623,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u63 Z3127 63),(R Z7442 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u40 Z371 40),Z4532,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1389,(R Z5360 u86 86),Z1389,Z1389⟩,⟨(R u49 Z2509 49),Z6842,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3297 127),(R (R Z7702 u94 94) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4912 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5722,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2705 49),(R Z7120 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3579,(R Z7841 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z925,(R Z5044 u76 76),Z925,Z925⟩,⟨Z1901,Z6011,Z1901,Z1901⟩,⟨(R u113 Z2943 113),(R (R Z7245 u94 94) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z984,(R Z5085 u86 86),Z984,Z984⟩,⟨Z1956,Z6215,Z1956,Z1956⟩,⟨Z3006,Z7282,Z3006,Z3006⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4280 u86 86),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1296,(R Z5247 u84 84),Z1296,Z1296⟩,⟨(R Z2238 u111 111),Z6740,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3200,Z7604,Z3200,Z3200⟩⟩,⟨⟨Z471,Z4640,Z471,Z471⟩,⟨Z1413,(R Z5532 u36 36),Z1413,Z1413⟩,⟨(R u113 Z2537 113),Z7037,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3413,Z7733,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4942 u36 36) u76 76) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5774 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2775,Z7158,Z2775,Z2775⟩,Z3651⟩⟩,⟨⟨⟨Z35,Z4040,Z35,Z35⟩,⟨Z1081,Z5137,Z1081,Z1081⟩,⟨(R u40 Z2040 40),(R Z6335 u110 110),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3061 127),(R Z7340 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u70 Z277 70),Z4366,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1318,(R (R Z5275 u36 36) u84 84),Z1318,Z1318⟩,⟨Z2313,Z6767,Z2313,Z2313⟩,⟨(R u63 Z3238 63),(R Z7648 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4752 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,Z5586,Z1490,Z1490⟩,⟨(R u113 Z2573 113),Z7062,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3465,(R Z7765 u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z786 79),(R Z4991 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1796,Z5806,Z1796,Z1796⟩,⟨Z2806,Z7179,Z2806,Z2806⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4124 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1217 88),Z5160,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2135,(R Z6559 u116 116),Z2135,Z2135⟩,⟨Z3101,(R Z7394 u110 110),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z328 79),Z4484,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1356,(R Z5310 u84 84),Z1356,Z1356⟩,⟨(R u42 Z2366 42),(R Z6825 u110 110),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R u63 Z3265 63),(R Z7685 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4850,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1511,(R Z5671 u36 36),Z1511,Z1511⟩,⟨(R u113 Z2636 113),(R Z7107 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3539,Z7807,Z3539,Z3539⟩⟩,⟨⟨Z876,(R (R Z5020 u36 36) u76 76),Z876,Z876⟩,⟨(R Z1866 u104 104),Z5860,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u40 Z2871 40),Z7232,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3794⟩⟩,⟨⟨⟨Z139,(R Z4202 u84 84),Z139,Z139⟩,⟨Z1262,(R (R Z5199 u84 84) u86 86),Z1262,Z1262⟩,⟨(R u42 Z2152 42),Z6669,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3152 127),Z7455,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4552,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1394,(R Z5370 u86 86),Z1394,Z1394⟩,⟨(R u49 Z2516 49),Z6847,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3317,(R (R Z7708 u94 94) u110 110),Z3317,Z3317⟩⟩,⟨⟨(R Z693 u6 6),(R Z4919 u76 76),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5727,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),(R (R Z7125 u94 94) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3614,(R (R Z7850 u110 110) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z940,(R (R Z5057 u84 84) u86 86),Z940,Z940⟩,⟨Z1917,Z6103,Z1917,Z1917⟩,⟨(R u113 Z2953 113),Z7251,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z992 u24 24),Z5104,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6231,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R Z3014 u106 106),(R Z7289 u110 110),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4310 u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1300,(R Z5257 u84 84),Z1300,Z1300⟩,⟨(R u42 Z2245 42),Z6747,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3208,(R Z7631 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z480,Z4688,Z480,Z480⟩,⟨Z1427,(R Z5548 u36 36),Z1427,Z1427⟩,⟨Z2541,(R Z7042 u94 94),Z2541,Z2541⟩,⟨Z3433,Z7743,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z747 79),(R Z4957 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1735 u36 36),(R Z5780 u36 36),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2779,(R Z7164 u116 116),Z2779,Z2779⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4058 u76 76) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1129,Z5142,Z1129,Z1129⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6443,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z3073,(R (R Z7350 u94 94) u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u70 Z288 70),Z4416,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1328,(R Z5282 u84 84),Z1328,Z1328⟩,⟨(R (R Z2342 u110 110) u111 111),Z6777,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u63 Z3247 63),Z7655,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4768 u84 84) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u94 94),Z5606,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2577 113),Z7070,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3491,Z7770,Z3491,Z3491⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z5003 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1800,Z5816,Z1800,Z1800⟩,⟨(R u127 Z2834 127),Z7187,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4136,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5166,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u42 Z2140 42),Z6583,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨Z3113,(R Z7423 u94 94),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z340 79),Z4504,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,(R (R Z5330 u36 36) u86 86),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6830 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7689 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4893,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1515,(R Z5709 u36 36),Z1515,Z1515⟩,⟨Z2665,Z7112,Z2665,Z2665⟩,⟨Z3557,(R Z7814 u110 110),Z3557,Z3557⟩⟩,⟨⟨Z888,(R Z5026 u76 76),Z888,Z888⟩,⟨Z1871,Z5903,Z1871,Z1871⟩,⟨(R u88 Z2900 88),Z7236,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3810⟩⟩,⟨⟨⟨Z149,(R Z4234 u84 84),Z149,Z149⟩,⟨Z1268,(R (R Z5206 u84 84) u86 86),Z1268,Z1268⟩,⟨(R u42 Z2156 42),Z6683,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3163 127),Z7478,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4572 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,(R (R Z5374 u36 36) u86 86),Z1401,Z1401⟩,⟨(R u113 Z2525 113),Z6861,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R (R Z7719 u94 94) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4924 u76 76) u84 84),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1628 u24 24),Z5750,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2738 113),Z7131,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3619⟩,⟨⟨Z962,(R Z5064 u84 84),Z962,Z962⟩,⟨Z1923,Z6139,Z1923,Z1923⟩,⟨Z2965,Z7255,Z2965,Z2965⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3864,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z969,(R Z5073 u86 86),Z969,Z969⟩,⟨Z1929,Z6163,Z1929,Z1929⟩,⟨Z2978,(R Z7268 u110 110),Z2978,Z2978⟩⟩,⟨⟨(R Z166 u36 36),(R Z4258 u86 86),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1288,(R Z5227 u84 84),Z1288,Z1288⟩,⟨Z2217,(R Z6703 u116 116),Z2217,Z2217⟩,⟨Z3192,Z7577,Z3192,Z3192⟩⟩,⟨⟨(R u65 Z446 65),Z4592,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R Z5405 u86 86),Z1406,Z1406⟩,⟨(R u113 Z2530 113),Z6872,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3352,(R Z7726 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4931 u76 76) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u88 Z1650 88),(R Z5759 u36 36),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2753,Z7136,Z2753,Z2753⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3915,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1048,Z5113,Z1048,Z1048⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6279 u110 110),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u63 Z3025 63),(R Z7304 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4326,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1305,(R Z5265 u84 84),Z1305,Z1305⟩,⟨(R u112 Z2274 112),Z6759,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z7638 u94 94),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4726,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5558,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u49 Z2546 49),(R Z7050 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3454,(R Z7756 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4977 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1762 u106 106),(R Z5788 u36 36),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2793,(R Z7170 u116 116),Z2793,Z2793⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4086 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1158 88),(R Z5151 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2109,(R Z6527 u94 94),Z2109,Z2109⟩,⟨Z3091,(R Z7358 u110 110),Z3091,Z3091⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z4436,(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨(R Z1336 u94 94),(R Z5290 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u42 Z2353 42),(R Z6807 u94 94),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3253 127),(R Z7675 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z582,(R Z4787 u86 86),Z582,Z582⟩,⟨Z1503,Z5624,Z1503,Z1503⟩,⟨(R u49 Z2597 49),Z7081,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,(R Z7793 u110 110),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5011 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1815,Z5830,Z1815,Z1815⟩,⟨(R u127 Z2847 127),Z7215,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4168,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1236,Z5181,Z1236,Z1236⟩,⟨(R u42 Z2145 42),Z6611,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3122 u116 116),(R Z7434 u94 94),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z349,Z4520,Z349,Z349⟩,⟨Z1382,(R Z5352 u86 86),Z1382,Z1382⟩,⟨(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R Z6837 u94 94),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2502 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 Z3294 127),(R Z7695 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4909 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,(R Z5716 u36 36),Z1520,Z1520⟩,⟨(R Z2673 u36 36),Z7117,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3572,(R Z7838 u110 110),Z3572,Z3572⟩⟩,⟨⟨(R Z915 u86 86),(R Z5033 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1896,Z5991,Z1896,Z1896⟩,⟨(R u49 Z2930 49),(R Z7242 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z978,(R (R Z5078 u36 36) u86 86),Z978,Z978⟩,⟨(R u40 Z1936 40),Z6195,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2992,(R Z7279 u110 110),Z2992,Z2992⟩⟩,⟨⟨(R Z189 u76 76),(R Z4272 u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1293,(R (R Z5237 u36 36) u84 84),Z1293,Z1293⟩,⟨Z2229,Z6736,Z2229,Z2229⟩,⟨Z3197,(R Z7587 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z452 65),Z4616,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,(R Z5416 u86 86),Z1410,Z1410⟩,⟨(R u113 Z2534 113),(R Z6880 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3366,(R (R Z7730 u94 94) u116 116),Z3366,Z3366⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4938 u76 76) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5765 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2769,(R Z7148 u110 110),Z2769,Z2769⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4008,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u86 86),Z5127,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2029 u111 111),Z6319,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3050 127),(R Z7332 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4336,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1311,(R (R Z5269 u36 36) u84 84),Z1311,Z1311⟩,⟨Z2300,Z6763,Z2300,Z2300⟩,⟨(R u63 Z3233 63),(R Z7642 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4742 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1453,Z5575,Z1453,Z1453⟩,⟨(R u49 Z2550 49),Z7056,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3462,Z7762,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z763 15),(R Z4982 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1787 u36 36),Z5802,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2803 u86 86),Z7176,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3716⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4116 u76 76),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1168,(R Z5156 u36 36),Z1168,Z1168⟩,⟨(R Z2131 u106 106),Z6547,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3096,(R Z7374 u116 116),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z308 15),Z4468,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1340 u94 94),(R Z5302 u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2357,Z6820,Z2357,Z2357⟩,⟨(R u127 Z3261 127),(R (R Z7682 u110 110) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z590,Z4823,Z590,Z590⟩,⟨Z1508,Z5660,Z1508,Z1508⟩,⟨(R u113 Z2633 113),(R Z7103 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3521,(R Z7804 u110 110),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5016 u36 36) u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1853,Z5854,Z1853,Z1853⟩,⟨Z2859,(R Z7227 u94 94),Z2859,Z2859⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4188,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1257,(R (R Z5196 u84 84) u86 86),Z1257,Z1257⟩,⟨(R u42 Z2149 42),Z6627,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3128 63),Z7445,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4536,(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1390,(R Z5362 u86 86),Z1390,Z1390⟩,⟨(R u49 Z2510 49),Z6843,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7703 u94 94),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z669,(R Z4913 u76 76),Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5723,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2706 49),(R Z7122 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,Z7842,Z3589,Z3589⟩⟩,⟨⟨Z926,(R Z5045 u76 76),Z926,Z926⟩,⟨Z1906,(R Z6015 u110 110),Z1906,Z1906⟩,⟨(R u113 Z2946 113),(R Z7246 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z985,(R Z5086 u86 86),Z985,Z985⟩,⟨(R u70 Z1957 70),(R Z6219 u110 110),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z3009,(R Z7284 u116 116),Z3009,Z3009⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4290 u86 86),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1297,(R (R Z5248 u36 36) u84 84),Z1297,Z1297⟩,⟨(R Z2240 u111 111),Z6742,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3201,Z7611,Z3201,Z3201⟩⟩,⟨⟨(R u42 Z472 42),Z4648,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1414,Z5533,Z1414,Z1414⟩,⟨(R u113 Z2538 113),Z7038,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3415,(R Z7737 u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4943 u76 76) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5776 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2776,(R Z7159 u110 110),Z2776,Z2776⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1083,(R Z5138 u36 36),Z1083,Z1083⟩,⟨(R u40 Z2046 40),(R Z6339 u116 116),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3062 127),Z7341,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u70 Z282 70),Z4368,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1322,(R (R Z5276 u36 36) u84 84),Z1322,Z1322⟩,⟨Z2318,(R Z6768 u94 94),Z2318,Z2318⟩,⟨(R u63 Z3239 63),(R Z7649 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4758 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1491,(R Z5598 u36 36),Z1491,Z1491⟩,⟨(R u113 Z2574 113),(R Z7064 u110 110),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3467,(R Z7766 u116 116),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z787 79),(R Z4993 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1797,Z5810,Z1797,Z1797⟩,⟨(R u63 Z2814 63),Z7183,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3735⟩⟩,⟨⟨⟨Z88,(R Z4126 u86 86),Z88,Z88⟩,⟨(R u88 Z1218 88),Z5162,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u42 Z2137 42),Z6563,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3107,(R Z7395 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z331 79),Z4492,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,(R Z5311 u84 84),Z1364,Z1364⟩,⟨(R u42 Z2367 42),(R Z6826 u116 116),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3266 63),(R Z7686 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4865 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1512,Z5679,Z1512,Z1512⟩,⟨(R Z2645 u116 116),Z7108,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3540,Z7811,Z3540,Z3540⟩⟩,⟨⟨Z877,(R Z5021 u76 76),Z877,Z877⟩,⟨(R (R Z1867 u104 104) u116 116),Z5861,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u40 Z2876 40),Z7233,(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3795⟩⟩,⟨⟨⟨Z141,(R Z4206 u84 84),Z141,Z141⟩,⟨Z1264,(R (R Z5200 u84 84) u86 86),Z1264,Z1264⟩,⟨(R u42 Z2153 42),Z6671,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3153 127),Z7462,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4556 u36 36),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1398,(R Z5371 u86 86),Z1398,Z1398⟩,⟨(R u49 Z2518 49),Z6850,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R (R Z7709 u94 94) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z694,(R Z4920 u76 76),Z694,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5730,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),(R Z7126 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3615,(R Z7851 u110 110),Z3615,Z3615⟩⟩,⟨⟨Z941,(R Z5059 u84 84),Z941,Z941⟩,⟨Z1919,(R Z6125 u94 94),Z1919,Z1919⟩,⟨(R u113 Z2955 113),Z7252,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R Z5105 u36 36),Z1025,Z1025⟩,⟨Z1977,Z6255,Z1977,Z1977⟩,⟨(R Z3015 u106 106),(R Z7290 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4312 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1301,(R (R Z5258 u36 36) u84 84),Z1301,Z1301⟩,⟨(R u42 Z2246 42),Z6748,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3214,Z7632,Z3214,Z3214⟩⟩,⟨⟨Z491,Z4692,Z491,Z491⟩,⟨Z1433,(R Z5549 u36 36),Z1433,Z1433⟩,⟨(R u49 Z2542 49),Z7043,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,(R Z7744 u110 110),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z748 79),(R Z4968 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1750,(R Z5781 u36 36),Z1750,Z1750⟩,⟨Z2781,Z7166,Z2781,Z2781⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4060 u76 76) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1151 u24 24),Z5145,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),Z6446,(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨Z3082,(R Z7351 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u70 Z291 70),Z4418,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1329,(R Z5283 u84 84),Z1329,Z1329⟩,⟨(R (R Z2343 u110 110) u111 111),Z6778,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u127 Z3248 127),Z7658,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z567,(R Z4770 u84 84),Z567,Z567⟩,⟨(R Z1496 u94 94),(R Z5611 u36 36),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2593 u116 116),(R Z7071 u94 94),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3495,Z7775,Z3495,Z3495⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z5004 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1809,Z5823,Z1809,Z1809⟩,⟨(R u127 Z2837 127),Z7190,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4138,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5167,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u42 Z2141 42),(R Z6587 u110 110),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3116,Z7424,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z341 79),Z4510,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,(R Z5337 u86 86),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6831 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7691 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4903,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R Z5711 u36 36),Z1516,Z1516⟩,⟨(R Z2668 u36 36),Z7113,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3559,(R Z7816 u116 116),Z3559,Z3559⟩⟩,⟨⟨Z889,(R Z5027 u76 76),Z889,Z889⟩,⟨Z1873,(R Z5911 u94 94),Z1873,Z1873⟩,⟨(R (R Z2906 u104 104) u116 116),Z7237,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3811⟩⟩,⟨⟨⟨Z158,(R Z4242 u84 84),Z158,Z158⟩,⟨Z1282,(R (R Z5207 u84 84) u86 86),Z1282,Z1282⟩,⟨Z2204,Z6687,Z2204,Z2204⟩,⟨(R u127 Z3164 127),(R Z7484 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4580 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,(R (R Z5379 u36 36) u86 86),Z1402,Z1402⟩,⟨(R u113 Z2526 113),Z6862,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R (R Z7720 u94 94) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4926 u76 76) u84 84),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1629,(R Z5753 u36 36),Z1629,Z1629⟩,⟨(R u113 Z2739 113),Z7132,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3620⟩,⟨⟨(R Z964 u84 84),(R Z5067 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1924,Z6151,Z1924,Z1924⟩,⟨(R u42 Z2968 42),Z7256,(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z972,(R Z5074 u86 86),Z972,Z972⟩,⟨Z1930,Z6166,Z1930,Z1930⟩,⟨(R u42 Z2981 42),(R Z7269 u116 116),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R Z167 u36 36),(R Z4262 u86 86),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1289,(R Z5232 u84 84),Z1289,Z1289⟩,⟨Z2219,(R Z6707 u116 116),Z2219,Z2219⟩,⟨Z3194,(R Z7578 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),Z4600,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,(R Z5406 u86 86),Z1407,Z1407⟩,⟨(R u113 Z2531 113),Z6873,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R (R (R Z7727 u94 94) u110 110) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4934 u76 76) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1655 u94 94),(R Z5760 u36 36),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2757,Z7137,Z2757,Z2757⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3980,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1063,Z5114,Z1063,Z1063⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z6283 u116 116),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u63 Z3037 63),Z7305,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4328,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1306,(R Z5266 u84 84),Z1306,Z1306⟩,⟨(R u112 Z2285 112),(R Z6760 u110 110),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R (R Z3228 u94 94) u110 110),(R (R Z7639 u94 94) u110 110),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4728,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5563,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2547 49),Z7051,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,Z7758,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z759 15),(R Z4978 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1763 u106 106),Z5793,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2800,(R Z7171 u116 116),Z2800,Z2800⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4088 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1159 88),(R Z5152 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2121,(R Z6531 u94 94),Z2121,Z2121⟩,⟨Z3093,(R Z7359 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z4450,(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨(R Z1337 u94 94),(R Z5298 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u42 Z2354 42),Z6817,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3254 127),Z7676,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z587,(R Z4790 u86 86),Z587,Z587⟩,⟨Z1504,(R Z5653 u36 36),Z1504,Z1504⟩,⟨(R u49 Z2598 49),Z7095,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R Z7795 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5012 u36 36) u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1817,Z5831,Z1817,Z1817⟩,⟨(R u127 Z2849 127),(R Z7216 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4172,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1247,Z5182,Z1247,Z1247⟩,⟨(R u42 Z2146 42),(R Z6615 u110 110),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3123 u116 116),(R (R Z7440 u94 94) u110 110),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z353,Z4524,Z353,Z353⟩,⟨Z1387,(R (R Z5353 u36 36) u86 86),Z1387,Z1387⟩,⟨(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R Z6838 u94 94),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112),(R u112 (R (R (R Z2504 u104 104) u110 110) u111 111) 112)⟩,⟨(R u127 Z3295 127),(R Z7696 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4910 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5717,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,(R Z7118 u94 94),Z2700,Z2700⟩,⟨Z3575,(R Z7839 u110 110),Z3575,Z3575⟩⟩,⟨⟨Z917,(R Z5034 u76 76),Z917,Z917⟩,⟨Z1897,Z5995,Z1897,Z1897⟩,⟨(R u49 Z2932 49),(R Z7243 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z979,(R Z5080 u86 86),Z979,Z979⟩,⟨(R u40 Z1938 40),Z6199,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2995,(R Z7280 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4274 u36 36) u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1294,(R Z5244 u84 84),Z1294,Z1294⟩,⟨(R Z2236 u111 111),(R Z6737 u94 94),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3198,(R Z7593 u110 110),Z3198,Z3198⟩⟩,⟨⟨Z455,Z4620,Z455,Z455⟩,⟨Z1411,(R Z5470 u36 36),Z1411,Z1411⟩,⟨(R u113 Z2535 113),(R Z6881 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,(R (R Z7731 u94 94) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4940 u76 76) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5766 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2773,Z7150,Z2773,Z2773⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4012 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1074 u86 86),Z5132,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u40 Z2033 40),Z6327,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3051 127),Z7333,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4358,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1316,(R (R Z5272 u36 36) u84 84),Z1316,Z1316⟩,⟨Z2303,Z6764,Z2303,Z2303⟩,⟨(R u63 Z3235 63),Z7644,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4743 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1454,Z5579,Z1454,Z1454⟩,⟨(R u49 Z2551 49),(R Z7057 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,(R (R Z7763 u110 110) u116 116),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z764 15),(R Z4986 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1788 u36 36),Z5804,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2804 u86 86),(R Z7177 u94 94),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4120 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1181,Z5157,Z1181,Z1181⟩,⟨(R Z2133 u106 106),Z6551,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3097,Z7387,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z309 15),Z4472,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R Z5304 u84 84),Z1341,Z1341⟩,⟨Z2358,Z6821,Z2358,Z2358⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7683 u110 110),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z591,Z4824,Z591,Z591⟩,⟨Z1509,Z5662,Z1509,Z1509⟩,⟨(R u113 Z2634 113),(R Z7104 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,(R Z7805 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z864,(R (R Z5018 u36 36) u76 76),Z864,Z864⟩,⟨Z1859,Z5855,Z1859,Z1859⟩,⟨Z2860,Z7228,Z2860,Z2860⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4190 u84 84) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1259,(R (R Z5197 u84 84) u86 86),Z1259,Z1259⟩,⟨(R u42 Z2150 42),(R Z6659 u110 110),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3140 63),(R Z7449 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4544,(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1392,(R (R Z5363 u36 36) u86 86),Z1392,Z1392⟩,⟨(R u49 Z2514 49),(R Z6844 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3299 127),(R Z7704 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z671,(R Z4915 u76 76),Z671,Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5724,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2707 49),(R Z7123 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,(R Z7847 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z938,(R Z5046 u76 76),Z938,Z938⟩,⟨Z1911,Z6023,Z1911,Z1911⟩,⟨(R u113 Z2947 113),(R Z7247 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z986,(R Z5087 u86 86),Z986,Z986⟩,⟨(R u70 Z1960 70),(R Z6223 u116 116),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R Z3012 u106 106),(R (R Z7287 u110 110) u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z194,(R Z4302 u86 86),Z194,Z194⟩,⟨Z1298,(R Z5255 u84 84),Z1298,Z1298⟩,⟨(R Z2241 u111 111),(R Z6744 u110 110),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3202,Z7626,Z3202,Z3202⟩⟩,⟨⟨(R u42 Z475 42),Z4676,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1421,Z5540,Z1421,Z1421⟩,⟨(R u113 Z2539 113),Z7040,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3418,Z7740,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4949 u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5777 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2777,(R Z7160 u116 116),Z2777,Z2777⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1085,Z5139,Z1085,Z1085⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),Z6343,(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨(R u127 Z3063 127),Z7342,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u70 Z284 70),Z4374,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1323,(R Z5277 u84 84),Z1323,Z1323⟩,⟨Z2319,Z6774,Z2319,Z2319⟩,⟨(R u63 Z3241 63),Z7650,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4759,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,Z5599,Z1493,Z1493⟩,⟨(R u113 Z2575 113),(R Z7065 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,(R Z7767 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z5001 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1798,Z5814,Z1798,Z1798⟩,⟨(R u63 Z2815 63),(R Z7185 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4130,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1228 88),Z5163,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u42 Z2138 42),Z6567,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3109,(R Z7396 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z334 79),Z4496,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,(R Z5312 u84 84),Z1366,Z1366⟩,⟨Z2368,Z6827,Z2368,Z2368⟩,⟨(R u63 Z3268 63),Z7687,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4866 u36 36),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1513,Z5693,Z1513,Z1513⟩,⟨Z2652,Z7109,Z2652,Z2652⟩,⟨Z3543,(R (R Z7812 u110 110) u116 116),Z3543,Z3543⟩⟩,⟨⟨Z886,(R Z5023 u76 76),Z886,Z886⟩,⟨(R (R Z1869 u104 104) u116 116),Z5862,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2881 u24 24),(R Z7234 u110 110),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3799⟩⟩,⟨⟨⟨Z146,(R (R Z4216 u36 36) u84 84),Z146,Z146⟩,⟨Z1265,(R (R Z5202 u84 84) u86 86),Z1265,Z1265⟩,⟨(R u42 Z2154 42),(R Z6675 u110 110),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3154 127),(R Z7476 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,(R Z4560 u36 36),Z406,Z406⟩,⟨Z1399,(R Z5372 u86 86),Z1399,Z1399⟩,⟨(R u49 Z2519 49),Z6851,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3320,(R Z7710 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z695 u6 6),(R (R (R Z4921 u76 76) u84 84) u86 86),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1606,Z5738,Z1606,Z1606⟩,⟨(R u113 Z2732 113),(R Z7127 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3616,(R Z7852 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z960,(R Z5062 u84 84),Z960,Z960⟩,⟨Z1920,(R Z6126 u94 94),Z1920,Z1920⟩,⟨(R u113 Z2956 113),(R Z7253 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3883,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1031,Z5109,Z1031,Z1031⟩,⟨(R u40 Z1978 40),Z6259,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z3016 u106 106),(R Z7291 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R Z218 u6 6),Z4314,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1302,(R Z5259 u84 84),Z1302,Z1302⟩,⟨Z2252,Z6749,Z2252,Z2252⟩,⟨(R Z3224 u110 110),(R Z7633 u94 94),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z502,Z4700,Z502,Z502⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5550 u36 36),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2543 49),Z7045,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3437,Z7747,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4969 u36 36) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1759 u106 106),(R Z5782 u36 36),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2782,(R (R Z7167 u110 110) u116 116),Z2782,Z2782⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4062 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1153 u24 24),Z5147,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),(R Z6495 u94 94),(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,⟨Z3085,(R Z7352 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z4422,(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1330,(R Z5284 u84 84),Z1330,Z1330⟩,⟨(R (R Z2344 u110 110) u111 111),Z6781,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u127 Z3249 127),Z7662,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z576,(R (R Z4774 u36 36) u84 84),Z576,Z576⟩,⟨(R Z1497 u94 94),(R Z5614 u36 36),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2594,Z7072,Z2594,Z2594⟩,⟨Z3496,(R Z7784 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5007 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1812,Z5826,Z1812,Z1812⟩,⟨(R u127 Z2840 127),Z7196,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5170,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u42 Z2142 42),Z6595,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R Z3118 u116 116),Z7425,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z343 79),Z4512,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,(R Z5338 u86 86),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6833 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7692 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4904 u76 76) u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1517,(R Z5712 u36 36),Z1517,Z1517⟩,⟨(R Z2670 u36 36),(R Z7114 u110 110),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3560,Z7817,Z3560,Z3560⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5028 u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1892,Z5915,Z1892,Z1892⟩,⟨Z2912,(R Z7238 u94 94),Z2912,Z2912⟩,Z3813⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4246 u84 84),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1285,(R Z5220 u84 84),Z1285,Z1285⟩,⟨Z2209,(R (R Z6691 u110 110) u116 116),Z2209,Z2209⟩,⟨(R u127 Z3166 127),(R Z7485 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4584 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R (R Z5380 u36 36) u86 86),Z1403,Z1403⟩,⟨(R u113 Z2527 113),Z6869,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,(R Z7721 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u70 Z708 70),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R Z1630 u24 24),(R Z5755 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2743 113),(R Z7133 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3632⟩,⟨⟨(R Z965 u84 84),(R Z5070 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1925 40),(R Z6154 u110 110),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2969,Z7259,Z2969,Z2969⟩,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R Z5075 u86 86),Z973,Z973⟩,⟨Z1932,Z6167,Z1932,Z1932⟩,⟨(R u42 Z2984 42),Z7270,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z174,(R Z4266 u86 86),Z174,Z174⟩,⟨Z1290,(R Z5233 u84 84),Z1290,Z1290⟩,⟨Z2223,Z6711,Z2223,Z2223⟩,⟨Z3195,(R (R Z7585 u94 94) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z449 65),Z4604,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1408,(R Z5409 u86 86),Z1408,Z1408⟩,⟨(R u113 Z2532 113),(R Z6875 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3359,(R (R Z7728 u94 94) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4935 u76 76) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5762 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2767,Z7143,Z2767,Z2767⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3984 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1070 u86 86),Z5121,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6311,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3045 127),(R Z7321 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4332 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1307,(R Z5267 u84 84),Z1307,Z1307⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6761 u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R (R Z3229 u94 94) u110 110),(R (R Z7640 u94 94) u116 116),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R Z510 u106 106),Z4732,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1447,Z5564,Z1447,Z1447⟩,⟨(R u49 Z2548 49),Z7052,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3458,(R Z7759 u110 110),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),(R Z4980 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,Z5794,Z1765,Z1765⟩,⟨(R Z2801 u86 86),Z7172,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3696⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4098 u76 76),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 Z1161 88),(R Z5154 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2122,Z6535,Z2122,Z2122⟩,⟨Z3094,Z7361,Z3094,Z3094⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z4458,(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1338,(R Z5300 u84 84),Z1338,Z1338⟩,⟨(R u42 Z2355 42),(R Z6818 u94 94),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3256 127),Z7677,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z588,(R Z4796 u86 86),Z588,Z588⟩,⟨Z1505,Z5654,Z1505,Z1505⟩,⟨(R u49 Z2610 49),(R Z7096 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3508,Z7796,Z3508,Z3508⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5013 u36 36) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1846,Z5835,Z1846,Z1846⟩,⟨(R u127 Z2850 127),(R Z7224 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4178,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1248,(R (R Z5194 u84 84) u86 86),Z1248,Z1248⟩,⟨(R u42 Z2147 42),(R Z6619 u116 116),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3124,(R (R Z7441 u94 94) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u40 Z360 40),Z4530,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1388,(R Z5354 u86 86),Z1388,Z1388⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6840,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7699 u94 94),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4911 u36 36) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5719,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2701 49),(R Z7119 u94 94),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3578,(R Z7840 u116 116),Z3578,Z3578⟩⟩,⟨⟨Z922,(R Z5042 u76 76),Z922,Z922⟩,⟨Z1899,Z5999,Z1899,Z1899⟩,⟨(R u113 Z2940 113),(R (R Z7244 u94 94) u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z980,(R Z5082 u86 86),Z980,Z980⟩,⟨Z1941,Z6203,Z1941,Z1941⟩,⟨Z3004,Z7281,Z3004,Z3004⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4276 u36 36) u86 86),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1295,(R Z5245 u84 84),Z1295,Z1295⟩,⟨(R Z2237 u111 111),Z6738,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3199,Z7596,Z3199,Z3199⟩⟩,⟨⟨Z459,Z4632,Z459,Z459⟩,⟨Z1412,Z5530,Z1412,Z1412⟩,⟨(R u113 Z2536 113),Z6883,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3412,(R Z7732 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4941 u76 76) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5767 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2774,Z7151,Z2774,Z2774⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4016,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,Z5135,Z1075,Z1075⟩,⟨(R u40 Z2034 40),Z6331,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3057 127),Z7338,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u70 Z275 70),Z4362,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1317,(R (R Z5274 u36 36) u84 84),Z1317,Z1317⟩,⟨Z2304,Z6766,Z2304,Z2304⟩,⟨(R u63 Z3237 63),Z7646,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4748 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,Z5584,Z1471,Z1471⟩,⟨(R u113 Z2572 113),Z7058,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3464,(R Z7764 u110 110),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z766 15),(R Z4989 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),Z5805,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2805 u86 86),Z7178,(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4122 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1216 88),Z5159,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2134 u106 106),(R Z6555 u110 110),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3100,(R Z7389 u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z320 15),(R Z4476 u36 36),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,(R Z5305 u84 84),Z1343,Z1343⟩,⟨(R u42 Z2365 42),Z6824,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3264,(R Z7684 u110 110),Z3264,Z3264⟩⟩,⟨⟨Z618,(R Z4849 u36 36),Z618,Z618⟩,⟨Z1510,(R Z5669 u36 36),Z1510,Z1510⟩,⟨(R u113 Z2635 113),Z7106,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,Z7806,Z3536,Z3536⟩⟩,⟨⟨Z875,(R (R Z5019 u36 36) u76 76),Z875,Z875⟩,⟨(R (R Z1865 u104 104) u116 116),Z5856,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2870,Z7229,Z2870,Z2870⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4194 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1260,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1260,Z1260⟩,⟨(R u42 Z2151 42),Z6667,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3151 127),Z7452,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z4548,(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1393,(R Z5364 u86 86),Z1393,Z1393⟩,⟨(R u49 Z2515 49),Z6846,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7706 u94 94),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z690,(R Z4918 u76 76),Z690,Z690⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5726,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),(R (R Z7124 u94 94) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R (R Z7849 u110 110) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z939,(R Z5054 u76 76),Z939,Z939⟩,⟨Z1912,Z6027,Z1912,Z1912⟩,⟨(R u113 Z2952 113),Z7249,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z990,Z5093,Z990,Z990⟩,⟨(R u70 Z1969 70),Z6227,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z3013,(R Z7288 u110 110),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z206 1),(R Z4306 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1299,(R Z5256 u84 84),Z1299,Z1299⟩,⟨Z2242,Z6746,Z2242,Z2242⟩,⟨Z3203,(R Z7629 u110 110),Z3203,Z3203⟩⟩,⟨⟨(R u42 Z478 42),Z4684,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1424,Z5541,Z1424,Z1424⟩,⟨(R u113 Z2540 113),Z7041,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3432,Z7742,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4950 u76 76) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,(R Z5778 u36 36),Z1712,Z1712⟩,⟨Z2778,Z7162,Z2778,Z2778⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4052 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1094,Z5140,Z1094,Z1094⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),Z6411,(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨Z3071,(R Z7343 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u70 Z286 70),(R Z4384 u36 36),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1324,(R Z5279 u84 84),Z1324,Z1324⟩,⟨Z2339,(R Z6776 u116 116),Z2339,Z2339⟩,⟨(R u63 Z3242 63),Z7651,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4762,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u94 94),Z5603,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2576 113),Z7067,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3489,Z7768,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5002 u36 36) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1799,Z5815,Z1799,Z1799⟩,⟨(R u63 Z2826 63),Z7186,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4132,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5164,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u42 Z2139 42),Z6571,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨Z3110,Z7422,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z335 79),Z4502,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,(R Z5329 u86 86),Z1369,Z1369⟩,⟨(R Z2372 u48 48),(R Z6829 u94 94),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3269 63),(R Z7688 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4892,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,(R Z5708 u36 36),Z1514,Z1514⟩,⟨Z2656,Z7110,Z2656,Z2656⟩,⟨Z3553,(R Z7813 u110 110),Z3553,Z3553⟩⟩,⟨⟨Z887,(R Z5024 u76 76),Z887,Z887⟩,⟨(R (R Z1870 u104 104) u116 116),Z5872,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u88 Z2889 88),(R Z7235 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3800⟩⟩,⟨⟨⟨Z147,(R Z4220 u84 84),Z147,Z147⟩,⟨Z1267,(R (R Z5205 u84 84) u86 86),Z1267,Z1267⟩,⟨(R u42 Z2155 42),(R Z6679 u116 116),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3162 127),Z7477,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4568 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1400,(R (R Z5373 u36 36) u86 86),Z1400,Z1400⟩,⟨(R u49 Z2524 49),Z6855,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3324,(R Z7711 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R Z696 u6 6),(R (R Z4923 u76 76) u84 84),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R Z1627 u24 24),Z5742,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2733 113),Z7129,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3618⟩,⟨⟨Z961,(R (R Z5063 u36 36) u84 84),Z961,Z961⟩,⟨Z1922,Z6131,Z1922,Z1922⟩,⟨(R u113 Z2958 113),(R Z7254 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z5110,Z1032,Z1032⟩,⟨Z2015,Z6271,Z2015,Z2015⟩,⟨(R Z3017 u106 106),Z7292,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4318,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1303,(R Z5260 u84 84),Z1303,Z1303⟩,⟨(R u42 Z2258 42),Z6752,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3225 u94 94),(R Z7634 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z506 u76 76),Z4708,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1443 u76 76),Z5553,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u49 Z2544 49),Z7047,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3451,Z7754,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z751 79),(R Z4970 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1760 u106 106),(R Z5786 u36 36),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2790,(R Z7168 u110 110),Z2790,Z2790⟩,Z3690⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4080 u76 76),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1154 u24 24),(R Z5148 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2083,(R Z6503 u94 94),Z2083,Z2083⟩,⟨Z3086,Z7354,Z3086,Z3086⟩⟩,⟨⟨(R u70 Z295 70),Z4428,(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1334,(R Z5286 u84 84),Z1334,Z1334⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6782 u94 94),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u127 Z3250 127),Z7665,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z579,(R Z4781 u84 84),Z579,Z579⟩,⟨Z1499,(R Z5615 u36 36),Z1499,Z1499⟩,⟨(R u49 Z2595 49),(R Z7078 u110 110),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,Z7785,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5009 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1813,Z5827,Z1813,Z1813⟩,⟨(R u127 Z2841 127),(R Z7198 u110 110),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4148,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5178,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u42 Z2143 42),Z6599,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z3119 u116 116),(R Z7430 u110 110),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4514 u36 36),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,(R Z5339 u86 86),Z1376,Z1376⟩,⟨(R u112 Z2499 112),(R (R Z6835 u94 94) u110 110),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u127 Z3292 127),(R (R Z7693 u94 94) u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4905 u76 76) u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1518,(R Z5714 u36 36),Z1518,Z1518⟩,⟨(R Z2671 u36 36),(R Z7115 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3561,Z7836,Z3561,Z3561⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5030 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1893,Z5931,Z1893,Z1893⟩,⟨(R u49 Z2921 49),(R Z7239 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3814⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4250 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1286,(R Z5224 u84 84),Z1286,Z1286⟩,⟨Z2212,(R Z6695 u110 110),Z2212,Z2212⟩,⟨Z3175,(R Z7487 u116 116),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),(R Z4586 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R (R Z5381 u36 36) u86 86),Z1404,Z1404⟩,⟨(R u113 Z2528 113),(R Z6870 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,(R Z7722 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R (R Z4928 u76 76) u84 84),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1631 u24 24),(R Z5756 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2744 113),(R Z7134 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3633⟩,⟨⟨(R Z966 u84 84),(R Z5071 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1926 40),(R Z6155 u110 110),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u42 Z2971 42),Z7264,(R u42 Z2971 42),(R u42 Z2971 42)⟩,Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25480 ok25480)
