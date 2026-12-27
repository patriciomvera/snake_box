import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s35220 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 7748461254658811691028) (lf 57349)) (node (lf 4362346525) (lf 810743593928343576) (lf 4362346525) (lf 4362346525)) (node (lf 1477237857281687560) (lf 7896071253637961613364) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 139104396091627) (lf 122610043469874) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10403029131) (lf 3391821) (lf 9002839863767970807850) (lf 10403029131)) (node (lf 11142112669538808283150) (lf 1117010363385823256) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089990970752647314) (lf 1080966172667281466) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2007157) (lf 1062964968028889170) (lf 2007157) (lf 2007157))) (node (node (lf 1812111379) (lf 3473789) (lf 9003074058645175894072) (lf 1812111379)) (node (lf 101717107957927) (lf 8855364982673246896156) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 1135026961187078234) (lf 68725718605853) (lf 68725718605853)) (node (lf 136904835801273) (lf 7748434226463977652232) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12550643867) (lf 810727104206766096) (lf 12550643867) (lf 12550643867)) (node (lf 33539064504349) (lf 109957605818412) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047274535) (lf 1062926485121916940) (lf 7047274535) (lf 7047274535)) (node (lf 2105567) (lf 8117369110137863028748) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 9002920916466635718676) (lf 1409359877)) (node (lf 1474692) (lf 981883680853491736) (lf 1474692) (lf 1474692)) (node (lf 1053962173398212802) (lf 1116991671688134708) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 1004423675531460664) (lf 16175194347) (lf 16175194347))) (node (node (lf 1946296333) (lf 3359067) (lf 9002839868166017318962) (lf 1946296333)) (node (lf 16107552912) (lf 900805692213264412) (lf 16107552912) (lf 16107552912)) (node (lf 119311441748167) (lf 1116998268757901376) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104664576181) (lf 1062977062656868447) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 29138736029715) (lf 864790088797028387) (lf 1062977062656868412) (lf 29138736029715)) (node (lf 3825655861) (lf 9298275991627431346204) (lf 3825655861) (lf 3825655861)) (node (lf 138553297944732) (lf 860285394489851912) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980598971) (lf 1098953083654209544) (lf 16980598971) (lf 16980598971))) (node (node (lf 51131384569869) (lf 864770298930003984) (lf 51131384569869) (lf 51131384569869)) (node (lf 95509714830349899919687724) (lf 119853210615852) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 66528037642343) (lf 945837291984273428) (lf 66528037642343) (lf 66528037642343)) (node (lf 8658034785) (lf 1044912086343712780) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4765048839) (lf 3440955) (lf 765703200144965670) (lf 4765048839)) (node (lf 7046750217) (lf 102260219002904) (lf 7046750217) (lf 7046750217)) (node (lf 12322920488879339913230) (lf 8855301946572114755638) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723048) (lf 129757338239036) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301739535) (lf 3309923) (lf 8707809056576439468082) (lf 5301739535)) (node (lf 1089973376620331187) (lf 7379508363183486566428) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 136354006221000) (lf 981894676372734024) (lf 136354006221000) (lf 136354006221000)) (node (lf 16712130791) (lf 8117197971152999383048) (lf 16712130791) (lf 16712130791))) (node (node (lf 98966046916740) (lf 1116971880478343184) (lf 8707854105766852788298) (lf 98966046916740)) (node (lf 8120705081) (lf 927840484519739436) (lf 8120705081) (lf 8120705081)) (node (lf 942181) (lf 1044909887320743944) (lf 942181) (lf 942181)) (node (lf 114852675792889672658419804) (lf 9003001974662858768392) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 990879889489084564) (lf 1080943082923098128) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806492703664705568800) (lf 837765193840148526) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1117024664621465828) (lf 105014501015590) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3227907) (lf 1062968268711362572) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 9002956955159259398182) (lf 40133852274697)) (node (lf 102266259726474) (lf 1117002666804314136) (lf 102266259726474) (lf 102266259726474)) (node (lf 1728595) (lf 9298276005921082507318) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 122610043666506) (lf 1990771) (lf 1990771))) (node (node (lf 1224996691971784716) (lf 3178869) (lf 8707755016679445807160) (lf 1224996691971784716)) (node (lf 101716973740181) (lf 8855274910680699322396) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407855771) (lf 9298239990318203011150) (lf 138003407855771) (lf 138003407855771)) (node (lf 13872528070710125199416) (lf 6272640657369000624136) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 31338296188949) (lf 900799095143497744) (lf 1099008065946943596) (lf 31338296188949)) (node (lf 94905178124558541550665754) (lf 900822184887795756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315726437) (lf 1004403881369075724) (lf 7315726437) (lf 7315726437)) (node (lf 1153060609606910172) (lf 6272640659568023879692) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1319055) (lf 1116978477548142616) (lf 1319055) (lf 1319055)) (node (lf 12027736550504451858438) (lf 1080959575597514798) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 16040943787) (lf 909820589593149482) (lf 16040943787) (lf 16040943787)) (node (lf 3293461) (lf 9002758786880050085908) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 909808493555843092) (lf 155659)) (node (lf 6509830169) (lf 95663149137944) (lf 6509830169) (lf 6509830169)) (node (lf 128107668906183) (lf 9150449850652492824628) (lf 128107668906183) (lf 128107668906183)) (node (lf 131957302051044) (lf 1044957721042681906) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624270987) (lf 3490127) (lf 8560181056392919564330) (lf 13624270987)) (node (lf 11745452199) (lf 1135026961187029016) (lf 11745452199) (lf 11745452199)) (node (lf 7852433491) (lf 9298239979323086733370) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867093) (lf 127557845188703) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 82814444134824463330082835) (lf 3383707) (lf 1044946171204288572) (lf 82814444134824463330082835)) (node (lf 135802102669479) (lf 85768350105628) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 1135043453861691488) (lf 8389402717) (lf 8389402717)) (node (lf 9187586568371679461560) (lf 828737102253850632) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12550627467) (lf 7084369458605781860368) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 113255335444524) (lf 68723570860061) (lf 68723570860061)) (node (lf 6912794663) (lf 1099000914021089292) (lf 6912794663) (lf 6912794663)) (node (lf 2056415) (lf 828739301277106188) (lf 2056415) (lf 2056415)))) (node (node (node (lf 172037) (lf 3227955) (lf 8707809040083765051412) (lf 172037)) (node (lf 15302295684) (lf 1135006070465789976) (lf 15302295684) (lf 15302295684)) (node (lf 8634058124478159274122) (lf 1080962874132398132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 122608834625596) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720907) (lf 3539291) (lf 1044932977064640562) (lf 86321394720907)) (node (lf 32439284441139) (lf 85768349777948) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441649815) (lf 9298140903429819285568) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104664461493) (lf 1099008059235991647) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46732801155093) (lf 702640708586242064) (lf 1044953874094161990) (lf 46732801155093)) (node (lf 35737953558553) (lf 900815587817930796) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 74771019038728) (lf 778331) (lf 778331)) (node (lf 16846250171) (lf 9002902895471056437256) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280076) (lf 900799095949033488) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 136347495694380) (lf 516155) (lf 516155)) (node (lf 8121032805) (lf 990873288258060308) (lf 8121032805) (lf 8121032805)) (node (lf 8657838145) (lf 8560181039900245147660) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355786375) (lf 3309885) (lf 7453286337776762372134) (lf 13355786375)) (node (lf 1333122668064718856) (lf 1135009369000722456) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 16040714439) (lf 8855364996966898057270) (lf 16040714439) (lf 16040714439)) (node (lf 16175194345) (lf 1004413780866187334) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956875) (lf 3244397) (lf 1098997068280528946) (lf 9731956875)) (node (lf 1482805) (lf 9150395794262824747036) (lf 1482805) (lf 1482805)) (node (lf 51133398278219) (lf 1135017065582428232) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577880247) (lf 6124985639985762959368) (lf 16577880247) (lf 16577880247))) (node (node (lf 5838675991) (lf 6715317483540607893520) (lf 990910679370924114) (lf 5838675991)) (node (lf 136901614297269) (lf 1116991671687872556) (lf 136901614297269) (lf 136901614297269)) (node (lf 942187) (lf 1098953083654234120) (lf 942187) (lf 942187)) (node (lf 114852565098911132447113276) (lf 6124985642184786214924) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 270363) (lf 9298239956233342550032) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 864786791604420654) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117024664621449416) (lf 1004418176765280294) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3318163) (lf 9003001976861882023948) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79174032212100) (lf 3162439) (lf 8560280133385698639910) (lf 79174032212100)) (node (lf 1053944579064422538) (lf 113256140750872) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 63227623530515) (lf 864793389479493690) (lf 63227623530515) (lf 63227623530515)) (node (lf 8255332403) (lf 1044946177043005514) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956877) (lf 3252619) (lf 8707773031077955321912) (lf 9731956877)) (node (lf 134702322573461) (lf 7600923335263932383260) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029675162) (lf 1080983764853276756) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456473) (lf 8707610875103090622472) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10330428900450345598996) (lf 79171280011280) (lf 9003074085033454960744) (lf 10330428900450345598996)) (node (lf 138001260109995) (lf 1080966172666970156) (lf 138001260109995) (lf 138001260109995)) (node (lf 893029) (lf 1004411577950584844) (lf 893029) (lf 893029)) (node (lf 1056887) (lf 972868788372684812) (lf 1056887) (lf 1056887))) (node (node (lf 1269903) (lf 100059182366744) (lf 1269903) (lf 1269903)) (node (lf 127008023060679) (lf 7084369478396991160372) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234301610) (lf 1062972119015325738) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424537) (lf 8117333085738890510356) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3375405) (lf 1044916484390223892) (lf 1204357)) (node (lf 10805813393) (lf 1135002771930857496) (lf 10805813393) (lf 10805813393)) (node (lf 15638012041) (lf 9150485879449511854132) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 1062972119552196658) (lf 1957999) (lf 1957999))) (node (node (lf 7453250302387237781643) (lf 3277139) (lf 1044953872215113770) (lf 7453250302387237781643)) (node (lf 16040452263) (lf 1117024657037197336) (lf 16040452263) (lf 16040452263)) (node (lf 6241820693) (lf 8855337980866691924032) (lf 6241820693) (lf 6241820693)) (node (lf 112434676557187077582389332) (lf 129757339123820) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14161191059) (lf 3539327) (lf 1062964968028782652) (lf 14161191059)) (node (lf 135801968320663) (lf 963856088607408156) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241820701) (lf 14967046207) (lf 6241820701) (lf 6241820701)) (node (lf 8389615707) (lf 8707691939896383438856) (lf 8389615707) (lf 8389615707))) (node (node (lf 1286173) (lf 9150404794865009737744) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 117653516222508) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257831) (lf 1004396185324437524) (lf 15638257831) (lf 15638257831)) (node (lf 2023615) (lf 8117396131735627300876) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10000375941) (lf 3375413) (lf 1062968269248233492) (lf 10000375941)) (node (lf 127005875364007) (lf 100061195714584) (lf 127005875364007) (lf 127005875364007)) (node (lf 7315628107) (lf 9298239976024551850036) (lf 7315628107) (lf 7315628107)) (node (lf 16040714415) (lf 14497079356) (lf 16040714415) (lf 16040714415))) (node (node (lf 79174300680324) (lf 3440993) (lf 8560181060790966075442) (lf 79174300680324)) (node (lf 92487031301390908245950482) (lf 6641611578635998052380) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8191327264458147414166) (lf 9150666030031676768320) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135041812513980596) (lf 6272523563778688778248) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 83418980840614172431630340) (lf 837748699420622864) (lf 8707908146763358076998) (lf 83418980840614172431630340)) (node (lf 66524279136281) (lf 95663954444332) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 909801897895477256) (lf 1827031) (lf 1827031)) (node (lf 68727732084845) (lf 9002920909869565952008) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121506572230805) (lf 9298059812248247402512) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564859) (lf 1135043453861691436) (lf 1564859) (lf 1564859)) (node (lf 8121032777) (lf 1062930883168428052) (lf 8121032777) (lf 8121032777)) (node (lf 17249018097) (lf 8560199054298754662412) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 13355901063) (lf 3408193) (lf 972878685722312742) (lf 13355901063)) (node (lf 90067113590792198824411146) (lf 963875879145439256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893181585) (lf 1116992771199762486) (lf 13893181585) (lf 13893181585)) (node (lf 16175177961) (lf 122610043633734) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745222795) (lf 3375473) (lf 9003074055346641010738) (lf 11745222795)) (node (lf 64325524299827) (lf 819740899725983772) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733439179) (lf 1117005965339295822) (lf 121510733439179) (lf 121510733439179)) (node (lf 9150697582724241866934) (lf 7305577260705321746440) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642899) (lf 702640713149677584) (lf 8707908153360427843666) (lf 14429642899)) (node (lf 1116998273120780468) (lf 900819985864507436) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1990885) (lf 666609717040283660) (lf 1990885) (lf 1990885)) (node (lf 139105067180253) (lf 666609714691473420) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221207) (lf 864776894657298456) (lf 221207) (lf 221207)) (node (lf 696393) (lf 927837186387722286) (lf 696393) (lf 696393)) (node (lf 7315742763) (lf 1044940128051331110) (lf 7315742763) (lf 7315742763)) (node (lf 3408145) (lf 6272640663966070390804) (lf 3408145) (lf 3408145)))) (node (node (node (lf 109960827576454) (lf 3342663) (lf 7305712387385840779306) (lf 109960827576454)) (node (lf 59927477723149) (lf 117653516222488) (lf 59927477723149) (lf 59927477723149)) (node (lf 12470512451469814947858) (lf 900822186498523194) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16846332147) (lf 1062972121162809418) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940489) (lf 3473785) (lf 9002956965054864048184) (lf 9731940489)) (node (lf 16443154581) (lf 9150449837458353291292) (lf 16443154581) (lf 16443154581)) (node (lf 53332555817045) (lf 136347495694420) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956283609) (lf 7748398197666958622728) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1269787) (lf 6641611572038928285712) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 105558753935404) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1908965) (lf 1004418175020449804) (lf 1908965) (lf 1908965)) (node (lf 1007727) (lf 6789167508031340363788) (lf 1007727) (lf 1007727))) (node (node (lf 1564823) (lf 113254932512792) (lf 1564823) (lf 1564823)) (node (lf 8486430125394151096454) (lf 7084387492795500675124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742765) (lf 105015306321970) (lf 7315742765) (lf 7315742765)) (node (lf 3391773) (lf 801722101559345172) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204363) (lf 3522861) (lf 8707754996888236507156) (lf 1204363)) (node (lf 319523) (lf 900818886352863256) (lf 319523) (lf 319523)) (node (lf 50033081278475) (lf 9150512901047276126260) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584210991) (lf 1004413779926663224) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946263563) (lf 3408215) (lf 8707908131370195288106) (lf 1946263563)) (node (lf 16174669969) (lf 810733698323677212) (lf 16174669969) (lf 16174669969)) (node (lf 1761367) (lf 9150512907644345892928) (lf 1761367) (lf 1761367)) (node (lf 112434676543674628493180980) (lf 1044957723861254236) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161240211) (lf 117653515821080) (lf 134154915053628) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1116978477548699676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16913244378) (lf 1004384089891045384) (lf 16913244378) (lf 16913244378)) (node (lf 8255135803) (lf 118756383096840) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537319477261) (lf 837748701165731856) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723570810925) (lf 136347495596076) (lf 68723570810925) (lf 68723570810925)) (node (lf 16577781927) (lf 122605479100436) (lf 16577781927) (lf 16577781927)) (node (lf 8658067569) (lf 891789696731414540) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1006706695) (lf 3506487) (lf 9003001981259928535060) (lf 1006706695)) (node (lf 126456052375686) (lf 1116992771199516696) (lf 126456052375686) (lf 126456052375686)) (node (lf 892941) (lf 7379562420672666271798) (lf 892941) (lf 892941)) (node (lf 13577380161132323242088) (lf 122610311200828) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 3539297) (lf 8560199075189475590194) (lf 1171471)) (node (lf 133602945179827) (lf 783712103512260636) (lf 133602945179827) (lf 133602945179827)) (node (lf 136903762043081) (lf 1080973869248577608) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147447) (lf 7305541231908302716936) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626117) (lf 963849490866044944) (lf 1044953874362597450) (lf 99516339626117)) (node (lf 3825639449) (lf 819754091852234796) (lf 3825639449) (lf 3825639449)) (node (lf 12987084341976450695200) (lf 118756383383560) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366109) (lf 1062968268442927112) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506840682637) (lf 1116971880478834704) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806208975238779568160) (lf 9297969756748374245422) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803301) (lf 860285396503117862) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162371) (lf 8117513225325939146764) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1677795335) (lf 3522881) (lf 1044926379994873894) (lf 1677795335)) (node (lf 90068884532267569981440010) (lf 1135012667535654936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13826064528) (lf 1116992771199860790) (lf 13826064528) (lf 13826064528)) (node (lf 17248952553) (lf 1062972120894373958) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187857) (lf 3482023) (lf 1044936275599523896) (lf 1187857)) (node (lf 64325255864341) (lf 7379535384781250838556) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733373595) (lf 1080977167783559246) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445950943288) (lf 8117233999950018412552) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 963870385950048390) (lf 810727101253910544) (lf 1062970472834891868) (lf 963870385950048390)) (node (lf 136352328261812) (lf 1080963973643681836) (lf 136352328261812) (lf 136352328261812)) (node (lf 1990891) (lf 765688908842614796) (lf 1990891) (lf 1990891)) (node (lf 139104664527069) (lf 8117234002149041668108) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778255) (lf 963856087935844376) (lf 778255) (lf 778255)) (node (lf 56630687899719) (lf 95663954755630) (lf 56630687899719) (lf 56630687899719)) (node (lf 16846266603) (lf 1098983323579875366) (lf 16846266603) (lf 16846266603)) (node (lf 3522833) (lf 972868788909555732) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2885804043) (lf 3244363) (lf 828755793951522858) (lf 2885804043)) (node (lf 11068532865973856059404) (lf 136347495596056) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 120410953375891) (lf 8855364999165921312826) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 122610043732050) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715081) (lf 3219847) (lf 1098997068683182136) (lf 10805715081)) (node (lf 93694038668630720082395158) (lf 9150485866255372320796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605909) (lf 1135043453861691476) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905641107641) (lf 8707628889501600137224) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 6107127819) (lf 7084360451406527102992) (lf 6107127819) (lf 6107127819)) (node (lf 35738222026797) (lf 1080969471201902636) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892455) (lf 990868890211549196) (lf 1892455) (lf 1892455)) (node (lf 115457138689183988937637950) (lf 6789203536828359393292) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8191210140627507527822) (lf 6442811416) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7047028807) (lf 9150422829054728552500) (lf 7047028807) (lf 7047028807)) (node (lf 7584194605) (lf 909824987639660594) (lf 7584194605) (lf 7584194605)) (node (lf 3522845) (lf 8707664924895688933396) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3375401) (lf 8117396136133673811988) (lf 90117)) (node (lf 6509830173) (lf 819750793317302296) (lf 6509830173) (lf 6509830173)) (node (lf 14564270279) (lf 8043645206227906461748) (lf 14564270279) (lf 14564270279)) (node (lf 139104396091621) (lf 990889780932476978) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476770955) (lf 3359055) (lf 118758664798250) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 1135024762163740696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929206034056095482002) (lf 1116994970223116346) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867123) (lf 1062972121699680338) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 3506557) (lf 1044943972181000252) (lf 3422724115)) (node (lf 101717107957911) (lf 9298086840443081441308) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321749) (lf 9298276025712291807322) (lf 6510321749) (lf 6510321749)) (node (lf 9445854497302812360920) (lf 8560090965708674318344) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14698127515) (lf 8855247882485865283600) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860085) (lf 1080973869248479276) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449927751) (lf 1062972117002059788) (lf 7449927751) (lf 7449927751)) (node (lf 2105535) (lf 8560090967907697573900) (lf 2105535) (lf 2105535)))) (node (node (node (lf 73733) (lf 3506479) (lf 972892978165727252) (lf 73733)) (node (lf 1867956) (lf 98962489376792) (lf 1867956) (lf 1867956)) (node (lf 981897982089117834) (lf 1135006070466052148) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 1044957721445335096) (lf 16175194343) (lf 16175194343))) (node (node (lf 3020038157) (lf 3391835) (lf 891810587452342322) (lf 3020038157)) (node (lf 131954281660560) (lf 927827290380140572) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804250415315) (lf 1135012667535818816) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028069) (lf 1062977070374420584) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944596496389) (lf 107214463991860) (lf 1099005860212703292) (lf 15944596496389)) (node (lf 31339772813337) (lf 810743593928343596) (lf 31339772813337) (lf 31339772813337)) (node (lf 16913244316) (lf 1004400582565707784) (lf 16913244316) (lf 16913244316)) (node (lf 16846315739) (lf 972886380290555912) (lf 16846315739) (lf 16846315739))) (node (node (lf 85835946946058649289785356) (lf 864770299735310352) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 95509714830349899919687708) (lf 1080983764853276716) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 7584161895) (lf 118760074805268) (lf 7584161895) (lf 7584161895)) (node (lf 8658034753) (lf 1062926485121630220) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 8560054953404329705510) (lf 9597689991)) (node (lf 7046897673) (lf 102261024309272) (lf 7046897673) (lf 7046897673)) (node (lf 13893198023) (lf 9150449851752004452406) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200706664) (lf 134153237332028) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301723147) (lf 3342691) (lf 990910677223440434) (lf 5301723147)) (node (lf 1089971177462849682) (lf 810733700471226396) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 136354006221000) (lf 9150566955237920948296) (lf 136354006221000) (lf 136354006221000)) (node (lf 16712130775) (lf 8559919828922833928200) (lf 16712130775) (lf 16712130775))) (node (node (lf 98966516703364) (lf 1134986279256260624) (lf 8707908148962381332554) (lf 98966516703364)) (node (lf 66524816023577) (lf 98961684070444) (lf 66524816023577) (lf 66524816023577)) (node (lf 827427) (lf 1044957718224109576) (lf 827427) (lf 827427)) (node (lf 114852675792889672658419772) (lf 8707908112678497615880) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 990879889489084556) (lf 1116971880478933008) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12953526433) (lf 837765194645454894) (lf 12953526433) (lf 12953526433)) (node (lf 1080992019110461640) (lf 122606687060006) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3260675) (lf 1098997065730392076) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4899086345) (lf 3260741) (lf 1044953871946678310) (lf 4899086345)) (node (lf 128655344124075) (lf 1135017065582231576) (lf 128655344124075) (lf 128655344124075)) (node (lf 50033618231379) (lf 7379562422871689527354) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255348851) (lf 990902975072010314) (lf 8255348851) (lf 8255348851))) (node (node (lf 1224996691971784712) (lf 3277173) (lf 972888582535069752) (lf 1224996691971784712)) (node (lf 134702591025331) (lf 9150422815860589019164) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407790235) (lf 117654187327572) (lf 138003407790235) (lf 138003407790235)) (node (lf 136905775554793) (lf 747672308961034248) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31337759285257) (lf 79170474704912) (lf 8707908158857985982556) (lf 31337759285257)) (node (lf 94905178124558541550600218) (lf 927843783054671916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852597349) (lf 76972189777932) (lf 7852597349) (lf 7852597349)) (node (lf 1139548161054703836) (lf 6567788564747913576460) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1564833) (lf 1134992876326060056) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511622) (lf 1116988373153349678) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16846250187) (lf 118760074985514) (lf 16846250187) (lf 16846250187)) (node (lf 3326229) (lf 765693304540315668) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 9518673074317735018500) (lf 3260715) (lf 945837291111677972) (lf 9518673074317735018500)) (node (lf 4362346513) (lf 95663954444312) (lf 4362346513) (lf 4362346513)) (node (lf 119310502125705) (lf 9298023803242437673012) (lf 119310502125705) (lf 119310502125705)) (node (lf 138554573168874) (lf 1062947375842582578) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11476885643) (lf 3162451) (lf 8707755008982864412714) (lf 11476885643)) (node (lf 11745452175) (lf 131948912312344) (lf 11745452175) (lf 11745452175)) (node (lf 5704933397) (lf 9298276008120105762874) (lf 5704933397) (lf 5704933397)) (node (lf 68727597867061) (lf 127558315868264) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10134659219) (lf 3408255) (lf 1062960569982206012) (lf 10134659219)) (node (lf 135802102669463) (lf 1080949679992766492) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321693) (lf 9298276037806919712880) (lf 6510321693) (lf 6510321693)) (node (lf 9445854497302006923448) (lf 7453313342881852227592) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698111115) (lf 819734302656217104) (lf 14698111115) (lf 14698111115)) (node (lf 35738221977645) (lf 113256140750892) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040927463) (lf 860278798225293332) (lf 16040927463) (lf 16040927463)) (node (lf 2056383) (lf 7453313345080875483148) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9463472261) (lf 3277107) (lf 9002956945263654748180) (lf 9463472261)) (node (lf 1368103) (lf 864791188308672536) (lf 1368103) (lf 1368103)) (node (lf 761931) (lf 1116991671688233012) (lf 761931) (lf 761931)) (node (lf 16040943791) (lf 111057050353724) (lf 16040943791) (lf 16040943791))) (node (node (lf 86321394720901) (lf 3318163) (lf 1062947375842558002) (lf 86321394720901)) (node (lf 30240126951443) (lf 1080949679992438812) (lf 30240126951443) (lf 30240126951443)) (node (lf 135804116164807) (lf 1080969471202164800) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863588) (lf 1099008066416705644) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 46732801187861) (lf 79167790186512) (lf 1062968272603676742) (lf 46732801187861)) (node (lf 66524816023607) (lf 927837185984806956) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 105012487749640) (lf 778327) (lf 778327)) (node (lf 16846119099) (lf 972888579313844232) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663780156267462668) (lf 7896107262643771342864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516151) (lf 138546787385388) (lf 516151) (lf 516151)) (node (lf 66528037642313) (lf 1004423673115541524) (lf 66528037642313) (lf 66528037642313)) (node (lf 17249050873) (lf 9002902897670079692812) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208351879) (lf 3326269) (lf 7748434242956652068902) (lf 11208351879)) (node (lf 162734700691464) (lf 900825483422728216) (lf 162734700691464) (lf 162734700691464)) (node (lf 13893165199) (lf 9150512902146787754038) (lf 13893165199) (lf 13893165199)) (node (lf 16175194345) (lf 945864779774967878) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731956871) (lf 3260781) (lf 8707854092572713254962) (lf 9731956871)) (node (lf 31339638579221) (lf 9297969746852769595420) (lf 31339638579221) (lf 31339638579221)) (node (lf 104575551798932480008470554) (lf 9298239987019668127816) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577781975) (lf 6272559592575707807752) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175955) (lf 7084252365015470014480) (lf 1062968273408983122) (lf 3691175955)) (node (lf 136902151184567) (lf 1135006070465789996) (lf 136902151184567) (lf 136902151184567)) (node (lf 13060808272824844976162) (lf 1098983321566609416) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 114852675792886373586534460) (lf 6272559594774731063308) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270359) (lf 85764859985944) (lf 270359) (lf 270359)) (node (lf 1630403) (lf 900815588623450158) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 122610043371558) (lf 1925227) (lf 1925227)) (node (lf 3326211) (lf 8707908114877520871436) (lf 3326211) (lf 3326211)))) (node (node (node (lf 900799099506311300) (lf 3211591) (lf 8707908129171172032550) (lf 900799099506311300)) (node (lf 33538124898317) (lf 1080977167783411736) (lf 33538124898317) (lf 33538124898317)) (node (lf 63228026183699) (lf 8855301948771138011194) (lf 63228026183699) (lf 63228026183699)) (node (lf 7718199347) (lf 1044946171204460618) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956873) (lf 3375481) (lf 972892980581646392) (lf 9731956873)) (node (lf 12416622741) (lf 864776895999770652) (lf 12416622741) (lf 12416622741)) (node (lf 9224371956933029609626) (lf 1117012562409111636) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775456441) (lf 765686707470549000) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330428896601853558792) (lf 1080943082922672144) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109979) (lf 1116994970222805036) (lf 138001260109979) (lf 138001260109979)) (node (lf 958565) (lf 909804096918732812) (lf 958565) (lf 958565)) (node (lf 1056879) (lf 8560036924712169029644) (lf 1056879) (lf 1056879))) (node (node (lf 1564827) (lf 102258474057752) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 819754094670823476) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 1099000916034355242) (lf 1941613) (lf 1941613)) (node (lf 3473689) (lf 8560054943508725055508) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 1062930883168141332) (lf 1597573)) (node (lf 12953329821) (lf 819754091852234776) (lf 12953329821) (lf 12953329821)) (node (lf 1044953874296258696) (lf 9298059832039456702516) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584211051) (lf 1099000916571226162) (lf 7584211051) (lf 7584211051))) (node (node (lf 1155085) (lf 3342675) (lf 1062968270724628522) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1135039055815114776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045589) (lf 9150485886046581620800) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582389300) (lf 134154915668084) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013723795) (lf 85764256006168) (lf 1098993765584617532) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 981870487116922908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718556701) (lf 630578720997998600) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615675) (lf 891787497708158984) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944730714125) (lf 7084387473004291375120) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311917) (lf 119852807913516) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040911047) (lf 1004400583371014164) (lf 16040911047) (lf 16040911047)) (node (lf 9445859000902036996286) (lf 8560117989505461846028) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1155205) (lf 3359031) (lf 1098997066267262996) (lf 1155205)) (node (lf 100067236438150) (lf 981884780365135896) (lf 100067236438150) (lf 100067236438150)) (node (lf 7315480589) (lf 9298276004821570879540) (lf 7315480589) (lf 7315480589)) (node (lf 8855513644349823500462) (lf 14496292924) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85771571798154) (lf 3473761) (lf 8707755013380910923826) (lf 85771571798154)) (node (lf 92487031319405306755432466) (lf 6862972507520915324956) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061571222) (lf 9298239982621621616704) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135043461982748852) (lf 6567671468958578475016) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 83418980840616371454885892) (lf 864770297587499024) (lf 9003056051943247773766) (lf 83418980840616371454885892)) (node (lf 4362543157) (lf 1080959575597105196) (lf 4362543157) (lf 4362543157)) (node (lf 1827023) (lf 1004413776705437704) (lf 1827023) (lf 1827023)) (node (lf 68727732084797) (lf 8707809033486695284744) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121506572230797) (lf 927820694518611984) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564855) (lf 810743596075876398) (lf 1564855) (lf 1564855)) (node (lf 108807751488355205487820872) (lf 1062972117538930708) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 17249018049) (lf 8707773006888699510796) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13356032135) (lf 3440961) (lf 8707691956389057855526) (lf 13356032135)) (node (lf 90068884532267570048622626) (lf 105559559241752) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 16174932113) (lf 981884780768084022) (lf 16174932113) (lf 16174932113)) (node (lf 17248952557) (lf 990900776048754758) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222791) (lf 3408241) (lf 945857082320977976) (lf 11745222791)) (node (lf 64324987412501) (lf 819740900531290140) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139091) (lf 1135020364117213262) (lf 138003542139091) (lf 138003542139091)) (node (lf 2039929) (lf 7453151213295266594824) (lf 2039929) (lf 2039929))) (node (node (lf 12282159239) (lf 8855139796094808195088) (lf 9003056058540317540434) (lf 12282159239)) (node (lf 1116998273120780468) (lf 100061195714604) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1876163) (lf 1004384090159480844) (lf 1876163) (lf 1876163)) (node (lf 141304224719085) (lf 7453151215494289850380) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 221199) (lf 900805692213133336) (lf 221199) (lf 221199)) (node (lf 1459221260487163908) (lf 9150512897748741242926) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 7449960491) (lf 1062954526560845862) (lf 7449960491) (lf 7449960491)) (node (lf 3440913) (lf 6567788569145960087572) (lf 3440913) (lf 3440913)))) (node (node (node (lf 109960827576452) (lf 3424585) (lf 8560090984400371990570) (lf 109960827576452)) (node (lf 1351112876580225036) (lf 119852807913496) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12470512453668838203410) (lf 9150485882748046737466) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16443662547) (lf 1098989367538212938) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805715085) (lf 3506553) (lf 990910677626093624) (lf 10805715085)) (node (lf 1098979476296319124) (lf 9298023790048298139676) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510321755) (lf 138546787385428) (lf 6510321755) (lf 6510321755)) (node (lf 141303956283577) (lf 972870987127537672) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959660571) (lf 783705505637187600) (lf 3959660571) (lf 3959660571)) (node (lf 1126004372998078618) (lf 963875879145439276) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443613413) (lf 118760074739724) (lf 16443613413) (lf 16443613413)) (node (lf 1007711) (lf 972870987395973132) (lf 1007711) (lf 1007711))) (node (node (lf 1826967) (lf 5637505048) (lf 1826967) (lf 1826967)) (node (lf 8486466154191170060422) (lf 7379535397975390371892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 97862910705714) (lf 7584194661) (lf 7584194661)) (node (lf 3440925) (lf 7453286327881157722132) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 873778601320824964) (lf 3359023) (lf 8117477200926966628372) (lf 873778601320824964)) (node (lf 352291) (lf 927840484519739416) (lf 352291) (lf 352291)) (node (lf 12175328519692063694858) (lf 981883680853753908) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7449927759) (lf 1004418177973239864) (lf 7449927759) (lf 7449927759))) (node (node (lf 24740152582149) (lf 3424599) (lf 9003056036550084984874) (lf 24740152582149)) (node (lf 16174817425) (lf 819740897712635932) (lf 16174817425) (lf 16174817425)) (node (lf 12618104422856248672278) (lf 9298086860234290741312) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 112434676557187076642734132) (lf 1062970465587028060) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161436819) (lf 85767544397852) (lf 1044956066809086012) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1134992876326617116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832844956) (lf 747672311309844488) (lf 14832844956) (lf 14832844956)) (node (lf 16980599027) (lf 990866690986704904) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537050976269) (lf 8855274904083629555728) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 138546787287084) (lf 68723570810909) (lf 68723570810909)) (node (lf 15503777959) (lf 891794096455729172) (lf 15503777959) (lf 15503777959)) (node (lf 8658067553) (lf 909804095509331980) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 2617319431) (lf 3522871) (lf 8707908119275567382548) (lf 2617319431)) (node (lf 1035927981531652230) (lf 1135007169977434136) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495254456089526284) (lf 7600923349557583544374) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 13577380161132323242088) (lf 127558314950716) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973579) (lf 3162467) (lf 8707773027779420438578) (lf 1140973579)) (node (lf 102816485367955) (lf 9297942725255005323292) (lf 102816485367955) (lf 102816485367955)) (node (lf 136354006221000) (lf 1117002666804412488) (lf 136354006221000) (lf 136354006221000)) (node (lf 7986798647) (lf 7453115184498247565320) (lf 7986798647) (lf 7986798647))) (node (node (lf 810733704834072708) (lf 981863889643962384) (lf 1062968272872112202) (lf 810733704834072708)) (node (lf 8120639541) (lf 837768490630152236) (lf 8120639541) (lf 8120639541)) (node (lf 12987084341976450695200) (lf 122610043125768) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 68727329366077) (lf 1098997065461956616) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572181645) (lf 1134986279256752144) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601592) (lf 819750795330633774) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 136904835899593) (lf 1004400584578973734) (lf 136904835899593) (lf 136904835899593)) (node (lf 3187075) (lf 9002956940865608237068) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852209159) (lf 3547567) (lf 1062940778772791334) (lf 40133852209159)) (node (lf 102816082649227) (lf 109956800512024) (lf 102816082649227) (lf 102816082649227)) (node (lf 131955221397648) (lf 1135007169977778230) (lf 131955221397648) (lf 131955221397648)) (node (lf 17248952553) (lf 1099000917913403462) (lf 17248952553) (lf 17248952553))) (node (node (lf 10035172900632860393480) (lf 3506545) (lf 1062950674377441336) (lf 10035172900632860393480)) (node (lf 64325524299797) (lf 7600896313666168111132) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139035) (lf 1117005965339394126) (lf 138003542139035) (lf 138003542139035)) (node (lf 13872528070710259515448) (lf 8559955857719852957704) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13745439023113) (lf 819734300642869264) (lf 1098999269853921372) (lf 13745439023113)) (node (lf 1531963) (lf 1116992771199516716) (lf 1531963) (lf 1531963)) (node (lf 1990851) (lf 801717705861644300) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345131228) (lf 8559955859918876213260) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 86441664369572614215221262) (lf 981870486713761816) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504854519879) (lf 1080959575597416494) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15906726091) (lf 1099000915765919782) (lf 15906726091) (lf 15906726091)) (node (lf 3522835) (lf 8117315071340380995604) (lf 3522835) (lf 3522835)))) (node (node (node (lf 5033287691) (lf 3260747) (lf 7748461266753439596586) (lf 5033287691)) (node (lf 1351139265865949196) (lf 138546787287064) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 1089990970954113218) (lf 102261024522298) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315731) (lf 990907373118521426) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187977) (lf 3375485) (lf 8707854095871248138296) (lf 1187977)) (node (lf 93696104730989123407855654) (lf 9298059818845317169180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398294557) (lf 981902372954128470) (lf 51133398294557) (lf 51133398294557)) (node (lf 141303956185305) (lf 9002776794681489833992) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 6107389979) (lf 7379508356586416799760) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 1116998268757737516) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449944167) (lf 1004423672578670604) (lf 7449944167) (lf 7449944167)) (node (lf 2105595) (lf 801717703512834060) (lf 2105595) (lf 2105595))) (node (node (lf 1318945) (lf 131948911886360) (lf 1318945) (lf 1318945)) (node (lf 4899528713) (lf 7379562419573154644020) (lf 4899528713) (lf 4899528713)) (node (lf 7315693613) (lf 1004418177570586674) (lf 7315693613) (lf 7315693613)) (node (lf 3359007) (lf 9002812830075578630164) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 8707691946493453205524) (lf 155653)) (node (lf 2214797329) (lf 900815587817930776) (lf 2214797329) (lf 2214797329)) (node (lf 15638012103) (lf 864790090944610356) (lf 15638012103) (lf 15638012103)) (node (lf 1135039063399416036) (lf 1004423675128807474) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624254603) (lf 3408207) (lf 1044928579018129450) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 119853210615832) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6241820755) (lf 1135009369001033786) (lf 6241820755) (lf 6241820755)) (node (lf 68727329415253) (lf 1099000918718709842) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5570207763) (lf 3539325) (lf 1062958370958917692) (lf 5570207763)) (node (lf 135802102669491) (lf 963856087936303132) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057749) (lf 1117024657037197408) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445854497302812360888) (lf 8707664918298619166728) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12550627475) (lf 9150395787665754980368) (lf 12550627475) (lf 12550627475)) (node (lf 33539064438813) (lf 1117002666804314156) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449927719) (lf 1098983321835044876) (lf 7449927719) (lf 7449927719)) (node (lf 2056439) (lf 8707664920497642422284) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409392645) (lf 3522863) (lf 8117513229723985657876) (lf 1409392645)) (node (lf 1867908) (lf 1080962874132037656) (lf 1867908) (lf 1867908)) (node (lf 1053955576127045770) (lf 9150548929844295155764) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 1099000916973879352) (lf 16175194319) (lf 16175194319))) (node (node (lf 3020005381) (lf 3440987) (lf 118759201669170) (lf 3020005381)) (node (lf 16107700368) (lf 85767544471580) (lf 16107700368) (lf 16107700368)) (node (lf 119311441748119) (lf 8855401031261475225664) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028021) (lf 1099005867393450088) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 29139004497941) (lf 113256140750883) (lf 1099008059235991612) (lf 29139004497941)) (node (lf 66524279136309) (lf 819750793317302316) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826911) (lf 860288693024784392) (lf 1826911) (lf 1826911)) (node (lf 16846315707) (lf 8117459179931387346952) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127537679366701088780) (lf 9150449830861283524624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 95509714816837451367415836) (lf 1135026961187029036) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8121032807) (lf 118757188689940) (lf 8121032807) (lf 8121032807)) (node (lf 8657969249) (lf 1098955282677465100) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 8707628905994274553894) (lf 10134560903)) (node (lf 162731479318536) (lf 1080966172666970136) (lf 162731479318536) (lf 162731479318536)) (node (lf 16040714443) (lf 9150485880549023481910) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107241) (lf 134155384815676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301723143) (lf 3211625) (lf 1044953872751984690) (lf 5301723143)) (node (lf 1089973376486105234) (lf 810733701276532764) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 16644776136) (lf 1080973869248675912) (lf 16644776136) (lf 16644776136)) (node (lf 16712130743) (lf 8707493781512778776584) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 702640709660016656) (lf 9003056054142271029322) (lf 1237015)) (node (lf 8120639513) (lf 98962489376812) (lf 8120639513) (lf 8120639513)) (node (lf 942183) (lf 1062924286098661384) (lf 942183) (lf 942183)) (node (lf 114852675792889672658288700) (lf 9003056017858387312648) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 990878240020267148) (lf 1134986279256850448) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17248559289) (lf 8855274920576303972398) (lf 17248559289) (lf 17248559289)) (node (lf 1117020816129425608) (lf 1004411579695415334) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3285391) (lf 8560280119092047478796) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899151881) (lf 3293509) (lf 1062968270456193062) (lf 4899151881)) (node (lf 128654538793098) (lf 113255335444504) (lf 128654538793098) (lf 128654538793098)) (node (lf 63228026200147) (lf 7600923351756606799930) (lf 63228026200147) (lf 63228026200147)) (node (lf 7852679251) (lf 1004423676739420234) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971768328) (lf 3309941) (lf 8117477220718175928376) (lf 1224996691971768328)) (node (lf 12148170901) (lf 9297996768450533867548) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029675210) (lf 1080981565829988436) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554777) (lf 972868788104249352) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 84626873552489231146975240) (lf 963849490866208784) (lf 9003056064037875679324) (lf 84626873552489231146975240)) (node (lf 94905178124557991190806554) (lf 102260219002924) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 860261) (lf 122604942229516) (lf 860261) (lf 860261)) (node (lf 1153060609204256988) (lf 6789149493632830849036) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 1826977) (lf 95660598984728) (lf 1826977) (lf 1826977)) (node (lf 118211393167559) (lf 9150666020136072118318) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250155) (lf 1004423674591936554) (lf 16846250155) (lf 16846250155)) (node (lf 3375385) (lf 7453250299084138692628) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 118757188403220) (lf 1106053)) (node (lf 6509830161) (lf 1080959575597105176) (lf 6509830161) (lf 6509830161)) (node (lf 15638143177) (lf 900818887158333492) (lf 15638143177) (lf 15638143177)) (node (lf 138554371817700) (lf 1062954527366152242) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624369291) (lf 3195219) (lf 9002902914162754109482) (lf 13624369291)) (node (lf 16040452267) (lf 136347495694360) (lf 16040452267) (lf 16040452267)) (node (lf 64327135158293) (lf 900825484228100160) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 129756869156972) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10403094675) (lf 3441023) (lf 1098989367538040892) (lf 10403094675)) (node (lf 100617327796375) (lf 1116978477548601372) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057693) (lf 122606687084582) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854496202495295672) (lf 972878683709046792) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14698373275) (lf 819734303461523472) (lf 14698373275) (lf 14698373275)) (node (lf 35738221977629) (lf 1080977167783411756) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577798375) (lf 1004393986301149204) (lf 16577798375) (lf 16577798375)) (node (lf 2023663) (lf 7748461250260765179916) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3309875) (lf 990910675210174484) (lf 10000343173)) (node (lf 3691372583) (lf 900819985864507416) (lf 3691372583) (lf 3691372583)) (node (lf 893003) (lf 1135006070466150452) (lf 893003) (lf 893003)) (node (lf 16040911055) (lf 122609103093820) (lf 16040911055) (lf 16040911055))) (node (node (lf 702640716170477700) (lf 3375457) (lf 1098976173398392882) (lf 702640716170477700)) (node (lf 63225878437907) (lf 1116978477548273692) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116066455) (lf 1116998268757999680) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863540) (lf 5460866824533992112136) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 83418980732527781374738436) (lf 810727101253746704) (lf 1098997069622706246) (lf 83418980732527781374738436)) (node (lf 3825655833) (lf 95663149137964) (lf 3825655833) (lf 3825655833)) (node (lf 778319) (lf 122604673794056) (lf 778319) (lf 778319)) (node (lf 9298289549712696230074) (lf 8560199052099731406856) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736230924) (lf 900799096754339856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 1117024657037197356) (lf 516143) (lf 516143)) (node (lf 8121098345) (lf 1044957719029415956) (lf 8121098345) (lf 8121098345)) (node (lf 17249050865) (lf 972888579582279692) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355835527) (lf 3350935) (lf 8707664934791293583398) (lf 13355835527)) (node (lf 1400875) (lf 927847081589604376) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 100062001266742) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974511) (lf 1004418178912763974) (lf 1974511) (lf 1974511))) (node (node (lf 11745239183) (lf 3211631) (lf 9003001997752602951730) (lf 11745239183)) (node (lf 64325255864371) (lf 6863008536317934354460) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 9298276015816687157320) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781943) (lf 6567707497755597504520) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 7379400270195359711248) (lf 1098997070428012626) (lf 5838921751)) (node (lf 136902151184565) (lf 837769590141796396) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892581) (lf 1098953083654496264) (lf 1892581) (lf 1892581)) (node (lf 139105067245805) (lf 6567707499954620760076) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270351) (lf 783712100156669976) (lf 270351) (lf 270351)) (node (lf 1663171) (lf 900815589428756526) (lf 1663171) (lf 1663171)) (node (lf 7449976939) (lf 990883183862710310) (lf 7449976939) (lf 7449976939)) (node (lf 3260681) (lf 9003056020057410568204) (lf 3260681) (lf 3260681)))) (node (node (node (lf 900799099506311300) (lf 3260743) (lf 9003074048749571244070) (lf 900799099506311300)) (node (lf 59927477723179) (lf 1117005965339246616) (lf 59927477723179) (lf 59927477723179)) (node (lf 12470512453668972429395) (lf 9150449853951027707962) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 111830139851395719213236274) (lf 1044957722653294666) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1187983) (lf 3424633) (lf 8117513249515194957880) (lf 1187983)) (node (lf 16443187381) (lf 864776896805077020) (lf 16443187381) (lf 16443187381)) (node (lf 9224371956382669815962) (lf 1135026961187029076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775325369) (lf 7305676339897124077576) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330428900450345598984) (lf 1116971880478507024) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260044443) (lf 900825483422728236) (lf 138001260044443) (lf 138001260044443)) (node (lf 15906709733) (lf 1004413776973873164) (lf 15906709733) (lf 15906709733)) (node (lf 1056863) (lf 8707610877302113878028) (lf 1056863) (lf 1056863))) (node (node (lf 1826971) (lf 105557411594264) (lf 1826971) (lf 1826971)) (node (lf 8486466157489772093634) (lf 8855256909476329340980) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584194667) (lf 1004403883919212594) (lf 7584194667) (lf 7584194667)) (node (lf 3490073) (lf 8707628896098669903892) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 1098959680723976212) (lf 1138823)) (node (lf 12953329809) (lf 837768490630152216) (lf 12953329809) (lf 12953329809)) (node (lf 1663051) (lf 927840484922605620) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 122607895019576) (lf 7584211047) (lf 7584211047))) (node (node (lf 15944059559947) (lf 3424597) (lf 1098997067743658026) (lf 15944059559947)) (node (lf 12953444497) (lf 1135043453861691416) (lf 12953444497) (lf 12953444497)) (node (lf 7852433429) (lf 9298059838636526469184) (lf 7852433429) (lf 7852433429)) (node (lf 112434676557187077582258228) (lf 134155385634932) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161207443) (lf 2953076760) (lf 127557845188668) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 9298140883638609985564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 1004379691844468744) (lf 8389369885) (lf 8389369885)) (node (lf 8255332443) (lf 909801896486076424) (lf 8255332443) (lf 8255332443))) (node (node (lf 33537051025429) (lf 7379535378184181071888) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723839311901) (lf 6443139116) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911015) (lf 1004403881905946644) (lf 16040911015) (lf 16040911015)) (node (lf 2105473) (lf 8707691942095406694412) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1220741) (lf 3424567) (lf 8560280123490093989908) (lf 1220741)) (node (lf 126456052433063) (lf 100062001020952) (lf 126456052433063) (lf 126456052433063)) (node (lf 893021) (lf 837769592691966006) (lf 893021) (lf 893021)) (node (lf 1974385) (lf 14967046204) (lf 1974385) (lf 1974385))) (node (node (lf 85771370446980) (lf 3490145) (lf 972888582132416562) (lf 85771370446980)) (node (lf 102816619602099) (lf 7084333436405832597532) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061472918) (lf 9298276011418640646208) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 6789032397843495747592) (lf 2023543) (lf 2023543))) (node (node (lf 83418980840616371656237060) (lf 900799095143333904) (lf 8560235117180634153034) (lf 83418980840616371656237060)) (node (lf 35737953542169) (lf 1116988373152940076) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585337444088922204) (lf 945830694914506760) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70926889558125) (lf 9002956938666584981512) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88521223348365) (lf 79171280338960) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 810743596881182766) (lf 1564847) (lf 1564847)) (node (lf 136905372803303) (lf 1099000914557960212) (lf 136905372803303) (lf 136905372803303)) (node (lf 17248952513) (lf 9002920912068589207564) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1122313) (lf 3473729) (lf 891803990382575654) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 1080969471201902616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174882961) (lf 8855419040162426601526) (lf 16174882961) (lf 16174882961)) (node (lf 17248952557) (lf 1004423676470984774) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892968591) (lf 3441009) (lf 118759604322360) (lf 13892968591)) (node (lf 33538930286613) (lf 9150404801462079504412) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439131) (lf 963883576398102606) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528306077753) (lf 7748299118475156291592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642887) (lf 9150287701274697891856) (lf 9003074072938827055186) (lf 14429642887)) (node (lf 136351858475188) (lf 963870381587218476) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925351) (lf 860278797688422412) (lf 1925351) (lf 1925351)) (node (lf 141304224719069) (lf 7748299120674179547148) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 188431) (lf 927827290380009496) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 963865983540953134) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 1062940778773078054) (lf 7181262891) (lf 7181262891)) (node (lf 3457297) (lf 747678906030800916) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1138699) (lf 3457353) (lf 8707664936990316838954) (lf 1138699)) (node (lf 1351139265865949226) (lf 6443139096) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 12470512453668972421138) (lf 9298059835337991585850) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16443662515) (lf 1099000918181838922) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805715085) (lf 3539321) (lf 1044953873154637880) (lf 10805715085)) (node (lf 1499191) (lf 900805693018800156) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 1117024657037197396) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641238745) (lf 8117333079141820743688) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 6107144219) (lf 6715425569931664982032) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998013082) (lf 981890277923356716) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1941733) (lf 118756651819020) (lf 1941733) (lf 1941733)) (node (lf 974959) (lf 8560054939110678544396) (lf 974959) (lf 974959))) (node (node (lf 1564815) (lf 117653515894808) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 837768492375031860) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8389533805) (lf 122607492366386) (lf 8389533805) (lf 8389533805)) (node (lf 3473693) (lf 972875385979420692) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1089541) (lf 3408175) (lf 8560199058696801173524) (lf 1089541)) (node (lf 417827) (lf 98961684070424) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 98962489638964) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 118760075100216) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140957189) (lf 3490135) (lf 9003074050948594499626) (lf 1140957189)) (node (lf 12886327440) (lf 837755296490553372) (lf 12886327440) (lf 12886327440)) (node (lf 12618104422856248573974) (lf 105559559405632) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028083) (lf 1062972122370768988) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1220629) (lf 85768349704220) (lf 1062970465587003452) (lf 1220629)) (node (lf 1515577) (lf 9150666010240467468316) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 1004393985495842824) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980599019) (lf 1044909887320457224) (lf 16980599019) (lf 16980599019))) (node (node (lf 51129237020685) (lf 9297996761853464100880) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 117654187327532) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870068535266164902) (lf 1004411578487455764) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658067521) (lf 118756651532300) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 9003056024455457079316) (lf 4764803079)) (node (lf 3825524745) (lf 864793387331960856) (lf 3825524745) (lf 3825524745)) (node (lf 1695823) (lf 864791189650931766) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 129749620351036) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973575) (lf 3228003) (lf 9002920932959310135346) (lf 1140973575)) (node (lf 133603213615283) (lf 6862999529118679597084) (lf 133603213615283) (lf 133603213615283)) (node (lf 14564376776) (lf 8043744296414825070664) (lf 14564376776) (lf 14564376776)) (node (lf 7986667575) (lf 7748263089678137262088) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771907383428) (lf 79171279847440) (lf 1098997069891141706) (lf 85771907383428)) (node (lf 66524279119897) (lf 864790088797028396) (lf 66524279119897) (lf 66524279119897)) (node (lf 1585337444088922144) (lf 990866691188293640) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 68727329235005) (lf 8560280116893024223240) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 720662262378037388) (lf 963849491537641488) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96718788228421268288241696) (lf 819750796135940142) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136905372803273) (lf 860288695038050342) (lf 136905372803273) (lf 136905372803273)) (node (lf 3195139) (lf 990910674673303564) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1140924421) (lf 3178821) (lf 1098969576328626214) (lf 1140924421)) (node (lf 129205167055019) (lf 963880277192015896) (lf 129205167055019) (lf 129205167055019)) (node (lf 16107815056) (lf 9150666024534118629430) (lf 16107815056) (lf 16107815056)) (node (lf 1974505) (lf 945866978798223434) (lf 1974505) (lf 1974505))) (node (node (lf 10035172900632860393480) (lf 3539313) (lf 1098979471933276216) (lf 10035172900632860393480)) (node (lf 11363716799950966136882) (lf 837755298235498524) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138003407855819) (lf 1135020364117311566) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872496543863466164280) (lf 8707529810309797806088) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 31337759301653) (lf 837748699420786704) (lf 1062977069904658536) (lf 31337759301653)) (node (lf 33539064487979) (lf 1135007169977434156) (lf 33539064487979) (lf 33539064487979)) (node (lf 1089999768121016514) (lf 1004400582834143244) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 1153060609606975724) (lf 8707529812508821061644) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1319067) (lf 85768349646872) (lf 1319067) (lf 1319067)) (node (lf 12027664488512367419398) (lf 1116988373153251374) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15906726059) (lf 93464864194602) (lf 15906726059) (lf 15906726059)) (node (lf 3178773) (lf 8560036929110215540756) (lf 3178773) (lf 3178773)))) (node (node (node (lf 5033517067) (lf 3293515) (lf 972878685990748202) (lf 5033517067)) (node (lf 1433647) (lf 981902372551442456) (lf 1433647) (lf 1433647)) (node (lf 981902380672499858) (lf 1080966172667183162) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846315699) (lf 1004423677276291154) (lf 16846315699) (lf 16846315699))) (node (node (lf 1319057) (lf 3391869) (lf 8707908139066776682552) (lf 1319057)) (node (lf 93696104730989123407855638) (lf 927827290783072284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 1080983764853325914) (lf 8389369947) (lf 8389369947)) (node (lf 141303956185273) (lf 801715504489578504) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537361555) (lf 7600869285471334072336) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 1135012667535654956) (lf 68723839311931) (lf 68723839311931)) (node (lf 7986815079) (lf 1044912086343999500) (lf 7986815079) (lf 7986815079)) (node (lf 2105591) (lf 7305712370893166362636) (lf 2105591) (lf 2105591))) (node (node (lf 2214830105) (lf 136347495268376) (lf 2214830105) (lf 2214830105)) (node (lf 57729259986953) (lf 7600923348458071916596) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389500973) (lf 118760075051058) (lf 8389500973) (lf 8389500973)) (node (lf 3440927) (lf 828743699323617300) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 286725) (lf 3162411) (lf 9002839851673342902292) (lf 286725)) (node (lf 4362346521) (lf 927837185984806936) (lf 4362346521) (lf 4362346521)) (node (lf 13490512009) (lf 8855301945472603127860) (lf 13490512009) (lf 13490512009)) (node (lf 1135039063399416036) (lf 1044940128856637490) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476787339) (lf 3457359) (lf 1098971775351881770) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 1080983764853276696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045651) (lf 9150666026733141884986) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727329415221) (lf 120960775348316) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5570453523) (lf 3359103) (lf 990902974870536252) (lf 5570453523)) (node (lf 101717107859607) (lf 981870486714220572) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555767837) (lf 1135039055815114848) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445854497302812229816) (lf 9002812823478508863496) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698111123) (lf 9297969740255699828752) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860077) (lf 1135017065582231596) (lf 68723570860077) (lf 68723570860077)) (node (lf 7986798663) (lf 1098955282677751820) (lf 7986798663) (lf 7986798663)) (node (lf 2056431) (lf 9002812825677532119052) (lf 2056431) (lf 2056431)))) (node (node (node (lf 106501) (lf 3162419) (lf 8560235087493820203028) (lf 106501)) (node (lf 15302295684) (lf 1116991671687872536) (lf 15302295684) (lf 15302295684)) (node (lf 1053962173196812426) (lf 9150566944242804670516) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194287) (lf 108858027065404) (lf 16175194287) (lf 16175194287))) (node (node (lf 3020136461) (lf 3490139) (lf 990889780730888242) (lf 3020136461)) (node (lf 1466419) (lf 963856087935975452) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 8855419045659984740416) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641205941) (lf 1099008064269221996) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 46731190542357) (lf 131948912214051) (lf 8560199086184591867974) (lf 46731190542357)) (node (lf 4362543159) (lf 864786790262095916) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 1004403881100640264) (lf 794719) (lf 794719)) (node (lf 16846250203) (lf 8707754990291166740488) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280084) (lf 9298023783451228373008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 131948912312364) (lf 532543) (lf 532543)) (node (lf 7047274569) (lf 122610043224084) (lf 7047274569) (lf 7047274569)) (node (lf 8657969217) (lf 972886380558991372) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11208302727) (lf 3178813) (lf 801731997163995174) (lf 11208302727)) (node (lf 162734700691494) (lf 1116994970222805016) (lf 162734700691494) (lf 162734700691494)) (node (lf 13893197967) (lf 927841585239539766) (lf 13893197967) (lf 13893197967)) (node (lf 16175194349) (lf 909835982755938374) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301985295) (lf 3178861) (lf 1062968271261499442) (lf 5301985295)) (node (lf 1089973376620322962) (lf 8855247889082935050268) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1794139) (lf 1117002666804510792) (lf 1794139) (lf 1794139)) (node (lf 16577880279) (lf 9002641686692668473352) (lf 16577880279) (lf 16577880279))) (node (node (lf 3691192343) (lf 6641530507245635469328) (lf 9003074068540780544074) (lf 3691192343)) (node (lf 106115288719541) (lf 1080962874132037676) (lf 106115288719541) (lf 106115288719541)) (node (lf 843811) (lf 1062972116733624328) (lf 843811) (lf 843811)) (node (lf 114852675792889672121417788) (lf 9003074032256896827400) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 990879889489035404) (lf 9150666003643397701648) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 17248559265) (lf 7600923345159537033262) (lf 17248559265) (lf 17248559265)) (node (lf 1117024664621465800) (lf 1004413778718703654) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3293443) (lf 8707854071681992327180) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760533807327459983364) (lf 3342661) (lf 1098997067475222566) (lf 79791760533807327459983364)) (node (lf 128655344099466) (lf 963883575726948376) (lf 128655344099466) (lf 128655344099466)) (node (lf 50033483997203) (lf 864793388674187322) (lf 50033483997203) (lf 50033483997203)) (node (lf 7852679219) (lf 1044946171204288575) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956877) (lf 3342709) (lf 8560199078488010473528) (lf 9731956877)) (node (lf 16443154611) (lf 7379562406379015110684) (lf 16443154611) (lf 16443154611)) (node (lf 8191345281055680184474) (lf 119853210615892) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554745) (lf 8117315064743311228936) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330320810210796666888) (lf 981863889644126224) (lf 9003074078436385194076) (lf 10330320810210796666888)) (node (lf 102816351084699) (lf 102261024309292) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852630117) (lf 891789698409218060) (lf 7852630117) (lf 7852630117)) (node (lf 1056891) (lf 747674507984289804) (lf 1056891) (lf 1056891))) (node (node (lf 1269911) (lf 98959536521240) (lf 1269911) (lf 1269911)) (node (lf 127007486189767) (lf 9298239972726016966702) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772246187) (lf 1062942977796333610) (lf 15772246187) (lf 15772246187)) (node (lf 3408153) (lf 972870987932844052) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 990873288056471572) (lf 1138821)) (node (lf 6510092321) (lf 1116988373152940056) (lf 6510092321) (lf 6510092321)) (node (lf 14564270217) (lf 900818887963639860) (lf 14564270217) (lf 14564270217)) (node (lf 138554573168868) (lf 1062947375842844722) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13624500363) (lf 3227987) (lf 9002920928561263624234) (lf 13624500363)) (node (lf 11745419407) (lf 138546787385368) (lf 11745419407) (lf 11745419407)) (node (lf 7852499029) (lf 900825485033406528) (lf 7852499029) (lf 7852499029)) (node (lf 68727329169461) (lf 129756868477023) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 3506559) (lf 1044950569250865212) (lf 12013707411)) (node (lf 135801968418983) (lf 1134992876326518812) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369941) (lf 122608834625599) (lf 8389369941) (lf 8389369941)) (node (lf 2056315) (lf 8560117987306438590472) (lf 2056315) (lf 2056315))) (node (node (lf 8043618171440365453450) (lf 8855256889685120040976) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311925) (lf 1117005965339246636) (lf 68723839311925) (lf 68723839311925)) (node (lf 15638257863) (lf 860280997248581652) (lf 15638257863) (lf 15638257863)) (node (lf 2023647) (lf 972878683977482252) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1122437) (lf 3326259) (lf 1044953870738718740) (lf 1122437)) (node (lf 100617059360903) (lf 927841584031383576) (lf 100617059360903) (lf 100617059360903)) (node (lf 614413) (lf 9150666023434607001652) (lf 614413) (lf 614413)) (node (lf 16040911023) (lf 122609640030268) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 3408225) (lf 972886383109128242) (lf 702640716170477700)) (node (lf 92487031319406406334308386) (lf 1134992876326191132) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798002144061571270) (lf 1135012667535917120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1117027414004498612) (lf 6124949611188743929864) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 83418980840616371656237074) (lf 819734300642705424) (lf 8560280150977884684358) (lf 83418980840616371656237074)) (node (lf 8120639543) (lf 963865983540641836) (lf 8120639543) (lf 8120639543)) (node (lf 1827035) (lf 1004411577682149384) (lf 1827035) (lf 1827035)) (node (lf 2072701) (lf 8707773004689676255240) (lf 2072701) (lf 2072701))) (node (node (lf 86322065875085) (lf 9150485859658302554128) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581247) (lf 1135039055815114796) (lf 1581247) (lf 1581247)) (node (lf 7584161865) (lf 1062954525352886292) (lf 7584161865) (lf 7584161865)) (node (lf 17249050817) (lf 8117477196528920117260) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 11208417415) (lf 3375425) (lf 828753594928267302) (lf 11208417415)) (node (lf 32438747504683) (lf 105558753935384) (lf 32438747504683) (lf 32438747504683)) (node (lf 16174932169) (lf 1080963973643927606) (lf 16174932169) (lf 16174932169)) (node (lf 16175177961) (lf 118760544133190) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892722831) (lf 3285391) (lf 8707908135768241799218) (lf 13892722831)) (node (lf 33538661834773) (lf 7084369465202851627036) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357895706) (lf 113256140800078) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577650871) (lf 666607515668217864) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159251) (lf 702640712344371216) (lf 9003002015344788996178) (lf 12282159251)) (node (lf 105565532897460) (lf 864791188308672556) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925349) (lf 1099000913752653832) (lf 1925349) (lf 1925349)) (node (lf 139105067245789) (lf 6789068428839538032652) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778273) (lf 819740897712504856) (lf 778273) (lf 778273)) (node (lf 1728707) (lf 9150485876150976970798) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 1004423674323501094) (lf 7315742795) (lf 7315742795)) (node (lf 3375377) (lf 9003074034455920082956) (lf 3375377) (lf 3375377)))) (node (node (node (lf 109960357789828) (lf 3293511) (lf 801734196187250730) (lf 109960357789828)) (node (lf 59926403964941) (lf 1135020364117164056) (lf 59926403964941) (lf 59926403964941)) (node (lf 12470404365078758055954) (lf 9298023806540972556346) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16577896691) (lf 1062960569982378058) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940489) (lf 3449251) (lf 8707809059874974351416) (lf 9731940489)) (node (lf 134702591025301) (lf 8855301932278463594524) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810525) (lf 131948912312404) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 7453250292487068925960) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330428900450345582600) (lf 1134986279256424464) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 855786745484361882) (lf 927847081589604396) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443580645) (lf 945832893937762316) (lf 16443580645) (lf 16443580645)) (node (lf 1007735) (lf 6567806579146423091212) (lf 1007735) (lf 1007735))) (node (node (lf 1237135) (lf 109955994976280) (lf 1237135) (lf 1237135)) (node (lf 7896134315035445444742) (lf 9150404814656219037748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501035) (lf 97860763222066) (lf 8389501035) (lf 8389501035)) (node (lf 3522841) (lf 6789203541226405904404) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204359) (lf 3506477) (lf 8560181044298291658772) (lf 1204359)) (node (lf 105563922071696) (lf 864790088797028376) (lf 105563922071696) (lf 105563922071696)) (node (lf 6107553867) (lf 927840485727911988) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 1004411580903374904) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140957195) (lf 3359063) (lf 9003001993354556440618) (lf 1140957195)) (node (lf 16174817455) (lf 783712100156801052) (lf 16174817455) (lf 16174817455)) (node (lf 12544308438262509879316) (lf 927847081992372288) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 112434528969722038816768052) (lf 1044956066809110620) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013756563) (lf 13086916632) (lf 129756868476988) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 1080949679992864796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766813) (lf 666607518017028104) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255332411) (lf 945830694041911304) (lf 8255332411) (lf 8255332411))) (node (node (lf 33537319477269) (lf 7600896307069098344464) (lf 33537319477269) (lf 33537319477269)) (node (lf 33538661785629) (lf 131948912214060) (lf 33538661785629) (lf 33538661785629)) (node (lf 16577781959) (lf 105013293056020) (lf 16577781959) (lf 16577781959)) (node (lf 8658067577) (lf 9002839847275296391180) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1105927) (lf 3473719) (lf 8707854076080038838292) (lf 1105927)) (node (lf 126455515504774) (lf 1080963973643681816) (lf 126455515504774) (lf 126455515504774)) (node (lf 761869) (lf 8855274924974350483510) (lf 761869) (lf 761869)) (node (lf 62129856946281) (lf 120952655151164) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 85771571798148) (lf 3514795) (lf 8117477217419641045042) (lf 85771571798148)) (node (lf 100617462112403) (lf 783712102706954268) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798001593970114710) (lf 109957605916744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 630578718649188360) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626131) (lf 79170474541072) (lf 990910678834053194) (lf 99516339626131)) (node (lf 66524816023605) (lf 1135002771930857516) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585320401457348640) (lf 1004418174752014344) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 70926889558077) (lf 1044953869933412360) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 121506840682645) (lf 1080943082922999824) (lf 121506840682645) (lf 121506840682645)) (node (lf 1581121) (lf 9150395804158429397038) (lf 1581121) (lf 1581121)) (node (lf 136904835915977) (lf 860280998456541222) (lf 136904835915977) (lf 136904835915977)) (node (lf 1157563659344281792) (lf 972892977628856332) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1140924423) (lf 3506497) (lf 118758396362790) (lf 1140924423)) (node (lf 90068884532266470469812234) (lf 1116998268757737496) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16107815112) (lf 1080963973644025910) (lf 16107815112) (lf 16107815112)) (node (lf 1974509) (lf 1062958370959122502) (lf 1974509) (lf 1974509))) (node (node (lf 7600842263877932630150) (lf 3457393) (lf 990893079265771576) (lf 7600842263877932630150)) (node (lf 64325524332597) (lf 7084387479601361141788) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139083) (lf 981897974907617358) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259515496) (lf 972858892499451912) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429905047) (lf 9297861653864642740240) (lf 1044956074325377116) (lf 14429905047)) (node (lf 136352328261814) (lf 100062001020972) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990887) (lf 747674510333100044) (lf 1990887) (lf 1990887)) (node (lf 141304224653533) (lf 972858892767887372) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 778263) (lf 85767544340504) (lf 778263) (lf 778263)) (node (lf 47834058006599) (lf 981880382318870574) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960235) (lf 1062972118746890278) (lf 16040960235) (lf 16040960235)) (node (lf 3490065) (lf 7748380189865518874644) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2885787659) (lf 3162443) (lf 9002812842170206535722) (lf 2885787659)) (node (lf 1351139264859291660) (lf 131948912214040) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 133605361377491) (lf 927843784262795322) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 118761349439570) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187981) (lf 3187075) (lf 1062968271664152632) (lf 1187981)) (node (lf 31339772796967) (lf 900805693824106524) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555816989) (lf 1135039055815114836) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238713) (lf 8560054936911655288840) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3959644179) (lf 6862999522521609830416) (lf 3959644179) (lf 3959644179)) (node (lf 35738222026805) (lf 105559559241772) (lf 35738222026805) (lf 35738222026805)) (node (lf 2007269) (lf 122610043158540) (lf 2007269) (lf 2007269)) (node (lf 909407) (lf 9002776796880513089548) (lf 909407) (lf 909407))) (node (node (lf 1826959) (lf 119852807585816) (lf 1826959) (lf 1826959)) (node (lf 1646665) (lf 837768493180338228) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 1004411580500721714) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490077) (lf 8560090972305744085012) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 872488965) (lf 3440943) (lf 8707773011286746021908) (lf 872488965)) (node (lf 15369412741) (lf 963869282075574296) (lf 15369412741) (lf 15369412741)) (node (lf 120410416439435) (lf 1080962874132299828) (lf 120410416439435) (lf 120410416439435)) (node (lf 110620845065368920025317422) (lf 122610043519032) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 24740957921293) (lf 3539287) (lf 828760191998033970) (lf 24740957921293)) (node (lf 16107700398) (lf 864776894657429532) (lf 16107700398) (lf 16107700398)) (node (lf 103367511432038389123694614) (lf 1080969471202066496) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905641320629) (lf 1099000919389798492) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15944596496403) (lf 5637505059) (lf 1098999263142838332) (lf 15944596496403)) (node (lf 35737953558581) (lf 9298239962830412316700) (lf 35737953558581) (lf 35737953558581)) (node (lf 138553297944732) (lf 860280996443275272) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980599003) (lf 1062924286098374664) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569877) (lf 7379562399781945344016) (lf 51131384569877) (lf 51131384569877)) (node (lf 95507501207548606221221916) (lf 1080981565829988396) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1908841) (lf 909808494965243924) (lf 1908841) (lf 1908841)) (node (lf 8658034801) (lf 990868890009960460) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 9003074038853966594068) (lf 2617368583)) (node (lf 7046897703) (lf 900822184887795736) (lf 7046897703) (lf 7046897703)) (node (lf 12322920488879339945998) (lf 864791190456238134) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723052) (lf 129749620613180) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154255887) (lf 3260771) (lf 8560235103986494619698) (lf 3154255887)) (node (lf 837769598330101906) (lf 7084360458003596869660) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16644776150) (lf 963880277863219272) (lf 16644776150) (lf 16644776150)) (node (lf 16712130803) (lf 972854494452875272) (lf 16712130803) (lf 16712130803))) (node (node (lf 98966516703378) (lf 1080943082922508304) (lf 8560280153176907939914) (lf 98966516703378)) (node (lf 4362543129) (lf 900818886352863276) (lf 4362543129) (lf 4362543129)) (node (lf 843877) (lf 1004423672310235144) (lf 843877) (lf 843877)) (node (lf 68726792364093) (lf 8707854069482969071624) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117288054694580748428) (lf 981863890047156240) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 11806492703664705601568) (lf 8855256906177794457646) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9150666052579048063176) (lf 1004403883113906214) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3219847) (lf 1044953870201847820) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1677860873) (lf 3195205) (lf 8707773021182350671910) (lf 1677860873)) (node (lf 129204361715851) (lf 109957605818392) (lf 129204361715851) (lf 129204361715851)) (node (lf 16107765904) (lf 9298239977124063477814) (lf 16107765904) (lf 16107765904)) (node (lf 2105585) (lf 118760812568650) (lf 2105585) (lf 2105585))) (node (node (lf 1224988445433233416) (lf 3424627) (lf 972886383511781432) (lf 1224988445433233416)) (node (lf 12416622771) (lf 837755299040804892) (lf 12416622771) (lf 12416622771)) (node (lf 120410684874907) (lf 9150666037728258162766) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259417144) (lf 9002677715489687502856) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 18143619751945) (lf 864770297587662864) (lf 1099005866923688040) (lf 18143619751945)) (node (lf 67624059232307) (lf 864793387331960876) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876069) (lf 828739303625916428) (lf 1876069) (lf 1876069)) (node (lf 1153060609606975708) (lf 9002677717688710758412) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319063) (lf 1080949679992307736) (lf 1319063) (lf 1319063)) (node (lf 12027736546106405347334) (lf 1135002771931168814) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16040943819) (lf 122606955495466) (lf 16040943819) (lf 16040943819)) (node (lf 3277077) (lf 8707610881700160389140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9597722763) (lf 3342667) (lf 8707691958588081111082) (lf 9597722763)) (node (lf 61026049777679) (lf 1080981565829988376) (lf 61026049777679) (lf 61026049777679)) (node (lf 1089988771729391762) (lf 981886979791339578) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 1044957723190165586) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 3416479) (lf 9003056044246666379320) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 927827291588378652) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869853) (lf 1117012562409160794) (lf 6241869853) (lf 6241869853)) (node (lf 141303956054201) (lf 7453286321284087955464) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537361547) (lf 810727103401459728) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504365) (lf 981894675969933356) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047274567) (lf 1044957718492545036) (lf 7047274567) (lf 7047274567)) (node (lf 2105583) (lf 972875385442549772) (lf 2105583) (lf 2105583))) (node (node (lf 2214830097) (lf 138546786959384) (lf 2214830097) (lf 2214830097)) (node (lf 7047028745) (lf 864790090139303988) (lf 7047028745) (lf 7047028745)) (node (lf 110016824881924623630630956) (lf 118759201955890) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3490079) (lf 7453313349478921994260) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p35220 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x89294ac5912326003411c529384020dec948c173034d03260c580c903f14a3e3d0852b250e118c45088a3121223fc45688990a72072c24d528d8f42141c93d928b840622e40d387f990b61fe2944c20f24d14a1e0bd871908c61332942c72106e1097612e83708a7b149c29e44bb8a6212ea941c5910b894a061448237002a098293fc6230c42157293ec8b111db23bc476527b8a4e080c2838538a4f30d141978341145549d678e8ec303363b6a76cd2751db2067c0d08eac9db33b640cd8ec0a4ef16442e052759d9e3adc0ce8f1a9f6b10b421c8fb4a4e7209c42e514fa072122c8a75263805204c4830d23307a511fe33f847e9887310c9314c6d98da2bc4571837915593f867f0848b20c149c66da848b1d09444e80a848b222511fe08d847ea4df29e402f89b8a4db14442818b18a4d7104c22183f4a4d3149c3d4853923da4602636cc6d16f60dec5b55267951a017c4e1437387620dca932c02f008e01a2407c84d101d310e19f832d1885498e51c832714ad49860888480a4bf495492c525d805a04f492dc01700d1096e29884be83130b1c00d825b03120dd292cc0470471495e297853108f549562cc85950f250ac610e82b098db0e141c88c6ca4a70f3c088847ea4a31c841b951c98f5a47221e4c7af0791493e1e7847ea49b28b41938a4aa49715d4112406f805a01ba8cec5910469206e8ce881aa49302fc143437587620dd2923c3b10e420dd2922c1810385490e2f3808f04cd4906317862b0ab948fe10d807704ad44a61ff83fb225148f64f08941013e27f291dcf8f02c63d5a7d7cfaf247610b47e3523b88563eba7d9c3ff0aca0f4a7d7cfb3086a3eba91cc7850ef61c2a432c21b00fa095a3f0c8ab10c9196e45587e08c97196c3258792a46f00cc1105235806608a2919c8670fc721343f15231886a10dc762472d8aaa155c396522f8a9e154439651838b36460a916c12b034d48ae3d78760a45318641d680bf0509489e47e88ff11a50efe3cd83a7041e0e4c1df52258c3217dc31f43bd8f3a0ef229dc5270f4a14ea911c2f1242d488641387dca43f02dc3d58792a43b0f2c299853107e91bae37586fd0f25209e47b8826a43717e42fa8baaa4330bac90bc035044d485608d848285fb0eac17e51e7874e479a909c053052208da908c0850845483e0c1817f08454836298860f003605f40fc520b9212206a904c5270a760694903c8af0fe323fc3f852058d72478a901c7a50a4e185c22086412403467444140b78e3a1c6c2ae40b38166003c05b51ff810a10928fec5e308421c8c2ae51fb875e0f2237bc56f0dee17028fcc1d301c147de38f85170ec12cbe4b28295165d47d60ba84cea3e7186432051f18c3208b414351ef810a109a8f6c857116b22dc45a51eb8ae247a60198224a3cf083c1e051e3875608b430c828703aa0bfa8ebc71902f60d828e6c3b10e5247263108792a38f14bc1d8872b0f25071e33f811b058507160e281dd038d43e6169849521d7040c09947bb8f76471a86fd1d91f1d1eee8eb8f0d00461eec8f190e28e1b1c843c947098e1a1df43844869912e24243f247bb8aee43e48e491d71e1a0ffc875885d0f7621a42a9854f21bd43ae2af85530a9e0f4c247848921d6109a8e4d1cd239147968cd885ca3c710b48e451d7a39247348eb44938e72124c34c51e1885e438a8eac02b23a9475e8eb802f23bf03ec03451dd81e201a28edc43921ed476613890d4a3af15d487b800d08723e3c8eac0f10161474e43088c991d223228e8c6350541473e39d8698a39b10b421c90e3010a3e3a86fc425087a110c86f857f238700f41ef50f38056470a875d0f309a243aa3e2c7c511c61a628e5c6cf02ae0c5a8e4c57521ed471e2b890f4a38b0054007806ca38703c403551c1891a041409951bf8d9e055c25947df919e1f7a8dec6e30dde1e4a8ddc1490d6e05b436f91b98fda22dc47951b78756051c35c82ff236b1b7c419890911d546ce38f84e8828715c4111413f8286004409f4073810602b2038c073001a01c28d8c40d0b7e46be37486fb0f2546a61e691a8a35b0c1c8d5c04f047104ee8d1813aa353179c0478424a34f40541768ffca33f1ca41b84007800e00148cf51a581060a2413251a3821a042c0fc47658a6618c422647638ec61dec3b251a180a2006a8bec2e922f9467e33382b090df22ac437519d9212234243bc8f710ed466e3dd8868918b043c0a0480791ee201a448c7c511211efe3df88c4a333044409e5197803204f2415c7c5105521ae3df886aa32b0bac11051938ae2089243ec65d0b851f263e4887ca32320a4404c8e91011463e104852700be14ec8c6c0e5231722cc3eac8d90fa9183e0a881550035182e307854f0c1546260a9814f0035461e38f818309d1461605f80e2a307014c11c48fb907a242447d5181874e0efa359c09f01b51ab635985510d5945fe8bf9181067a0c945155181a2fe310c1918a56a2ff0cdc18f83351471319e1bf8c66a2fb043c33a82c2a2f7077c0f381c2a2f310dc21790e4a2ef05fc0c18426a2eb10bc21c90e8a2e71e0c3c081b1036e07e28b8c1e103d2070a7cfcf9f1f4610dc88e4f9f887210d47cf4f2387f20ffc791516f8f061dec0c083728ab7043c00d855b058945b6025804f03f13ef67de8fc1086e45627dec439086a3ef28b5c20f0779) (ReplayFast.packedGroup 6 0x1e749a0d1810e8e233c428487590ea22ca99fc06101c54cf60a2811d02cd4cee973863ea673083403093378a7a4adc0b6533582da1fa43e9533380c20394998d18b0a794cbe90587cea65b1c6420b84cea6574b940b65329a3120c62993c0c708814c9628692faa6471cac2765321824e05a297dc203013e4afc97d88b303a61f54070531f82e6143410188af0fe202840d452f78c2e4bda98ec55105854c6e01880aea6334bb431f49058e8e1fe63fc8904a62f05ec26740db83a6036a98ac14902d94c4e3ce9180a62315d411144eb830613aa986c59b07e54bee10192faa5c71e6498692be91ef1c4c47b8619049e2344905883d25c60a123f7d20b0509190e3f788a88c7b190c3b5863ca61f0804985530d915e22cc46788d726114c2e3d39180a6131d1c3b8863ea60f18641278284a60b1f5c42b4c218a063082981c20f0f524604980c85725ff22d429e52fd805e089a97dd2bf240e06a297cd2c1116a208a97bc0c1087d4bd63ea80e2a5e705cc0d452f1810a02d2977c1a9240e4b02976c85911b94bae3dc885ca5d3029c2fc827aa5cf4b7c29e52e58fda215a971c1d306c54b8630b8640a5bf22d446d52dd91061f3a96dc0fb00e14b662d791f2a5af187414352d581c61f6432052d381ca1f543fa52d19122218a967d2c1259b1d1c965c8cf115d4b2695f92c7a316038a484c14912114b160608c18a58722d4960528f806a15c411352878306309a93cc05f013e03928c6c20d01464634960526b808601140fc52498f8e1ff2912c56d0b8148268fc81a8a40b463495f48c183b623028fec0e10c7e1f663ec88dca3eb00ac05691c9802a01a28dbc56b255945ae1f284b4a1f303040714fb3805e0882621c79b12231434960490f91ae18fa486c8451171242e08d867f058924263f4816c920f0f3493548ff8d6e4a3a47ec203241123e619792048a731e8429c48f78f324892477c331236d124e2b38492819314bc06448e98a524a1a12ec3b504b9238e0118fb291bf1c748e448d9875a49221ded27918850e9e1d383bc916f14a48fa48ab879a47f2453c02921f10f061d383c0850b0eb414242538436094a12bc21b04ad096610d825884ab086c12a42ff87560bfa143c3ad050d0a061d6828085f70eac17d42f987560be2141c3ad0505094610d82508567087415942af843a0aba42dc3a722d50eee1d383ba87730e9c1dc44cb8a52132a267c529099d10fe296843e8ff7216c3fd410990b6042242cc85b10b1211642d88449077216c41d482590b6209240cc85b10311fbe42d87ee8fb3216c3ec41db916e076a3fbc8b70fed222645b8888909b22dc45347d7916e1f5a3f6c8b70fd9002e426800a90972134425482f909a20ba3e3c8ab0f8d235e46c88d6910f2364443487591b221d2410c8d91041205646c88148cdb23bc336489591de225244dc8ef113521ce4778872919f23fc47e48a391fe228a440c8ff110120fe47f883e902723fc40948bd921222f23e5c9090f95228648488a0912f242444b48839212220a41ec909107920ce4848832919b233c471487991d221e230fc8f90c3d200647b88008f7323dc3dc488b91ee222a3bcc9110ef1230e48587789183243c3bc48bf921a1de245ec9070ef119b646f866c8c3f233430f454b917e152a45dc8bd0a95200645d854a8fff230c2a547fd9182152a0edc7ff03b51fee40081da8fb71ff40ed47cb8ff6076a084c7db0211002e3e5800a8f8f1f1c00547c38f86002a3e0c7c100151ef63de800a8f731ee4005436587520d921b0c3a906c10d8e1d48362899b14a4266449b8a56126a24fc52b093d1276295849c888314b422052c18a4e14e229ac5270a6914de2938536a36714bc8d95293841e4a4a942c3b125090f261d783c8a4a30ec49285261879e498295fc20d0a75479e3d491e690cb1754432520f879a483a908c3cd2421485633f9214a3df0f348f751d78752475a8ffc3cd23fd467e1d8919ea30f145c8c35195806a4652149c3b505251136299844c89cb14bc2724429879a10a2211c3cd084510861e68420862b0ecc18a431987660c6218dc3b3063511ee1e7847a86e30ec41b8436f87620dba241c3cf090511f61e7847c87e70f2c1f944b78a6212da25ac531096912ce29884b286270ecc189431787660c5a1fac3cb07e90fc61e583f087db0f2c1f643ef87960fba212c3cd0849109e1e6842689030f3c24044af8a6212ba258c531096113b629784ec89d314bc27444e78a5e139a275c52f09d545de1e691768aa70f2c2a952bd8aea47a292bc3cf24ad488e2bb9222a37f14c48df51cb8766472a95dc1030562488409952b982d24ade45887e991de1fa2359c1ff013e1acc0e981a2a56b460c11c85910825484e2cd9212a0cf3f6483352b380520f4a958d061026520164778804913b22dc44e483591de20d2957c18103794ab634b92ab87a64aa63f088e49fc3040c9314fd79fae3f82953c28b254b021c13252a38146463a950c1bd0306146294fc65b11c94a7630086030ab946ce0c591b2a537011c02984128aa7014c2cd83f481a7034c068801a8027004c2a98224a527149c3d48538a49b1ea4283812724f6481c9495023891212548114c3998720cfc92652998e3e145c3af4c3994960cb461c447f879e11fa7ecc4951fb13f5e24484951fad4a5e01792590a9a)) (q (ReplayFast.packedGroup 6 0x20c130540587fa15fca01c03d07c1500625084090b1e0fca9fdc66b020e11c21a8d34727f636e4a07940307660ebc6ec83511b1650240148495280a2fa433382b1105a209c32d88e102621a5c1a19400a80b4fec1698db886a337641d883b3075e4e2c01a94071b72089c16685711b7a50141a8540f8abe088aa01c3b3075e0d3ca01540d8cce1a5aa04c3b1076603fc08182bf1b71500ea0183af281236f2a05c67324c15026193832d142d501e6ec83b3075e00d411385711ba250144c283510daa36f2a02c78307661e441d7834f0e09500e9fd8db907660ebca018dd9059a5002a01d3fb1b720ecc1d792231b160b2ca00c34f1b794ffe01793fd8aee089a9fdc3b107660b0415f93f98aa24fde0088226a7eb0ecc1da804704654fce1c783a6917b0ea438988bc8cf319f433c47478e261d1a9b4c0c726d146860fc811523414fc610493ef82d21fa4458853ca7db063439584e8a5971e6c9655305a60a0f029f5c1730e260d829f4c6cd0635064e0ff88ad11661f2c3ea819301b92ede1068bb6a7cf083429e53e58d7a053417f53e3873a093c9a453e182921adc24d53df906a21029eec515120b0e2448253db916222cc47688d70dbe1dd431c53d9907622e29ebd18900360adc18b53d58c2e18fa9e8d3d124362e9a487c203121d4ef619893bca7a70cc40a386b905fd4f4690d85fd1a0d4f3e2d690fca79b1adc9df88f3116a227429e93cb8396126a9e4c5ad25c14f1e2fb874aa78b055c25b53c38e224b3a9e0c20902d94efe35b86da96ab051c0a48b54a77b051c9d453bb82fa06f28a0cfaf085e10e48a04115823204540fc53b9a27610bc7e053b78bf217d45d853b58b5e10029d9c9ff0bea27ea9d8c5f915254ebe284850b13c54eb6284850b0a062c3a9d5c9f30a0e272a9d4c7a1266f082499b53418f3a1c4427e9340a74f0ec40c081f8a74b06041ba53a380c24b129d0d2a90d214e0e0a69382a73f0b9490b539d81064e6e2ee8264a62f1c6498b5399830249429c0c6750d5d310e0f492a706e9243e0b9871909ee0d8c9c081a88b9314542fa87990406310c48792ce8b8f171c2a685c8a6db1e64106850526d948260ff87d70fee48229cbcc43272b462c0704b498f4a08345a45331841a4b4e99880e283474b4c0d1539380c205b29c8c1d106c54e3e1018c42a71b1c443a34887910e22ca8ebc2a923ad4e2e08782bea713055c25a53878a0a4b8a965d2c125961d12967c79b259d4e160c081c0a7071af417e47db8fb605b296ed2dd01c54e063fb8842920b05cc389890503511f6e3f487daa5c717dc971490f91661dc4487537f900a09220bbc17706c14df699583c0a6f7446424a900ca6f349ac0345377a5964b029bac7e910a60f029afc59707e54d562a785590d5d4d1e2bb8222a50f0884111800f24d3153c1324c33913622c2615c71d04cd30962b786ae9833049c0d24c09a3164d4a451c8a3115d213642684ce97f308145f7c05f01c52ede06080e09693185c06091fc959317d49ad4a27912e22b429e4985930a289c6158299053630241078b49130a289c6159347159249a41c98c3306f22fe40c09247049a1eb43d4845318322edc30e80c717de02a413282850c02208c61292c2a4d34c0c6154bef930a084461587a9250e4b0493488ad2416220c5f753478a160e449344c278ae217125f7c9850422289c2298c19018e4dac9b38bef184e093428b818318660df49aa8bf8a41b02ac9064c2f82e64d1a513cc2b144e30ba9acc61923e2206c31f4c2f985e30ac3d2898526b22b2410880f7250e4b0445988d7169217e431f863d0c2e3064228935ea6e705f40bf801aa6b34dcc604850b26b14dce3d28985042a4dcc56480f7052a2edc5a486190bf218fc46d88b525824a1e27784f3250d4dce3d2850b258222cc46b8295176e2d2430c85f90c7d289e1048a26a68f0e249a352c5828e05b294cc1830385242602f890898434a640e0867324a530460fc830d05252fbe92281c317f205c40c18c2726d64cb4442c8a3110926165f7898518560834610865f0cae2d240518c2526e62edc14b8c090f524b048c688b300c61f5460880e1089e4b129b9c20d017e03843e787d5241622cc960876b0f360a14619824d049e2fe49b8c181248d309628484f3186647dc6134c219856117422f82a101aa18c45a48c2f184217e44c280a30f4a083495f88b1115e22cc44d88810faa235c21d80e10c7e10540ea8775089a0f541f2849d18494d8e29e92b702dd48a630c80bf115a22cc90587d511ae48a49b180e0a6df1df43c28760a6db4d3495f46c78d8e1e4a9b5c41726d3187421f46798cf21e4a9b3c61d05094d961099244a6c709bc31f42698bca09a29b0c72906e94a1e94381c2a6bf16bc608424b8b5e092a9aec39d1f454d6e05f861923f94d5e0b9837b03514c4e1ca931297df261456480a103fe30ac2859357185e197c3268bef18124d66934839116912fbe0ff83af052e2edc5a480bf01c21f3c3ea920b1166310c9608c330ed60a1446c824d049e08b45fc8bef0e42491c1b881dd03da0f241828792a6af028428587a5231e289a98fc389263d4d563958374a6a702fc07053518f1a0a4a9a7c79b25814d3645988d70faa22b490580bf0c3247cc46c824101c54d2e277922aa69305cc9a3c71306c54d162ee8262a687) (q (ReplayFast.packedGroup 6 0x39fe2178e649cdb14c429985810afe373c2a98e54806f00dc29885330aa60fbc6e78407007634fa711c7a51afe14da704c531081e12f26d6c3f7097935fe96f863e9a871efc2d94a678cea043c17482c493b714bc2999210917f23b445f40c59d16299c4ed80c50a6212fc37c8e231afe36b40b1840f1a8535fe91180c494cf14c425e8e8a818b14c42978ea5297e15ac0628e6d1d4610ac2178e991afe299c28d8519032206ec3978dad0052503c4548e7f079e485492b8e090cc2533a454c66529964702452c8910f85211610487a1258219a693e86de807f199c3f1856b05a6229c08186990d2e07f40ba866905660ac428084cd0712051c45288a9106a21143fd93d3007e4d22a6ec14904121e6ca6dd2b9258153661a291baa9af153c13354d580924872533c4950912299c6d654d38f121e0429794d18eba14623e2c7c510c5511e2a69446a81f0b24a0754cf85a614bc24a85190a361cbc0c8856b0d324a7c45354c78a5e14cc04785e70851531633a82c4a97b1cbc28e4a67a96639fa4edca670e5e276c544c52f0a31299e5338ea3018b52fc2168e6c8187030c06287b894cf53144ed852f14ce2a243ac8ea5296629cc2448e7e94cf52a473694c514ce14cca5994bd08c639faa62c52f0a6652a473694c51512105c53754c59b5a52a473689db0a5e14cc3ac8ea5092a29cca5ec41714c9276e4ed8e990a5e52f474c852f298a2a12a5ec4f5298d48d62bb923493b73a6429789db151252f454754c98a6214bca584e3b8a6214bc29983ed07de155400a842893b753243c4878103ca07b43b089db281e070a4edc9db299204fa4edce3b1d3207940f6852f1b5a07040cf89dd09e6276aa64c7890f0253243af54cd8262532e94f8698a99314c435284bf1d15531e2828a72a98b13e453a54bd89e229eaa5dc6750d614d9e06393668817102ca524a67a976299ca5e54c38a6229c2a60c1050cca4922a5fc52f0a664844a5494bd9afe10e475154b9a5be1902533c5330a62299c2978a7d295252e2a5dc5330a62299c2978a7d242252e620b8e6ca96f011c01691de9ad335a46bf54b38a6214bca5b54ad8ce6495a6b4cd651ad21594a568d6129664c42a5bc11108f952d636984bea9670b2417582ed05be354c6c48d5d00521254a37c66702060f4c42e886710c6209c3f1946ea9630f3c90a54af8aea4bf2a56c2431a2a52ae017924aa42f15d490b54a98a5e14cca53c5db084135a6298853307ee0ffc1fc8d151ad2529602483eea9471e6c3a54b07961e13d458354a18e5606341ba40078ad6238447288270fc2001c1e946698cd21c4c159530d80a64c32a4fc5270a0a1a2429c949da4fa1b6aa4dc7b10e151c363d6870ca4434884159549986b6099aa4bc7010b89525616d819b2381139638f84e4a927177430454918cae1822a47c5db084952362f38426a903146c291871f29021d72a45c5190306148aa44c5190a46521e0c184eca90b197c3c99483898a1b0c25e54818f5613128e1c57f07fa470aa3fc301047151f6390875ca8f71e143be94798d521d729e2c6cf278951de2a7854d08860fc4a3ac01508494e061749380a8e7006405a54718ce61344930546f919a51b615988a707121a62a35c019016151a607b80b2a8cf041c3358472a8cb1d642b986b08013002415954098ae65022a31c6f90d5d518637c86aca8bf216447a48cb919a232a3ffc2b3105e1ffa424c86f10912b361168acca8bb23d442c83c0a8b71e8c1e0403f843201e401f800aa8b3153c2ac86aaa8af1ee43ee54558886116aa29c16328a551461d883b328a14e2e1d883b305ca4e2aa29c3ff24c5514633a82e70581513e00a80b0a89b155c2a885c4a84b00aca12544b8022006405751cf891a19948e746438c8605b2001c35d000550b61d983af06ad0d46a168350a89321bc3fe544586620d0c5a7542d87660ed4a1642298aee0bc4114542da85a5112a23c5550c1951161d983b50466510e0068224a8831554302543f820e1ee2a1ec5730d561564302543b805a103c0355439a37205a2a1bc32718a150d62b987590d5550ce268847a9fc312547f05431801a005c0a0542f87620ecc1da8233002e0b1c2ab8234a85b153411a542b8ba2200297fc555084920e697f88388f7b21ac3de5429925e0cac49954278bb647baa12c06b2847005405754218d4a1312a0fc44323510f6e2bf83daa83b13448f7541b80920fcaa0cc4a10979505e328860aa82b20e43f68168a80f134428d4dd98ce61aaa6e8c3b10766370608d867f058d36f62ed86048007000c002825723220aca290c4d10a412096658833118811de630c8283104a1de21a8d41306a136e62bb82249b6f0ec41da94069b17098c1308d558a9e003c11243519aaa36e46de83510762078c0f583b3075e37046db8dd105e2362c0de819b15362a7454f832b06fa31b43528aae9ba335546e08db71b7236f40f181eb07660ebc6e88d8b037a066c54d8327153d37466ec8d551b6e36e46de87830f2200d48c98dd10e0a1b54a0a89fc9b6f09c41358db6a82b0ecc1d78dd396f60ca45ad4db986a20bb416f82eb1b8237646dc8d8b282635540cd866702060d4416488a70fba209c159843906ba36de6e993451b6d504e1da83af01ee0a729a2c3b1076a4d12a08c6750581503e2ba9234a81319cc3ac86b0a80f) (ReplayFast.packedGroup 6 0x4141e9885d10ce209c3f18d1d1a5e4ffc6e182c91bea248c6ae4d2f9a5a345416a89229a3b041433582cb24c60cb41584d0d9952227c71d816107f215942cf8d6107fa0094205810507a6219c3f185771c2a066c09982c90445248e0cd8132913f38eca568d71113e169c70d489f8b3e0ff4012816107f2159420583d310ce1f8c1218d3727fe370c1648e2f1bf6066c87545258aee1492205c59f113e0474298852f124612549388ddb1d2a11f492b8011002e155c2a8840b044d248e24a8db31d29227e24594ad0aee169c12d8e1b048634da2d3c5770afb0bb411145478aee0bb4a3145018aee096e017822482f31d7428e41618aca167c114825b1b9605e469783ff0b3e08a401087810a621e3c25f86d30a02396c382816105920b7c95686671a3905862a392ad124605822a3c2db1b39149617682268a0305e469786f90b4d05e60bc8dc508e303ec9324179880e31820b0c5310a5e19943338d8d242a3472096c827043a200415985cb2931048617693fe80f7011c01591dc80b3167c2bc85810afe016469794d5045216042bf80591a5e0584164857925fa4ffc2a88e5b05b20b4c6a98d1d1b8a0c04161801728fd01662cf82290afe16046da8e5b07fe008c0b0853f0a8a14bc24a82d307a62174433886311161f8c4668d1d2992363402c8105025a11cc0c885a50d221cbc280851f1cd901662c0857f1b6a396c0b082d31a3a53246c683ff004614fc24a83d310ba222c2a2812108e6057c2bf85811b6a396c0b082db092a048403d8d0d02b614942be854507fe008c29f83d310ba222c1698d1d29923634238849d113e1fec2a3817900b21ee268ec5310a66347203dc3ff004614fc1e9885d0a8e00e43dc807900f6371ca638dde9b6b15fc2c08dcb195215fc2c085a78486354a205c239069212fa0b0c57f0b02102c0b0825b892a122c6da8e5a82c305842bf85811b96169c72d86f904b6372a2d3c40b0052169a687c02907a62174413810305624f4c9314d0d8a6214cc68785531a19169e29f85450b4e16949564db5a95a36320b0c57f0b0205846e54d1d9bee154c6dd41618b0215fc6a9853f1a3a53240b08d2f08163634082848b28a5363629885331b92154c726440b8b3e08a20b0cd1d299216042bf8d530a7e15143c085310f1e167c2058e4d1b6a36346df848b02c2396c38286d509860fdc95641619a3a15fc6da8d8d0b02354ca64857f081639342458dbf020a343c2be853f0a8a151c292940f07ee0f4c931885d10ce05840ae888b0fc611cc2388133093a05d444f87fb01860b9c2998c149b8715dc17392fc9b7f167c01482289a3b16042bf8d531b6a363468e8dc503e61e3c18b857924b216042bf8d53048634ba68ec5810a7e15e4298852f0a66154c1f6921d081636ec68e83f7002e040c0b19263091611f46e44d2f8a6214cc69785531a3936d62cf8ba5823a2e926d9c7810a621e3c38284be9b3b38a429885330aa6370a6a9c5310a66385c2a98dbe9a8f043c01881409a07020c1324ca98df2096a630c5310a665292264c5330cae3182114c4c91c762e942648229257a36ca114c5eb29a608a2630c0f708b92e9611484c90e7f06ec6ce44c984520ff46a984c91ad2534a264cd470f021e3c91187050991158610692048993096c6bb448784361584a1542298f121e047088761174a3844243803504521324755873f1d3d132626487390e7a3902264ce9d0e7638e2243cba5006a38441fe80c50f021e3c11491950e0a121c6bd8e9d1d3e388436a8bb1099247a42a791a51bca09b471c44c99c4207cc3c783191b9e318417b8e05021e0b9498e939e890f1e043c780350452465438280c51b6a32a4a598d03090e538c68484f119f1121e26480c5090e276c73a44878daa121c67c4d039c36276c2648e18995307948ca878123f600d4114852f1a0632a4a5994e3068238942438cec9b6b07940f6852f1b1235840e186d51a12340c27b8b209b23043c17282c50aa2089a5d2cdab1c2236cc7248db50e721e243c0875b07fa354c0198dab1b660ff46a981e503da07046cc8ba504da364472cc0f700e52e962978ba5155d39261fe8d531c7700cc6dc4e1187fa538495e8d529bd3041c33587fe9baf00d411243fd9c9252a421c83fc9a8f15dc90c473f8e7e39121fec0c51b660ff42b18e1087fb03147248db329663a0ca638de907fa351c29785330842172c2a780271bae21741e984891c23488c7554dd784362004335939f1c21351e29885330b0215fc6eb43fd87ee38ec72c83fd1a8e38247484ba5975613dc5d254e5820e0aca6a1cd4310bd53460c8851a8b47168c40054bd832252f26ebce590aa6375aa67c1f30f0207943c782e523f60c5c1de4e49a9ca533ca688e48a9cf2c3404f89b8a9a31e243c0852f006a08a4a6854e5a9c2533aa71ce850daa386aa70c0352495519633a82e928c9537e10787a9078247b4949446b8f7211ac40054cfa99e3922a5fc1e503da52faa67c1e503da024ca5fc1bd1b3b14bc28d4d8d8a6214cc2c0857f1b1a154c6ce4ceb99d633c427b8b0ca81f14c425e4e7f9d2a1b5470f4e49886e39fa6e3c5310a6616042bf8dc70aa639229a4c40f25b53a963f2816c881714c4299840a9d47003c1334e9981824cc2745c5752431372e29885331b96154c7284e5b8a6214cc6ed85531cb5)))) (q (q (ReplayFast.packedGroup 6 0x2a7654e8a9906f62cea54ec38d06ee2a72ad0c317062a054c11b559f8f3604942869594834f144c0d3559d880612da6f4c21d1bd148b60b983812459536e10481290a0a536aacdc5d70c0d56660c082b506e5565e93e86dcab2b07f496088b1115e1fa43f89511aa2205a2ac9c7870efe1d72ac8c5d70c1137163168dc4ab1f2aac1ca8baeab1b141c09385372b174adc0b3547fa8fe442aac4c39b153d561e87b84391f1d50e6094868d28715616176875ca88b00c409e43cf879e0f2c2574dd3a88a374aac1c1b30169560615c8316a7df0caca6952b98412049c95c927a8f7f05243df93bf091a4fbaabfc71902f61332abed4d513ce27cc09589caaaf7183c25a46e1a06210e47ab46dd8dc21da436e557983061202abac79b2ae934760538d1ca93b1e843468503293955de347812b092d55d628485349a5f34bc29b5545896a55142574885a63a2214992557389da079c25b4e6d828e39b2558c129024e2ac2ab8c209028e5562ab7c1730fe234da3fcc6890d1628720d3c7450ff2069aab6c68f13094dde9bb8746aad7143c347874aaa5f029ca975293871e4a4aab4c79b266d559eab38343066e279aab3c9ed067a2cf2ab2c39515515276a4e8534aa571e5c344952aaac7029c1cb81250a1606aaab0c127035513ae28b84eaa87350e436d555f8f420e642fe868b0a121d2aaaec7a10a79556e0508aa081af006400b80d6aab34ae429b5557856a472aaaac1570635528e9bb94a2829b053424d4ac7aaae55545635557824a049c60f555582522c2aa6ad55529aa2a62aaac125024e2d0aaa9c05f277955463bf878d069a1c12945d28b2581481e1a587049a5f481c697554f8f361414960554d86860ca462e554b90d205b2aa4c50d072a4a4aaa3c147066246e4a6954998f3e5262aa2c1510901550e0a39336aa830ad4928553f828e3aaaa9ec20325e70e14979553b871653b241cc7a1107154e635b849c9073082441c55378f4a14f2a9ac14702d154ce3d28534a25320d417f483990724f4a791d1291e4554c61cb8aeeaa5f04940d5552d8d720cc436f552b8a1e1d2aa94c5091735549e3d49336aa4b045c0fc51b9a37205b2a91d1751f2a10b47c555219e863cb42198ec2aa3f0e3494943e38b120f8aa8ec18d030a1202a8dc7a102da46e436d551982ae0c62898cf4307f644c2a8bd18b01b946d68da93e4aa2b20cc17f5513a28610bc7e5505f9eda10bc82f5479a2ba10e47df512b9e720fec89541ad8e02171a0d5c1ab039206b20b7c7870efe51e20b5c16f039605aaa88c1d1034d543e52a833d196154361a28a54aa17242c18d55098f4219a240cc81911b9541e0298236aa0b1be41ac4f458d164efa791cf231e6d3ca679483f91e89540e02884a907e5540610486b9028e1e8429e88b129ff1fa441a88ed1d5605a416986daa9fb38e481e54fb82522682460c6b9028e2302a7cc7a129ef082429e5423801a508aa76c20f29d953d619589e890eb21d429e54f38bea2d2aa78c3d7093953be0948168a5274a4c8f6885aa9db1ea4980885aa9d71b548b054e996862e6c3458b98a9c709047ef46698cd214f2a6ac1291549534e35c86de85c30b840de549fa4fa14f245fc8bf0dbd526631c86df11da2352a4ac8d70c713e6e2168f9aa8ff10bc7d15463810602c2a2bd4570265514e347868d1761451e8a3842f1f9d50ae10881bca81f11148ff53ff8052125433391b6a7eb052499b53eb80920fc29e3c66702060aca44fc103113d4f0e00a8264a74715442a6830128fe005c163484d8f3a2132454c48d11514d8e1049362a6670814999527983fe49e2474c4f111d1473e16d91cea7131e5ca4f536b89ea4f0a9abc799278d4d0610293a291ef0e1c47b525fa7ea497a72dc58b1cb5370e1068dc29aa713dc6a945b38aca16ca386c3b10e194cb60129494a64b031c9b5531d82f64cb2989c39d264914e62938538a3e30eb48f8530f87224c3a956c38927d54966100931284bb1ca412e485b8f52216a90ec02f2325461e2979186a42b174412a520589a2109a8eec02d028146963679388a1d7162c2c687929d571ae417e4e838032004407a81b9015d39d60c184e89cdb019419693c09cb7175c2b6855c9c9b164c1f84e49809a07e2065c211019607e271cc48f092a40d2714c2e10381388633c82c49c3314cc06781f89c2f081c0b44e118796166c05b4df78402082c10389289b9f10d421691069b9337246e78bff024a293a6e7c12b024e285a6e4c9d1157e04a45754dc78bce023c28b84269b8b18a42ae4dc3817e4e5495f4dbf8bee1e6431f4dbb8182185c2204db5811a13642134d9d8106099a6c6c7ab0e0535c627992be909b13f4388938d2682240c0e4884c9ac3017c4b14d5d842647ea6a9c1751a5d23a647488a30a6d34de10181a69a5f080c0d44d1d84024d5a686c32b06522a32583c7a1277d289e73a94c71bd5227e33382b08f7f1e841048a2727c116ce1fc92b28817167c11485b3160e102c2b2889f02c20fe43df8e010206498c16493fe8f7f370c58345b3960e102c44f816107f2159401483d310be1efc68680590b660d140908e1e9a1b18d4583853301f61172583cb07113e34ec0b185a71c3d2c1e44f816107aa167c209840b07f2296a491cb071611227e71d889f1a1a090c0b083f90aca167c114840b0052) (ReplayFast.packedGroup 6 0x582ab47c03504415a363d293e6a8bb1e8419b945d160d16ee2dd80b6ad171eac3ad46d78f3e4f9c45888b311da235c36b96898eea1902b43c34323cd5a1628194dead071a746c656818d8612d2b3fc56b114e199ca65567d87da573c2cbc5970f250a1e0638286acf743ac2df512da25a3cea9a8d2430525206e9a8831a809b01341f742878c3218fc40d8286acf3093cb3253198c3a4da498c8286a21f443c1ff8f16acef19cc23d56758aae16fa633cc672cea2d0c1bb8b64aceb0e2c1bc8bf498cf2dc46338bfeace759cc5fd8393182559ce1c58399192959c630b930a826b185c09a54418a9a5102b37c1e9038159b62f1842091df16c4477566b8dba23cc45a94f8abfb1e7cafe550b82ae46948df91a12a1559a63d19301841e4c02b33c5b90b6a02dab32d36726d24c6644488228777102c06241358f4e4c641dd412f826a001409756638ada15542ec86eb0b815986a45942b0a45597e22291a8ac671e943cd8cb2abb716bc31e51cf8ace473a47fc4f111fd57560dd9632ab031e84aed494b840a252aa9fc79f2ba954663649580aa0f0cc4a9f53278c3a4c9a275c71f09d5503e3679518a343166ca8347ff8bbe503a1e5c3cb23411de610e87fe875b0eb43bc5359875a4d62608c3b5182159763188625053d52e6a5c95369c9b1124726562d8c8a58b2b2dc33f2cb30d0453c558b8412562ab2bcb53045a2cb2b2ac3e523494b960b692e50771454e04684df031d40f68a9848b20794aae2b58029092a4aac34d55858c9a5612b29c3411519526635c85ad293159462d688749aff1e946bf95328b2b165411a52eda5da5862b27c4c51e45593615a9284abff4f1425f5585ac7e5614b1e80132bfd592e2c596498ae2170ab23cb6d29be2e02770cef7047e3b82757cec3047e3abaaffd5ff053d3ba68358f43047e3ba2835c243047a41aaac2c7870efe5612ad9c203024e56ca827cf09209e090486c46338b26112431956458b5a584aaacc2092ab158162ba8608abbf5814aef530ba5da4c2a75cceb907f23b0a899c3ff07f644cab21c5b10b5e33d2b0acb7129be2e52976d2ed2c295906b038b78ac7f15d4ac851b3a366523ab1ec215079140068038489200158ee082848b24c558e624491b6ac6f008c8db50f1892a122c87856358cca199c7804edfac6a3b542448edeac6b12542458f34ac6700c48cc5473802251cab18c6650d3158be2858d2f840634bab16c58b2c5715b42e1416f8f0e1dfc3ae816f0d4249fab14cc9129be3312828d05121ea09047865627865628ba8a5d1610912452ab10c029092a46daaf2c67f2bc9577eb108aecab9b577c5738b6d070a318a56acad52b99374e6e989ecac4b1e1c3bf8760a9731e94a5c55dd84065772b11d20b26cd5886634838516ed577eaef839106f62d82aefcaa106f22b6261dc331187553d66e994f513f92786aef89e0ac3b1e94b0e55d38bf2585299dc7a504124ceaae6d5d32b99517e3d1945f0781587e08a847cac0f581c555837915c1577e1a195deac3b17e499d561b849e4d9aafed5370b5652e2686cd0d2bfa0d0c51a50258912409269bc17509ee34dab0cc7a70781585e35c82faac2b1e9c31f5613aa66584696f863ca6034c048f34fa987f63ea2b07c2ff2bde0a0ab06c7a5267530660fe8c18ac0b581456f83791551582e3528704ac131a94383560787220dec5b4560587220dec5b3560387220dec4f54ad5aba6081c10089dc93c32b5419489e0ac0310ec44088aeabff1e1c3bf875d02de1a84920490da71e243461755fd9a1a3162a4fc7a1293e2c1aafdc5df088a1082965c20d2bf54506344850525953ebe7d78437228157ee050850b25dd517ea2f86dcabf3242c9e251b9829246e49df49118f2e2442afbc33d2b3d57d62fa874691f723ec61755f387ca12daaf8c4ef1109576e3d195daabdf208441b55ed873632124a5c20703fa252aaf5c20f0a7957a64678740abcf545c96055e582361202adfd5bf2bca269419e8932abcb0cd419b8940ab7f26144bc8343125950a615a95bf06e50f8e02083e280d700ac0354989abca50a41a18331131157964d2894106522642af1c20d2a1144b61fd912cabc3077c18c54e58cce5392ab9c7870f1a55caaefc9d10656273aaeec1731a5d576e3cb8caeabb310ac21b8fb0abaf0e0463153778a1a4dda170c18105c20dca43ad0fd08723e4a200c8750801546e104951a85f3051c17c55d58f421e8c655554d946e0cac52a4825aa9a2092ae9c20f040608244e855d1a22a0ffc78c550faa1e301aae7c59307d9572e2a695caa1430b3c850509fa1ba3ff4169909eaaf71a343fc8a7a879f0f3cabd55cd94a607f457655cb8a9e18caae4c5df084944be1fd912eab8f020403f81f88bc3178413255c5811607e2ae1c9dd0256288a443c8872581570615a92512b7f079c18b55bd801a005405a55bb87fe3afaadcc7970a124b02a95c5fd2a5556de1a183a691f723ec3a355b5802a0fc2ad9c5072ab156c62f08262ab5f052435b9439867a50e2ad6c03300e556ae28588fca51b4ae40e88127251953fe0a386b929fd56562839594ab530aa44f555a7845a4f92a6dc79b29b556961eb853d110e4c9a949c5052525547e19b951eaa23155c2ac8632874f049c10383950a260e9c42988570fd21fdca8855a3866a261259dc86927c1)) (q (ReplayFast.packedGroup 6 0x48dc11182e1001e3e942a785750302099c3f7d12504de421a394c5ad224507260e489f285031eccb7341c984e629ec2fe8213039247ec53a87b30f6a142453c964514ed07261398a7b0bfa2824109831d039228741a39699146229e411686b90f2e1fbc520818110221ca441b882105020934a50836f0a3238a2394d3e529861ca2408c6b9045a075405f82ff126e20dc14d88d714ee1864b7247ef870e1c4c127970903a607541b193df05fd07261398a7b0bfa28241cc87ef14821c4c12791d704ea29dc40b881105361f5c41e893706c602fc05181c901c11fbe164821303020b868ca9237037909ce10983c905c228741398937052a0a6c4f98a0914ee23c430c85f923ae29046a384ef14ea1e94711863f039a1fbc46851d78c320dfc13a88111026482c41e88d3050a0a0c0e9822d06c628c43b3834b0c7616b453c427385c2287410983c901b24e7453991d7052e27cc50480bf01464a9c4788817104609cc142828126ce0dfc308822d14ca2904518853327320c1438652a7817e1f5c44480df264a018c9538a64a3af29dc1708a1d13e6084c06c939d14e60f2405185f923ae29049b88d47049a13bc13b8a75102e0834961c7a52585475e1bf827b1022204c41e88d323ae18f451885ad069629e29cec18309d6145c0e096c3038523c6126824f26e22902170c21307920c741a39699146229e435c82e1052e27cc53b879f0b5a1b7c47888d70bf218f2170d39d14121ebc10983c905c229044f9824f068e28c4116969914f20c74b858937053629dc2d686192e1b0a0c40f8805048d5c2e50482e1148227cc127822d0d720c7405f8281103e208c41a88b505fe072cae284ef0a7229d2ae2d19503894e7650487af04260f241708a4113e6093c1a38a31045a5a6453c86b9063a024c07b8937017e0a0440f8823106a1f5c17f81cb01c1021e13080872b890b86390937127320b84171939d0eb94a9e2278a5a8e53060417d82ff054e05141b9836f274e1ca49535709870e093c3898281103e207441a883f27234e4417f5707abde0bea997c22d017e186446c932f01c55c061a3940eadfb199c1ae82aeadf70d343528708ad270d2c362870aa1e3134c23d48ef8f2e23ba800d0f1200123be11688eeaa4b0ce41a28984aa2b57949e2550d82d64dd6103937489831b3c26054f5840e5a4a6e9c785096d276e4ed8dd2a76f15a42b2856b22d13a7e1a0950c9d3b2a4419f8cb0909b105c4264e7d8bf217f467b4e65a76e2eb42fe8d0a9cab15542a785c09c0b46948d0940e9bcb0ecc0a795251b571b1418b4d3fa6e606f2566c35107620ecc5664c61859e066c55e49db876e53d2334c207041624f210cc7a10b620cbc11694d30cd223ac0e59514808300d48c9403793b6031401b970118c234fa01bc04113b608a401480c500b215941e9885d006e0eec74f96fb04323994a6394a91bca121c74e40378a5e14cc01b80750846399410cc42f085a5bf2020c9db045236ac2458e7d1d3d00de4ed82290052381410c87b9006e010472a5705843601dc3dc570384820eea6bdc6171afd276eb818e6513b635eca5484391d395c0e8f5842f1af539f6a568e7c98c30fdc1fc8c611ca95bfe37a84c49b57125424496ff1b555c061fb85310a660ffc1fd80c52db63952b7fd4b31cf95bf66bd84c91d39381608281031c095bee33386651c0b3814a648e7ca9471e6ca5156f9820a1234b7bc66508e55bd610981c0a3db5a348f696189a8f4e640c092451a8e0702b79c6c3095d5bc61a691faaddf0ed43178792a5df080c97756db8b1e0fb20c5c18b2db55afe01596beaddb0b9c1b956eb95ee297c0928c0eadd315cc30256e786963572b72c5ad0c755b860c6872708fe5b82b71c18d2dc31cac1b956df89163a02b6ec6c3097245aab68c56f0d550f361e685732da15b6e0c3801aadb3599c3c956d7805a4662991c1ef096d1c9e0c693228e471c8c393855ca5a315ac9685197801e465ab6ac28923415b4e2478e86ada3176c2ae539fa73e367ab67c2e511895b36296852900fa175420d56cb8aaa18226ffd5e51bfd5b263d886c30e055b1e2508e5cad8b005c09e56c3810a00c405856c1894211ea968c48907a64b44236c5290a56199423656bf810a006a1edc52d0a560f6a619c5790b8511be294852b020a11ba24ed53718661272b5ec73b0ace17fa98cc0c7263101b6017804700d95aee34e86a31b895ad61d986c50f255366102805f29b15236047948c8b73014cb5a45b58b7216d42ae56b98d861c12a35c01128d545b68b6823a81bb075406e555b8146556ab5bca1900be25eab5ac59b07e15ace032806312595ac633c82c0ad5f017c4e956ad80be28fab55d0370856407aab6c6892ad95aa633d86770f255a9e2c88238ad4b19c43378792835307fc1ce809f03515a8e2bb86b0ad430e4c8c0569f826e04e406952d7818e4b5a70fc78103ca47ea70ece1f1c3a07e2980c7a926015a763d39300ad371b0435f855caa4f0cfca9356998f660d346ae529d8f624a7435f869d0e094c161059304ad2f1adc36f56958416017c982d30501c50aae15582fcaa4f017ca93569382921adc3d183c110a61fa444d88ed1c2e4f8424686daaa730524a9c5545a5ce47ca9c9c205272516ee2db85ba87d31c7c38d878509723634351954507d202dab48c7af069a) (q (ReplayFast.packedGroup 6 0x82448893d92a0d5b961a2834114b15b661a49556ad8715cc30456938f26137474656898eae1d443c948fb871223eab41c6a70e11588e221948eac3f147c7d742198d720862977c1730a160e1405392eea517080c27b928a880316c420052cf8a1a080c9675611897a1c2aafcc5d70bb21e4aafbc39b2bed528e3478505294557d656389df025628925f6c11b237d0c7e5f6831f06520c8c603557b8f1a1dfc385555d8d3a1a8c2ae54eba9d64572aadc7b32d250c7e512831f14a9555636186cf06a9552e3d7947c97db2fb451b833518815516818849522c13ede7db84891f85530e13282610bca0dcaa4ad4952986457c17690f4a9871254817549585d643d2a28c15707e906560ca81010265293e0c28a4e80130d740048256a7bf1d646de53c38eb25ba29dac1492a9654e29cdc8a30a694e362ee8d9c90e754dc458887327694e2e2d793458f4a5512830c20d2ab918ee3a092270c7504be830812ea5bb4b74031806512554b764b0805f13dd4b163679554a54f1344af2522585da0b9c8e5516f822a1344b0f8c61094a15648b7520384824c628ebc57124314746aad8960a2df36d40fc50878bc6135c2134e93888616e2746d6a9090138c60448447084538a626b966c9c3f16442b8887c9bfb19742e34de3801a003c97f83f09ba3110c1f84da38cba117a6b9c88b08e5351e3398c6189a21202566c495223d2ace28394de94e757e48e546498f561924b6c47838a9e156435841f586524b120f8c1f11bfa35cc6d18d47012629cc74693451bc60ec40f181eb076a38c40de819b06ba2b3455941f198c207c40fa878303c607ac1d98791075e514416f8e1d0e0e0ef2630cd731b46351c04981e303d638c40de8c61033637f4a288dd11d26408c16d8ac298c329cc7468e31268a378c1ae8d731b46351c04983b103c607ac71881bd18c135ce5398e8d242e351c5398e8d268a378c718826b271637f41ae835103e20ec40fa81e303d60ecc1758e1d05ee2d326a3ca731d1a4af46b94a7981fe1202539d413087235ca538c55909011b1e29886c6922f19e416348dd851e08da072c8251521037e06f81cd01c91fee3cf885310aa23b446b96890dbd1ca61d581470ff5133e0f3837285f7030496e8dba83934b0445184ce830b1ca453b82fb11ba061449b89f30392275c04f8a7503fe4d4c478c7d5116614da46ec8dd14e91ca639489f291bb072428589d68e5306148e88185126e07244eb872914f64c4c53a472994ea061449b81c913ae027c3948a7903fe17e4285853b1692204471192fb115e29942cf8611072e220406a8a1d08765a44b7d8415290620de201844c906303049014729830a24dc3948a7713e607244eb8a750bf2142c2d688108e53061449b81c913ae27cc04f81ff14ea557445987d526a60bee14b8a0885c708f412086de83af1c84915418593e60a540c28a7903ae09340e489d71412093c520829b294229dc539879f0c321ca41718a7b11ba0e742fb938d120216b4a4a42e3853629dc30c818514f21e7c0eb824d042a1ebcb268721250a0f2451882a705c60c7411686b90eba16b417d85eb292a20da394c1d71412093c52087290e421ebc98893470eb91ca60e489d7143a0e5c14d8a77030a29e453d86ad2af617dc8929441244a1ca2141d4412449061610a87b32de20a541418a7b13e6075c12682151412093c5209247250a0f240c2834b058617862a8822285070a0c4f943ad8f3257d2141c283106217841d648318bee1e6450e81c913ae0e6c46e81d7049a1d1c9c68a41294229ca410c7b3103308548fd45e18c32240446b8dbe83af27cc14a8a09053629dc30c85e114f61e6446e81d7042a07244eb839d0bee20648fd87b314ea29e410185ad0c76236c45a853890330d2c53c85ad05b9178614a81d7042a17841a583c88bc329e414d8a7713e6075c50486190f3e16b40e489d7042a0f241a38a1d072e17e416ec275103218ea0ebc1d705070a6c53b41d7904229ec4f987af146208540e489d7075e075cb788a1d072e0c842f082830d6a1dd435e8a7105ba0eb4116970c85bb14c448b859f0b5e296c25c83e90f261c0cb4196bb0d021a8c53282dd248220c4b118a088bc31ebc10a96f1143a0ebc15382a914821c849289285079207b404582950bc24e6c3c986e70eb90a0e4108a7b03ae28c43d782152de228741908283075b0a5450442838c3208b4b83828283af29e44108a7b0f3e28c435c87af052a282430c822d0b5a0cbcb07828303ae207c90583ad11da234438786d90c761a042f5875c904320844f948dd839214544eb4821853629dc2fb81c913ae0e745188295141208b430c8283103a204c13a42e18f665bc20e4c1c9104229da139c235046615549e141c985c229e4b4c8a1d04e629ec31a81c90bea0a544f9860b126e0e6405192371f4520ee1cc92e28ff31ecc6ae42e184e629ec4f982e114820e1c0e48295126e0a5c53b8a750a124b8a170c1c913e609cc53d82e10ff235743da8a770bee1decacc8a3122de0a9c9d282131c3e0a2c9d3832f0b5a051431e8eab107623723fcc7f910430a5c0e44811ac224afa3fcc2e113e629dc2d6827314f617dc1a38a31063a1e5c31e88d511da534a170c9f304e629ec50e83990ff21b4c35682e106764372170c9f304e629ec50e83990ff21b4c35682130442) (ReplayFast.packedGroup 6 0x4fdabedc2c902855f660068236a7ef08a416c82d527ee0eec72253f784520b5416c8e4504520b2c16a82c904560c746fa85770f1e07cc18c867527ee0b0abebd29b04713f861698fe09a3300a40118d18afab0ce41998a4aa95307dc0f981e503da52a2be9c3fb1a755f462c885c2af9f475c5d256db8a6214ccb6d412f805204bab62c2d32cfd52a670e8d3b02c6369aa1bc341286d495e00696c49ce31e9431f4dfb8cc2199433392571bf512ee37a840d0975360e0a493f09adb15642a88608899310ac26494a91b05132621a8e71086e13246b64161807600f40b0544f801a513a6c1c52f0a66484421a84371b055f3624086730e361d7abe5c50929bd18a63c6877f0c5a18a434f8706a6731e6c99c57c9a63a22844569574ae9f0d1ca789429062e1decba757c78f665d3c6d557c5869a58f28e4c00f23915f0e01593788d3f1a9c34f855caf8346848d257bf821e0ba40a057bd8cce159c39d85d10d322384403882700115eee0c6872b29420dccbca81c70e4d4e5e04f9396af731424944475b8a2e1d6abdbc7a50c815ed6456968caf67142cb9d41a98fe206a2724c0511c9148260509208af63063439593ed08fe0dcabd7c5090a755e5604785e704c95666acc82b523125e52bd6d427084e178c3b057ab881a12f2bd4c6170bf24c2ab34c3432cd1308610987af0306461c28b8c20af4f0e449445141841a45020d3c713034d5e960ba820303914b2610692c8a89351241ef4473820a11cabd1c71f0eb95e8653985b9281d5e7e3c6877f0e09089e16f93a3044d5bc628496f0aabb4fdca6245978b26165a9e5c6b709e2118c9e585388027004caae56bf80265afa391c0130e45062e009818a9a7f004c69f520d802648329b9c01326e516ee00985ba87d3004c1f456678026599a94ec01325395a6e009969aad3f004cb4f532980264ca2b5dc0132d7516d600985b482df004c0b74dc58026371272dc0131cb54f5e00993d6a483004c920527f802649fa0c4c0130311487e009921e816f004c05b518980264622307c0130c1d006e009801a8abb004c2ae44838cf6134c241579d8b5a1feabcdc68f0a0a1d12972c20725c95ce62de86c30972526ab8bc1eb2e714dde101937695931e6456456fd870e5c5aaf1c6b92bc54e2e16896fca3db08249c542ab841e47b20a5c14b05555e661049796ae130d24b8455eb8f5257aa878c67b21e119a61078668ac671ea4b1940d38026034a01fc529007d23061d588c08f7f08243df53778f364ddaac6c1fd2b1953fe19294fe93c30edc4f0528d8f424a32bcbc5030a6d567e1cd959ea79b1e849e6491183fa24429f7c7a327dd540619e9500af2b1e1418d5793838645dc7d747db82921f6a9adc7a526b55e46101853aaf1f1c7c915578d841a5e2e3d2934d2d19069e0b981a6a533084c94c57898f3614f2bc3c5ad0c814b4e106805f25a55e1696284bea60b0304982578384165862bc0c1ef05255a5619f9694aeff185c107930aaefb0494bbdc05f02d55de628592888e871e642fb8742aeef081402f8164ae2f1e64b8b474b8c560a4a3a4c74b0ece1d22bbac3471ab919260098648ae2b07f4956850d108622d49a754f18f0a1df4b8a837288830f5c441889708821dd4a7854d38f42534abb9c6312b915dc6250930c800f199c0038696aedf0a2414f576d8dca1bc43c9576b8376021498d57698c8e194cb5250ed8922122c87657678f1a1dfc38157658d821672b37c1e12cdd5d8e60794df17f558d63d493049e0f58d4783866b1e6913ee27d85130a0e3402bb0c203040207fc4d155e78406142c05095e689cf13b4273871f0a455d7e26291a4aebb0a6c1ab575b8ada1812bacc3fb07f23c72babc56b07a54d6e106935a8d7b052409493f0829b1af40a6575581721132ba9c7590c195d463d991faac171eacb05574f83be47ea969c0c125a542261ff9088ae9b1b1418c432b8d720cac36d574ba2f23e428a3c7850ebd3ed67da9146a2171e8429a4dcf9b9e442c215911cae93081cb0c4c09841a41840518c08829b118c0a64f259e4a0fe479e4d37824a34daaf1c5b1065e578aa2ec20f28b95d1e95b8538a5974b2c05082d511f954be1cb952e90b70e3c19b885aab730824adc55a58c3a5692ba2c7b51ab95d0e15a82f2a5230e24948574186de0dc40ee877b23f557a6af488aeab4f0c84ad352c3a586236ab9fc45708be033e067844cae7b1e74982532f80be4cba945c17525155cee0508dc2ae7307b43c957378cae0a92b9ac6c5062946461ae82b323222192b99c18106dd11d6295852908e95cc6005887f0835545e10695170a6d4ee632b86049f5b4ee42168facae5f10bc7df4f2b9e5610bc75f4fad88723eb2267c2b5062a0c4c3c284ceae5b1e143bd8706ac131eacb0455e18a463eba8a6c6c52bc247ea811d0232066122c8a6572ba4460712b94c7850eb95c9e05180de910b13cc4425725841a0382b91c20d272b4e5496057218c2e17e4711571f897a520c25b52d58f3e4b52b8ec7d511664b0296ac0c10c2e16b496a571b861208e2b8cc20d1c455c5e2fb8746ae2b07748fd571384260f22b88c79f0b5a5362b87c6172c194c7e98f938e834f04ac34781a6ae1b079c0ef81c0ae1707841495149a29212248ad476581aa1d92b84c2b51b555c1e0be813703815bc62fa8e22adcf))))) (q (q (q (ReplayFast.packedGroup 6 0x386e04280b09c2b526c38485732d3503ce07980e70189384e7098e15125a04ac4944e15824e04a44a34e13926e25fc092894e88531c8c2144e098c1e12da412c08d01890396412954d01c9312e64c8329189537ae35c8dea9c0313241614dfb89c610a62f1842889c31384b8b4df586da099a256c4ad26bd032e06595bc9bd708b419791b49bcb0de49814ddfa9425792439c20900ca21ca200c7a1041a018c2004ddb82520cd43d4838d2b29372e0e8958c856b0ad4ba74db381a60a4a6d3c2892f29366612190da9b2b100cbb8404f809e012c0624d93a81e11fa6c4c56b256535de169889e9ad3125445392332ead359600c81409a9f06bc0624d3b9a761214247902a9a77409481c4d338d8a481a696c5ad068a1b72693c213255d332e6658b830bea2e1a665c5f90bfa332a691c4250846178c2744d158d8612e43854d11880e103c25a46718d56344433786710a653446b3a86aa806f00dc7244c11806e4de25d2c0372f85165e01b8596967700dcbb44649806e1922544c0372ed9289e01b96b0944300dcafc4a1f806e5a4a50ac0371d19245e01b968891ff00dc8d74087806e021a46fc037122d1f1e01b916e8f2700dcb77478f806e37923c4c0371c411e0601b967a8e7f00dcae3470d806e5aa2375c0372d4919e601b967c8c9700dc8b64643806e598a2a1c0372d69032e01b80ca8a7f00dc8754533806e192a298c0370e1914be01b9484899300dc33c43cb806e0f2a25dc037274d045601b811488e700dc6084463806e49aa205c03711bd0ff601b925487bf00dc92f43bb806e1baa0fcc037243d07de01b91bc83e700dc8e641ed806e46c209dc0370275079601b91a282c300dc3c940c5806e07e202cc0371c920fc201fc1490c8500de205803707ee14cc2988161294a39441fc8472806f05840fb81f303ca07b41ef840b080e104472880c5007e39e401b80590776048411f8e1c80b3016474a4037899200dc6d383fd0e7e35da02cc4890aca16cc43388630fc6233425d403f87be05842058411018a101c7288d1100aa0164298852f08c252b4a5994c91d2a369c7008029092a16cc231866710ba219c4319621104e1f8c46686d5007e227c45393bd028e07f467d8b3b02d912ee24a802900b2132401b852f238252f4b184473a43a0312231d4ad29923a540bc8e00883308b498c440b9c1205821efc53308b203ec0b042f78cd60aca114c5510b8105e62b58fe082c308a40b0928f1749058629883df2f5605e4114816100b21e243c0853103da1e3c2978707130a52a450e8a211446287c17b88ff1cf22854a64837287bf08a40b0817900b21e043c780c50e0a36cc73f8984845305840bc853104520f7c20584bf295214c425f8e951b4e14bc17994b11cf21234b2c8a4e88170f7c1148179299d0f7e0b0878f02f21e0438287070a625eaa114c16102f20164298852f1a4e389411484bd097e0fdc369802307be3654b1086610cca11ec70d43df80b252cc1728e1b1bf658e2114c17903ee07cc0f281ed1c3905860b0817903ee07cc0f281ed1c3a08a425d80c482c308a406284bb02c252b40bc8e7905ee488ca5442f780b214c42978a1d1442118c50f416184520314a56817903e61e3c17882e709760c5c7008d3b1b4e39e4a54802102c20fdc24583df05ee28c20b0c1790452031425d94a9295a39e46d396db02c2122c52d43df80b214bc2998da72952372c0829263007a04c42a185410a7e15a43ee8e912336222c3dc94a707be11cc20c8e60845305e42058241047e349a0bccd230f121e040bc80330a4a08a20bccd2315125f3c0bc8d15085e34cc513852f0a6614942a3800f0ab210a20bcc179018a5c0c3e38d23af9e4af426494bf006d2a260bc8a89257a35a4299852f294e10bc7304a898b4e2a243e3c1e52f9e1f1a544c0330a4a1e243c082298eba1324544803682f347ac114814305da5f3c26480370f121e040f281ed0a5e06f40bc8d198ae2194472a8608995310342e34a2783ca1f1e0f681bd099200dc3c487810a5e05e22eac56b07f63f82114c14303ca5f3c0f6857123d206f438082df05da08a42ea84c9006e1e243c085310a5e408c28e847d0eba004492545d58baa3a543338e008bab34643698059236e3a52114c3f72db60582113c5570d5d0586be98e5080b332a402c8161295a5324709416180b2366465481611c26048469197db0f8d058616481430f1207b42ea837500b2089c11480251a5a03146cc97cf144e3a146f58d4f24e2041410d807702c24bac4714d2d85923eca113c2c91f661e240f685d506ea01640628d99144e36246a78033044e09046ed4a27859215dcaae45d580b20b249a385d5049a289c2178d888f8f5c0c0624059afb608a416d80591aca1756164923680b314bc2988d992f9e364ca5897db04520b6c71781050cca03142b18059059200946fa8ddf043601dc2ea87fd0f8e058469694af087239022eac52f0a6617442ea8e41294e38b26fad7db04520b6ca63842f1c59364e6548df505b6364a6ccd3f7059236647128e1505b6365494782289bdb00641334d99a7ee32a46f6867505921e3c0f98d99077608ac18c82c300224ff26ccd3f703ee07cc0f281ed09763872654c2c919520b3c0a1822899534fdc6cc82d31c2a39146548e349b334fdc70a8d9923ae08a29fbc2c90286) (ReplayFast.packedGroup 6 0xd348ca82df05da063437686790c9a03f463194a106e24abc942966d2c3d318e16486d31c4a318c79385fd202644949ff90aa9c4b0b24369872f1d2a1d8c38f878b2cda3ed425e851b032250ac9dd81e7142a12dc2dc87911ec2443c9558f5c8f23416c385c4391f3519e692f87b108a646a47d782990c9a03f46c592af238e14c428f418d88660bb416f919524be0d341b6865d0f62115422987030f0a0a6407e8e95031a0dc4631911708723e720c6d1a91b164abc1b9818d2c3d10ce1b6865d24be1ec422a829b0866532c91186a52cc25cac7168f9e8afb30e4a9144338e12488c352966118725cac71697ce86db197407d925f0f621154229829901da0a6c32680fd0afa0db4bee97e30d8610cc111834f0aee1c12219c65d01f6114c22a925f0f620a64076864d01fa15f41b697dd2fc612843618de3059219e48ca82df05da10ca33cc7052c16488cb308fae86db0db4be4457d81f6497c3d8845508a61e44bee97e30cf21b0c2bb857d0e151e4614c80fb24be1ec422a8453250e1e4417695d10cf23bdc1388eb88f231c2c36197e31e4519e63d887030f2251da1b6d5b5076238941b68679151249ccb5c4e25806e389406254778f621c0cb6497aaa4bf115422980f70532197414d864d0cbe5d74a3b8223044215342a7800d001e08dc2128fad06b2497aa3bc0fd01da03ec07b94772fd256842628fad1aaa5284bf595cd222e420c1378f9cafd7483ca1555a1a32a488c01a82e5239608942a695a10f0a51ec1b88c631b32130c91985fd19995fa68d4976d09863eb2a3bd47702ae1b3cbb697dd0b720c6416f92c4aedb5db46c55477afc65f226f1d4771bc60892938cfcb1d8a09047b6510f814a09aca528d6920e93d86138826d2fce3ac41208f609e4f31d46648de5192910ce7d78fb52cc21cbc3ae871f0a360644219910f29623c9c13592709e4f3c9c77c510f84e209b4bf383ff1d6110ce8878e49086617ee78f83ff224110ce05285fb086622a480457e784e209b47ba57e584de3bac1ff9084afc70fb41f7907f8a9a510a82dd05b1e3e09048905079a0f209c4135907ea0f3436c1379078afbb3ae4776826f1ded5f0e28d97a30a455d76be1829b01ee1154bae84c52fb95f8611182212fbf153c00784249aab10846aa8422afbb0ef4be9d07d21ee09bc7c757cfa1b610e47c457c99d723bdc1388e50af87114c8d4829b01ee0ef4bae9522af571e1433c576d8766055c36780c506da0582572c37907262b92637c391073a0e1463755b584c609842aa95b498c75db464a838718c55dc63d6875caedb0e4c1bc8c74aed30e2c1cb839915e53ea63008603016e3ea2bacc6c302b15d4e1028950a82b051ca0a93d2ae9f4fdc18d571b8116099ab81cf2f08563cfab77c56d2cfd5b6e2b68608ad6b1e7c36f56b18f421e5c68356a99e0a0fec8594ab1956227340958a00ad4b408c0c256938a16277a89dc42b227555763c6877f0e0d2fb65f691ca83e70ec40b081f32ab9438678883fb21c15a26b4d8702acff2884303520d81524832b3eca8b024a2c5a947c015251d59ee25384c2aceb1c3492755f5958e57d453b56639f7e1b547e14d338f6634cab2cc03707e558e60278232837f08440df464b87fa192a691cd231f5d3ea69fb81609d733ae41ff8fa8abf33ce41ff915cab8f1b141a4960aab771eac2a151a38442088c00691a2ab2b0ff411c558b86120582ac1c307018934ee2488d3aa29f34ec24a914eaabb1c942ae46c78d8e1b2c2ae554d8ab2099aa67c4c529975ae425e54a38412528a8a0c20d22821dbc9c4526b8066518a61fcc3f24d632b2306c5510c1953262278552a98f082449954bf8a125f22a59c0132f3d45b68b68f38a47748ec75f54b1a0760ffc76e54af891612547dd54ad8e1a52a608a924e9eab3d7c2448f54a94b10bc80f4f539eba10b47a953b18bfa4ec2a42ccf119f2143458653fd9642141458c4ed19da23b6c1fd90169da30ffc1fc8ed0a7ef1b34364855ca74f099c2ac82c6a6f3178c0b0535fab1653da975c54f1b391b9e37386f302c14ace2ee855ca51f00640ac52738dda1bfc0b04d039a06153c8f452719d8a0ffc7e54e499c923e82935c33114a5498eac2959a895b0144256525fa81e130a92acaef070a31aa919d0d5222a1b5488c51318886483a844d4cb026541ce1ff8ef29e4f0f441ff967f20e53bde89883ff07f23c9a776cef721123bb277bc3f907f63bda90fc60d0e361572903d69b0e09473605380a312993946bac8e50a37b56ec7df499393260e1c4d351b7a2a212248b451b59442245c30651b19d2a1e14b0540ad810202b28d7c6d11441227e7a88fa51ef6227c24a92732ead468e2a68238a2df1664b8d4e219c423e82720ce410c0d366678f8d99224145b60b19030a1d73bbc2158ef4a12f08ac1a884c9061e28842ae508f8102560a81cc4a5204940ae36781570e7e4f5a812c4e70a353f86847842b212d3a563528e918f561d72746c23926e646240624e858f0a1dec3824e2d9d0a38b45734e8587260e4457d4e7f837206cc0624e798a62471c28c4aeb95d60e4c1c88b0e9947126425f4aeb99460e745754e618ae65d4a728d10307fe3c4a724c3ff1d6d3916262937a9c835a6c0fc4e358ea61baa717c6eb0ab938b61ce8c949c4b12a41f74e218daa3e9270ec73f0161)) (q (ReplayFast.packedGroup 6 0x60b61ab91c9005e499482a93feb02b60542878b1ab0574eb4c0a8b08b0530d144d24fe79fce125484a5437a86e30f41978ca0b04b609452983391809609e199833914b16096199833f1445560619f8a18996b56043cd8cb4b047462418b58218f7221741e94395872a2afc19d8af08ab700d42ad581f8aaa474e00a82369a1b0d0419f8a6c87e30fc419f8345195917fe8e985fe987f343461f50e5885a4392c0ec11701890af615e837094630cfc1938a30b03719d4b5158198f621c12c0bc4391e216056288851519e5604e55c80c715fd60463b197a30a3560363cb868b0db1602e26d851ea59b14249665809af46063ac03d6672ee160167ef82d320996006c008ebb085a3b12c00c439085e3cbabffc11514294b363cd92cd2ae957a63cd95e925815b3e284850319a5559eab389fd2b462dea07cc9f917520d0c5bb40eb81f203ac06256039e3a45ea363c6c702c156962758ba085372d2c14d8b3cab13602c4f65565affe56245be537787124ddaaa4caa1170e2e04aa48b6ca9db55945bb537d806a5b3a83fc23520fe08ca922cb8126022db2906c08d08453c7605480ab00353496a948b9491df2ea44fc8b5717562e044778b3088832cdc3cd8440964f134c28c488782aa483222ac4bb04cd114e5ab822d166111065988b2513ca2ca4032954288670cfc19389e887af1e84346959724f50e56199834113090a6e1ca8a98831b19740c642998e425dc20c6c18d05360a649be845308aa195c07d80f7086627b45938b6d16de2ddc03295a5041260243d0879b07ae2dec5be8b732be2601459e931906721054a9144338cbe193407d845508a64df4a76818d05360a6444392451e3a1104b01833f00ca349478785b12f421b0c21997cf8e3e0582b01c9f92c06272c298850b0d865feca6f4f1d9e3a2e04550850b2c8d4916ab2980d16ff0cfc98048878cbe193407d865708aa114c9be818d05360a6492291f716fe1104443833f00ca3c3c2d884332f434c045d44433abe21b0c29897a1260210ca443c9e513f227c44fb87a9041e4c9427988868883600419f820700ca4c045988b8b173a031c2204b7f9e3a2e045bf84f32c8d491632f80fd0c9a03dc22a845329da0a6c14c818d300e604c92297fb2f9e603a922c6c3248a6044c0557cf80ca5f3a922ce792489604ec00981180ca0cfcbe75801b00227e2c03cf1d17025f2c5c355a584125694a7b8b73115a6014c03580fa60227e2c02c22b045a503c5a74b5596aa05a2bfcc50913fd57be11695ef27a557c6bfc91b0a6fb0a6c14c831d2be20d5c1ac845308aa60149be57cfa6025f3a9bec29b053206349be8b7b13da2c9c5b78b6d16ee2dcc3d082092b494df6980937ca64307f4990580b93fe0df44f55565aaca2eaac02c4c505be5f02be7c9f930162eaabc9c1370272006a9bec299031a2ea459889f9173a4df43d182070d6e0f04429884f11da482c17192d708a62e2ab01d60313954df65d489f9173a1e8c103814926f957c618e94ed05360a640c687b108aa6014229865701ee193407e8b8116ee2cc44fc8b8b2f9e081c03280c7301611045d58b9d0d860584298840b0e3e577c5b38ba12be25e4ac05c3950f3a0df4554950d30162d9ac06c9ff072a272ac05c11d255d601622a831d053606349808b6d13da5fbc5b89805256e5e62c04d327110622b49188536888305242205807a4164b5ac02c31d1cda05ac5a7812906922cf2c00c20f0f5227d44f2980113dd600e5c3839515416006ad289f0888305b422087e4afff0e3c1c68aaeaf9f0ecc1a8822d16ad53b632e80fb08aa53b414d8299031a195c07b97cf2ffe3c765b6833f13dd3b8e7718f1d20b308f482c4ee3848608fc77154ed863a0a6c14c818d08aa195c07d80f70cba53b4bffce512342416c21c8e48affb04a45b857fbaff62dec19f89fcaff70d041a289ecabdf57bc96b57f9a53a1b04b0557f78c42188c34f979eafeb08ac11a83fd86a20ff2bf9cb4526022cf2a76cb6d29da2e02bf8d2c523424f12219cb3116ae2e2c2198ba0afdf01944f657ed89ae1462be0d7c1258954a6281952898df31bc525834114c12b2ebb48abf07262b2abf4c385157d5f8e23f9022a1ab0dac08b82c6957b0de41c88abc8d5715cc355507da1aa3e3c135907cafb315ccb0857ab89024f12bb6ca0b045a28d2baec1e502795b2611692d6a9eb0d0ca7a56118dd61aaa306c5590c19063632b818c94af5494b0883330676295ab08d6111309594e365859cac230d141a08a16ab6b0ec406255a180261d7258ac4f1162951de3be93ff86320c6c16f8358a4d3003400a9269044941061209040a4bf09bc842510faebe130a82ad18906ad3e6e11182210a9a5f627b8cf7104da3e22793c54d0aae1aaa712cf4709123cca637c345067e324a631c5e504c52b966378ae515ae0e1c5794679807a00ec82a457d9dd609bc75b43f1aca6294a0c6c0f70afa0a6432e925f031a1b141d987b108aa114c07d829b0c9a150c1b68223044215342a78577001a003c008870307e208dc21297dd0f2259cc3908789258a12f21b6c3491d0a48941b6457d8cba063492f87b108aa0a64076864d01fa4a1cbb6836d8d8a0d24b08418d81ee0a6c0c682230442114c22a800f0a9e10941b6834f0af910ce20b8418831b0db432e80fb24be1ec422a84530866) (q (ReplayFast.packedGroup 6 0x3f9cb72d15d04863ce27f3c5fd04da5b947f38cf8a12706340595083b142420c849826b222d420e138826f210562867b98fc104da3e72c4dcf391d7e09bc779589981aa0a4ac47c18d0f6a3574059523d801a5c2a83cc033016606e48154a2d945a48f27b5d0791d5f3abc121823d1ed5614e6c5865f0c9a15dc17394f103e5607e019818d0c9a197c93580b30162357403f985284c30a24139829d056a098cc0f8260a99353242094a2d865e28b2c29c293053953c66c594f105395c2e209844f07e959fe1c9837914914e1e1e481dd248d09ce1448272a63705842cb86d0a09f30243d9882123f65c2c15046ef84e2413a371c56f0dc61bbc352967ea503171cc1e96092eb549a694a95bb0c1541e67c98eb504823d9211dd2812ede0a2415a926904753dc683c8f711f290436a229197021a042c079931aa5ab044c1634c09854a302414e52c3a9424e9428d4ed780be081496a4c0981da0a4a2a9c2a508a2154a50dc32f14691a6e07b82a48d2b1c24352860a8a831a6c2a086949403626cc4c8a1b031a626c9c3988f14ae3b5c19d8297125a288c6048a009daf286c76b989b311e113c9c3818d130a2a344a0820d14da028c5db87d5116614dc28198549437626cc4c989b1dae4b0c4c29387144a288c2d68221268e088cb4780110aa2623c52b98532d4a493c7029655234a0a5450d83d5106224b29c3d89b2a4a623a961d89b2586623ca92833b15214b0ec4d8ed7311e295ca92833b06422a3451c8221268e088c0a1968f001a00442a685510aea104cb52989f12824e1c54a92c3249d627e14a84511c0a0fd29c3c399270e6152c4ed7130549624e1f2845cb0cf3954b6d52c3a3962fb4aa582c497d34b0c31e4a13b0ce2fa450b832714252fa619f832d17d162464f3805f12b1621e42a88d731213b5ec4d8ed7130a623c25885b1310e0634b599892b10f261425885b114ae171c79b98872d653b5e9a3989b1dae623ac4dd34702861c22c4cd88b311d12c6a928a6106762862257d1bf230612bc25885992355625e361949ab12b0ebc1da829cb127197479b474387321d0c6df58918bee18f23a1c7710e85623e3dd8222b11316bc7874ed7b1123b5ac46c6192c193b5ea92833b1dae298403189409daf3cec16c968f1dad622ea9289fd0676279ac44d525031a171c52b833b14c22a442d78f37310f08f414a8f9b20c561a63d99868b0db4a843d9854330da620e19c832113d14a9606692a4b0db279c1968b38b0d31ec4152582d82260b12accc8210ff202ca950d86930d947563fc82a4a0ab3afc78c826b1de5206e95081c482434b6c07d812106ae0a747d982df04b6153c01794ab2392496c1529265305a4154069844f28f6206c8d491d504ce5b8cacc961e82434d247d982df02420d24c41988581de61dac41d4ab1f6600bc8c998391d2a4a5c12d854f25b603ecc1c9767053a472492d82a501a6113c149842504ce0dcca458fae962b58641e0953f1a0913ee27d850516290a7e5fb837d18590a7614e818d053d62069808b789923324c2d68c90b0ff31a41c18cae805700ac03d8db2b0fb00b40db81b118215a0625c91a49c8312e4b4045b78ada16dc7204279814e09e2265c17509955e6e0f3979ab0f7176c6da5879831613b2c3bc02b239202c2c29d85313096076a8a84beac0f0d141968b5aa56300a495841138226607292ad60724aa5902c3ad7a50c1560160c698470c155d2e0f28140a29f60148364d3b9a76453a8bcc6c50e051cb6396853e9f1745e4ba5842b1f15614e1a29852b0e72e142d68b829ea73d4ca52c439294961c62b98a210e9a181ac37c5df0841138627097feb0db2cf419f89e6ab6b045c08995b5058161ae2ef8426b0d30ce419989ecb0cf0ce41998321145561963d58704af9f296c606812515e94de63d797ce8bbf177c9bc46f78dee1ebc3a6853eb0c704940b55861983a537c5ff45e38bbe178c939585f89a211f2ac0d7d52b022feaad1c3432b456176add834eb0b7150caca5859873a0e4460558578d4607e2c2ac3330672293ac29c32f142561461d986c51441413630587ab2f4a1c0a55acae926d22ad27b1cf6308724132a7ec50b15f545962d885af196138e6a7e8e3909224592c27c771268561363d59206ac135a6cb04584bb07a5b6ac01d80316d94fae22192ff27d5001e36a8006b0935b8ca4656898f565a22c23d585122d611692790228c87190cb6d5843868a0cb46285841867e27ea74fc4bf23964a9c9e24e9d9d3e3a72c1fca8d065a3162c1ec5550a9e170a219c433169e0cb44f6583ba05e12548af58398f0a1dec3815837a3da2d62a8dc6b9028e546ac1ac4b5095e05446a35833833635a2114c557045160c63b2845cb05f078c0de533b8c324ceabded60b28815e962b9875314421822b65c54d2d95496e008925aae5f5cbc89c4d438aca350c1e9579b83be06f2bb4c4f72f4955de2899576ad8b0b44bde41a78706069aa79c79b2f3553be10494ee957b17e4a79455b85ca156a54ecabd15395596bb49564957b0e2c55e5263831a498a6b4c0291ad10cae3d1832a87d316ec1f44d91892a5b12392c0351b210af639282bcad631e7cb5857c78f4249ea86ac34b2f8d19f633e90d487fb08ac1fe52cb8a164b2a9edc79f27b51efe3d087bea7931e7c9e4550b8d9e542a321c5d70c85) (ReplayFast.packedGroup 6 0xa74bfd83bd14ae098c83e82930e4a0b9c0f481e103de06f49ff857d0f0a5dc457250efb03e19743145059891243ba827c0070cbe607c32e818d1aba18a482c8eaf209e02845568345139541668a4857d9b3215f41219058a2933abc7b0826b20d63be2874c05f0f423a624c9c993072643a2131c3bd099e295a003c44f2352607c7d682630cbe193400391490779098ec0f844f2352548a003d1a9075e0a5c00391fb1aba07747d7852322da098c2f29157081545b6298872122af12fc28d84a309d94526a0784be9fdf0b4416d8feea1ef26146028343144543d619b8a8ca1d3269c1bc899ca1cb43a421a90e4a1d343ec21590e8a0fb0ef483e829ca1c707fc49e50df841a080c4944c8b870a322a571c39d070e2b8a861c5fd0e264b3283ed781062528f6b3f8a59070e28f283cc015210d41ce8399090a0573c44829824121f93286b2d8a4f068a32827f1c70d08f50d061a0833f30510d06499834112813cae6868a4c8bff15a42ff83d29dcb17d477b4e558b5e2eb2500c9ff065a2d72483c9f3065a2d4a418c7590c151b8e05380a3129d1a6e0dd80b28b1b044c16145539fc63d441379012895b12b422642fb845e0a7212fc25f052508ee0038a010b1a1c243529683247255ec0f8823b188a08948f482e724460034c2d87b305f6154c2198dab244a079c0ef930d037a3c8c72a89ee8aa73c3487a8f8f07fe10dcb2342fb800e1634622923903e255ec5009683044a0034c2d87b30e121a6c20992b5244a154a003c69b0b1a08ec00397fb0f7608948f482a505f6003c7c784512b0e10bca4790e28abf18c43b280d526a1001e34d858d0476311400382fb2056157c79b92dd052a1b8a2afc5af30e50bee78690f507fe61ca003c58d188a4a6c209859b256a627c17a91a107ee1a6c11d8a0105920984148828f106240ac82782fb120e3cac8f48e3b1dca51ac01980b30abe1544b728d5d04265c4c9b9924f24361dec23984ed2a5214648ad90c322ae45240034f2ba0f2017c795507993fa16b4b97504f92560d144b6502b93f60d145d648318b1a3114209859b25361a6c3dd91e91f1e624c48391e085f70f541f282fb0b5a0d144fc883113e10bee4fe8b8f00be081417d469b8b1a08ec500869b0f6255ec91c96832936150c36086c3209e40ac219504f831a3c3496e923d044940ae2c6869b29361b043d8957b2472150c14b823518891a6e11d869b2ff61eec8f48f8f0cae476a34dc18d0b1a08ec14b869b25ba3c3462286e3a3423c8c4f7834517091a6e14b858d08264684622462990ea3dacc0b84390b6f0904829458da09e280431481f10b1a1b8caae972d0d3616dc9348c088b6f16dc314902b0b1916de8278a010c5207c42c686e32aba0a842b692810b6e176c2029830a09f18a4c33858c8c5319442c6c58d0cba60f42e38a011b4603dc07e90790c52464c0208571001e170cb0485912ea2302413392af20f939565b6833f2a91163611d859f140247ac8c98041001e1974202907908a20a9415080d50eca18c420a858d21be413a2c6c571008247ac0f892770b823954149858d084e490c9bc8d2720fb148c7de50798cba464c007804123d6167c11d8a0120f241f486fd23b2b0e10e48b6507d93f227ec4f887a50c2e190446d88b52a6657ac22e97f92f8a27b283cce5520ab10947d65051a9f24b7c9e4504fad3227e44fd93ab2c263ef482786a50a45413e4fc89fb12560834a9b85f5115a22cc4ff88a111ae5c4c3d797b72f461d8c4e5877113ee13bc45b4f6989c20312516d60713fa0cbc4f4469b8dc655742b68f688d2b14fc2ae423b847628b4500869b0d2a1a6c11d8a2d03e22804371972d2aba49a45008a2d04761a6c0f886e32aba15b48278f69a50217742db469b94021a6c1309083140208ec7b48a010d3609848f590828d371a6c6224f69ad0647a234dd0511ed228b411d95990d35414687b91eb21bd08ee500905104c208ec83c905520fa090c7dfcfbf222a09ac8485063a92656441495051a0f23112815d63d0c1508ee07b8a2d04760a94772c60b2e2651a211dca0120f208ec7724ef384c2420a772cc4504c2626cbe9824320c65b92622cc4520a108ee5169079140247a43dd854d188a08ecb728ee504863bcc1368f189dcb42441369114988b40ac6228ee4a0f328b4c338a2d23d615c483c92771ed33da48ec82711e7208f483251d99e3208f482b4f699d7e08f47b450799f1e476487b4bed8c626262516ca2d0cba2804b4192392fee1ec40f88bed2886616a5f6ca2d0cba526c36286c30d822804b41870917da0894006970b07e63c8c32b9051210630e414b985297db19745168e3b0e1128b65008bed145a098432b9082a0c73efc1379090945b195c516502b847e08f479b4c45848608f48314a2d97da1974500902b2106414451691bd2bf209c4ae84a2d831a31bc3da82971aba362c15a8f6b145a0cb41a28c44a0572fb4841865d08262fb47f3d41f1f592fb632e818d03e2280495e8e3b23d200cc2a685510f76607c130907929920a7463783bd1e4608bc98686cf237e2fb481593d70902085c0dc81b5010a13ac7f354c9831a1ed414b8d5d284608da83cca01303e09848f487bb0a9e00cc71d92bd0cba06340f8988f29924a6c95a844f20f240ac05991ff0ec606d47f3cfe71b9d44de21691369fcf)))) (q (q (ReplayFast.packedGroup 6 0x38563288e14ad8b017c0b34fa9a87a5ba437886e5144133b6279850919d933461d98fa88197032ca274c4b8aea334261dcc3b18955526a11954889ff142c27f56a1831a18229f5c40727d550be13696c4a5b31e9496c462d8c5a50baad0c65d03594de61d7937884bf1e74b5040d181a2097a6fdc08d1bf546de2778fae86db1dec1b6503983ce40e27d4c7ad1f51378e2218de299a315c48db46718ade19c2491c0852f5913ee3d595a089f3248c27d84f894cb2994667966919a130ee1a18c3aafd32ea49bb8b6a96576234b878b2aaef70d14bbd57d3a1ae06840cf8f4ea1033e5c86e826b21015e16c408ba6aea30e5c1cd8b9a9c4338847c45373a6e6070ab96c09f15892b5e1cb8a9d06fe2b5ab85d4df1445435e7fe90d7033a3e22b81d703072e0e345bb570395520e2c5765531aa622de2085c10b096d5b968e584bea12f538484b53878142258a923d80f13d9425ec33909726225b2c6b6860b270e15d4a5580b7054a0ebc3d78347248d4e1e2ba86090bb6100c22e8765054137b66f68160a12f4c4417985752496004415294932b225b2c30583af0f5e4e1c1e488df03c2425c15052478826117422483e52635425e84b9062a1bf100c3b242c18412437a08bc2c30582045c92356bf972a2d4c41c8b98acff2a745f897e9167959b60518946aca7279c5a29669167958e62449630ac1334149808cb0ac0f48f429a55f9841a25e2af6c45d2b6b101422655998c62117284fcebd09123b1a166c2cd213d18e63cf8638827700d409d44ff8a2a13fa048c17f012116568c187650b293da625284a31ed1561ea508426aaf70ec415f418b831613b2aaeccb90b5a32eaaa4d44b2d7d42be1fd90aea9e31e649ac44ff89fe3402a76c74d0ea61e02a65c1390c1e06c2864d69f294d0be615482f8a0671dc47114ff59fea446481982cf21910e0e1c183812bd95216101853ca7fb52149fe85070a263422883c42f220d3fd67fa82db05a642927facff505a2403236dc7a10db509461ae8250a99306c492b54b397e62fec1bd8ac0a34f124424791a6906f20dc22e54a783d207840de436b86060c141b59717018916568d082330b2a012c2265475ad621e6c3d28d0a8c672884319816086ef0ddc56c54438226237a8a3c77d228d46ce8d994a6a85f0facb2950eb9b6a43aa9edd0bd085e3e1a9d0d7570ad64e829d5c3b3051e0c1c0d8c1b70362031290dd2c5243646fa6b2c00f1ac94e96962921b27894e5e76f8fd7048240f2424c84907494d4605b875e86d703141b5982c99a71c349294c858c2e334a14fc29f30fe0e3c1bb8c849353296c02f89a8853f0a7c602467ba94257941b8836f0cf65472566cacd201d4ad62d6863ca5033f14217913ea4d35e141ab44f9963613e4589523d8b5a4f6a33ed42f0cf9289e3908a26a4772fb422e521ba43657920d6c40d0359486ea50890a8cfb08d4b1c867d07f9454e08c9152a3c3028406f438396360e0c56f51dbab6a0b0a8ecc3470241377e5f691830ec937066ef8dc0a28710bc21c91429e57055c3678f69278934366868c99068a3caa899c385073a31d281ed03d092a12248134f29a2663ca28e8cb09013e26d26fac08b1be937b62f283691bda237a773c23f04863b9a276c72309d93d56a578f54a1ef43dca7651cd92d20284554516d885a3ec28a4d7952bc143de87b8caf073a2bb287bc39307222c6a877c20d272d405614e864d05250b3680a82d9059a3fc280ad015059642b2770c41d0a3538b605b875c87df129c98d43ed87da0fbc2aa94748e7f38b4c0141f3a39a47420a7c4a3143d001e003865d0e7e1b14b9a87b10e0a07cc0a7473f8e7e07cc32e8007268e284c91b8e852f3e0a5cc3692871dc1053eba6814f298a606c310c6210a6143ae22380c49157493c800473f8cae43ba310c6210c4652ca35fc147267107ce32e80070f6207ccb9a86c505ce1c120f9d89503e518a61f383eb097907ce32b86290cba001c45581f30e7e197435f8f6aa0d72df49808baa8e7f0634bfb87b11d0a5ae439f46298cba001c0c697f70f6222ac74296b90c521cfe059946b24d64e9446f803305e602c40da873e9157195c4554d23adc61462483c16321d609b4b8148ab83e6197471d8f6b0c521afe2198ee90d4f09c477141f38cae197400387b103e61a9ca65823a8d4f1a9c003865d2d320634af887b10a46566422787050d7e5ae48fd81dd052e22ac483906b05e6465c9298d22a0d711fc500d37d1a7522ae7578ee31dc209c437194f120d611fc71246a7800e197487b41f38cba001cbfb969904760a5caf886a71512452445581f318c63b8c8f48ee1140245b41968a9b07122d328b6c9cb071227aa8abcaa107122d820f9c23b000e12f437286a70cba0634bfb87b103e6594c1f584589157001c11d86a70cba5fdcb4c95f10806113cacc85232eca22ac7d75149800e1a9c32e91e90c5143deb4c95f12b32148c39250f58bbe47ba39fd28f0e7d2bc6c0b8eb493c3278456789d106622bc2770ceaf1dc609ac7704c4592be4c044b440898112109a003c65d000e13146224ee19dc2090c11e9042a0fb257c4b683431255001e32b8006a09f43dc82790f514a5413e19e833519591c963928437087243ea392cf95086a3e422bec1c524461d8a131d7712f4659b2003d0ef209e001c326981f0cba) (ReplayFast.packedGroup 6 0x84418e818d2c2a5e1463285ad307640f43e384408f23086407b87909c33086407b942b03065e6ca53821106ae0a541e2965320fe1e44ac2875d2ffe1e1470c90831c731314ace84be9c334e5c6fdd657256531b63858fb51ede3d4a3fdcfcb224209ac84c4791a856522c0e244418b5a45b21bcd131241e1144848421988820d1c14e82df0f220864ac2844101ee03341a38ad50ec613bc18e818d01fa1fec63684511bf61c2caef83792e4249526fdd1a9241a560c6044c6d95aa13bc0c684571bf61c2caef8c6d24aa14dc2fc923c9bf7110c921975f21212d8e92f91208ff74944942872103ce0984a3b875c8f230864ac2844101ee03341a3876309de0c7416f80fd0f2211443fd8293235249a47d647fb868e13bc0c683072ede0314b26920d0e1631b492a85ad16c51e460c68e552c8e491cbc28c650ff60194ba49275153d110610c876306ae1ebcbe14367a082421210cc31d05be1e441a3829520fe03dc10c845106ce37ec82d844124e137ee0c693d116be17f42fc8e6518be0fbc5f34367a0fe0d9cc05818d2bc23554b71969b11de2ec45568e652fd123be0c685ad16b227ec1f78b3286cf602c8a4852322c638e47c18fcd1eea50bc7e54219a0fe063410c836708835e546c596e32c3d0d9e1b392711996416a10cc18d0432395447794750882521445888b3100a235c12391f3045a2d623c8c2df063a06341ab87b7053a03dc07680fd1c320fdc2288dfb28f21e448d492713017416c21c8f66ad7f09bc7b34791ad7e1e447d7828d15ca0c1428f5479831a41acbc28c650bea16b48678fcb22d24484c19903a9bf70a740c687b706ae0c1ca8880c51bf6602c7d74e1981fa03dc14e818d0f6e0d5c18e8457192251e426192c50d9e055ca888e1930163ebc2ef8f3ca6bb029c9ae5091831a130c648911522ba60ec84858159e420ffc89157cb8f425f2ac04d70f06f15f9692a8c6d0b564a02bebd25506f25c3caef57cb8f4a2eb2a84c7752a11289e3d59593144e3a420acc0a7024a3d42028c05102b15e862fc8cb2aca75e6cb298086acff2d1459e97cb1695594ebcd84baa2af0c0c8ab558fa58a055c8abd15701894ec6b29898498cb5e845bd4b5f831a4ec256bcaab0a222e5a1bdd58f16f10de61bd8ad715b60de45744ad7870a0e446324a9d953a2b5c5af967eaf5b1294a54567ba4e659eabd5ceb308723c12273c9170a36128c2734d23a732348a898c18302fa45dc89885592f555c5e7da870b2bb30b6c7a954b39f6a12547a946d98ede1b62a1ed71b052538063be8e2c9a4b50f469245978b2e0fca1bbd4b31c020e341bb4fc5a2c63f12940d5d925013cf6222808d811a3cf4b8b55658dfe1bb42269273011a5592b21c4db0a3511e623c84e6aadb3bf41fd90a2aabb590caae5515aa2a472aa29d56d28a62d2ab20c7550e9e5c5ab04d0d309124372aebc0530035573e2fc9612ab1715d4a495069811a109279ec4e3084d2d8eaef96412a661e9445988d70c82185c1bdcb6f15460dec5b14367a4e20d9a773cee71e7a08f483442278a9a089aab2c4e330d54e9e5ca930316e13926ab28e5086cf17ecbf28e488117022c0898367274d5596776826b1d715536aa59808aa230a44ac5515781160d9caa6982c8b1b044c2c6513b85a6448a899cf4705b63b72700d5d715cd0af68cf82bc8537559414d4deb8b5a37aa565c43522750a6e565829a95b338048998afb070e2b62700d157170d16362c695111c013956c3985b11ca9086654b8aa115522ab410c8a9aa41b13649064b5f96be0e0454f4633895618caa3fd30d05262fb4ae7470b8e1651fa820d0411dd51f162b587c4aa27458c7e584351f89458e21c843722c54d46890903b05b645a28b6d513228645b2871c7850ef661c256bcad72cfd324687193011921459630596cb26a10af615e855c9923459464850e3af02438cb0457818b6216b46625091a122457ca1790c4a0af445478c824120ad512e8b7906284f317f413c53e98f161d72871c5af198d322e1cb92e8964319a4a2549a38cd24fa410289a28cef07f48714305a38e0c14b7145338cee14ca571cae319162c829f4c6692896294a98ec55504624fa4133978096eb2d7c5b7931d16e93dbe7b7826b04e235a483a4f6f9ad23dbc1368f84af4b35a485d56bf8f2249c67b096bf04d649c2b5fd099208a090477c4f679ece3e82b4dcaa917560e245b350659e724194120915cab533b7421c8eacaaf73d1c21a8f40a03710d4216901aaa5302cc0dc8e1c9597616456554c7ab5227a2a25c20d298d4d0e1c993429c0355ec70050479faa0b4c823544585a20b6c7e9543daa52143c5d552b3ad7e27ca91dc97929be2602141c283262146beb6582388507195c141834d05493d9e75b82411ecd37de1d78347235d1bdea25944487df08b441c43cd8bb20fbc5104283ae6e1bdcbd6865705420ebc14183550ae61174a4997a506122fb2141c3cd0dee5eb432b82830ae60a841a386a12d965f5c959923a8def195ca1e97ac85070ebc37b8282879b195c150909708065b2c6b683cd306127466fb89d0ac4f589c52655f98a4e14ac2968cd48f27004cb4d8792abcf1e5c3a04dd9abf2301227fcf271bb213b227cc4ff09f156aeaf381d32b55603ec1593ad3029600ec018c1d0a1e30b2c01c5030a12308abd6c657212d)) (q (ReplayFast.packedGroup 6 0x39863d598108c1b1d64730860d288e175ca1a8573151243462ec921e9b1312546c450cd85be0c048d150bd833616ea856c4a1249d16e620185b8808f011c8794ffb88063a4a636c6c530c910c6218947690fb103411d44319ff6434421893e48d37163c43e443181ee31b417980331ff64344058869b010a433421890bca0ef41fc0034ffb98da3e1ea7082f298db51dc85682eb1ff64ffc95e8f870336421483b826b0b760714636942b30f64f6aa3bd31127ff4ffc7c3843921a150f6268948c881315c42c78409292d4ffe07b90d1006602c4042842d21794fa6b7a8120a7cb10e47c34f3b9e76457e1ff915ea78f242c96246bf96722cfc5a58b4512b21afc4f348499f4a3ddc7638fcd1f0e3eac1ae884923854db67c28d911eb94d36c35801914294ce61d782130f8d428622e840b0849401e1668fef9fde428480353318806545297ac40309894a8e9a48006906f20dc22f51dbae26295a89bd13722b10b1e11782c6a30b61f48b9d34903e143a63b181b122e64fa2601c66907812fc63be972891d330145f88dd9180623a4600508983d660ba717c2270aee38ba80dd47f0ec93fce4bc94fb126538d680d96aa9c2310b47f94e059b660a825e9d7ad01892bb63b18761044e15dc05b4aaf806a4dca0a0c0350281221e443917a955b145c38f87af0ebd16d62da9838895b07bc25641a383fe027c0d14aab8c2e18645e94aa996ee029c576413b875e04ea553c0fb04752a960f4818128790dae1b591da95431e6c28492a28d2b1d64bec46458f5a15bc3a686010c8a38d434a4a9f84560d44c2b4a9b8a0208ea54bc64f2db5272e2a19758928b063403845bb8b76272a36bc5ad0dad16ee55485bb155e1e6c1048e05153e2aac55485bb155e4f1c14a9089155a1ecc7088aa1153e2aac55485bb155e1e6c1048a9721d2167c5528945230a2a6c9a68147045a4fc4a9b88b1106a53549f2834d1a2a2a9a8c2c34b10412a9654f8aab0b762abc554936d154943a654f8aab155208249a28a96a11316ec5578a9f155616b45548209068a45245524e11953e2aac55485bb155e1e6c10494f71172216470891ed1b06461454b4e11953e0fdc22f4aa38f362a8c99c4a9f831a251455485bb155e1e6c104853d11661f5402f8b7f153e0a5c8744a999166075497a48738cce040c84445bb955216ec5bf8a9e8c83051c19194ee8b7721cc4a28aa90c82017c9988aad0b762a8422f8a991536051c736832d0fca550c419876905fe08b414b8a9695331ebc1a586c50a86458c29896671d0a12f4ae386a3281e384453945bb90e64cc4556894500be1ebc55482090c822a6455587a52d1a22c445987e90faa2fe40ea933702ce0cb4a6a8a9b0a8616ecae34a9990e64cc4556894500be2aa455282090b7a2a6425c8aa727fe1fa44589796a7ff0524554820902ce4c54a6a831d2be12a669988aad0b7a2aa455296fb2ab62a64a6a8a9b0672140cab85331868a21cc4a2805f155241463d08deba7522a8e0ea933090e72aa4552818d15561e945518aa129ee22c4476905127fe2ab426285ab1bd654b45538a9b234a0f5443953ff95462a845549051042a063455587a505c22a64a6a806506724d8a551caa320a32aa4104818d15561e94702c53d1172216454f8d83867e0f02551caa9031a2aac3d2821515462ab41708a9929aa0ce414a93f11b06051c5538a9b09723812551c45115462aa40c69051155537ae554818d15561e9410495af15320a54b1e8347152e37ac54d534d865a2a6a702c34b1c09461614a8a9ea1d3461454b464193962aa48748641155943a6554934d155618948748aa2a69b082430895fd154251dc4a293ff269951de104818d0c822aac55692e708a22a8a973c7a525ce4f22320c64115494d364e58205154618c454b862515561e7c9a694f8a7ff08349ff90f900be272a9ffc7d5116653e44e546418c824ffc5554641841218443d29477128a140cb788aaf2b0a2a64a6a833926c655c4b428d8300aa2a6c54f8641069608eaa3bc2090f4a5a3445987d500be4d3487c8a970c622a8a9ffcaa90412063431289451546030402f80e30faa22ccbcc50e9831a43a44a2464184122a9c30887a52a6e22cc46b864127fe16b455653ff8c221e9410495371166235c32084b90b5e2a829e3c9450a121e6c10692c11166235c2fa96f10c7a1dc42cf95e90d024ad45568d3313962a6c02f832d2a854f063d0879b17614c762ed96c2a2e300d410a83af2e9645c409f52b384125d1c0b4527583760432938c035042a0ebcba55269831a23bcb09884513f549460c69250a4bf16ec74842578ba2095a928c9e7167e2c8c5a391ed168948f619c93c09c131b0c7045165a316037a8b1c07104751bf637e86590b8d452634495972a9d11664d7809f15f1115e22b818d08b119c637a840d0ce1370632e8ca89b27364c6e0513185a64f1a848c28904c24a1a842d58b1eeb063470c40518952014270cc2831c03195c22f4dd38aea4592325c765089a07a40f081ef1ba6192a316c62d0e4531b632b845f2e6e0d3484b4235861208d23c8d7e52ba111060ff80a103490de62fe97a084330c7410c821101ee50ac0e292af294e5e6c0bf8e19068e0a743c8958505be4c74220837904c25c6c9ff854f1c010de6a15819106f23dd41fb8c6c9eeb1314841444189de) (q (ReplayFast.packedGroup 6 0x594c78f826b1df1434614084c49e6f349c99e84ba96c70f3412488030afa2aec40c80f701f60a540c68a93095a17ecbe4839923422894832969909892aee40c80f701f6063455d8a9313be13849ae4abb80ca082429b88b1115e1fa43f88e6d1576029ca97953d1d8a17f462f8c31056a322255dcb1f0bfa148c79f48198b5e573a2bec803052a0634284850b0afa20649d78b1f23da2aea40cc4ef079a1ebc40c8a358b4e1d8a2bec4ef100609241e680f7052a4d942be8503031a39f42848503031a33dc3d295db11b6234445a920b2a6e53dc0e68a49260e2842256c18d16c6171a043d795010e318cad884ad02c1200e12483cd01da03dc14a8215031a0ebc4018a8b141616bc2fc95db11aa234441a920b16c637f45468fcb22ba23e405384c3146a27740ab84bb1486021c127909897270d344104b63a27e0922401c18d052a03ec07b83cd049244fc0328dfd10063414bc08b259e865484761979504e22d8a401c5af0bf23d0a124c3cd01ee03ec14a818d100637f472a8b25175227e41a280650492548479b8443221d2c960c688031caa37f41e680f701f60a545c98b2521a20194a908f372ae6443a5c9c4ef0a06142c27985bb25322e4a401c0f7052a208418e834b069a092459284ef0a1645c4a1f4249831a2e9c59889f916ae16bc032824910062014905883311aa449a592c18d21a2082429b88b10fd239b4c1b8b24a1a306344fd89e52a664b7c96c4dd38b4e4654be4821922710f361e68633019e176c2ba96a08c670634b1f43cd8892110c10a818d0c160f241e687af2d9658ac1d78633228a438c6e9463381ee06342ba972f04460d3472a43cd831a182c3d78d6d2d9658ac8f380f701f60a5410a83af079239248d0844926223a2c2ba913f0b4e0d1c2ae90d126360f343198fbf272e5572871c18d21c659ecc3a51458ea259ec48b513f81ee03ec14a8821232a0d3489c92870286392289cc215078a03b41d784490226110c2d3931102860a5489c928701f60f147a98faf22da3ed4c00870b2f8606441ff8f6ea2735c5c9284c69842a4abc9dd85e105892fde05481af231203ca56fcadf22722fdc52181fd063a06346408c692c32214440992e897ef44e41a6834b14862b7c5fb8125186a0a545e1822d20fe46547ea513995be0e5caef8821069a2fda124c32d045a092289ac79f2f0d449e8f1876923e51d9e0c68cd90bf22e2a36cc7670db144263d69810816f157405b8a210ec1439e0818667299942e607b81369ccf10b47334fb18a2e5792796c2db0206199c8c84e679cce3ec42f591429cd3193422f4e6781ee02cc89c8435227e03dc93a901d0ad2399c8a28f2d091644d433981b91cd200cc80d4f2d9cd244fca408f2d2212064487390b91cfe12942549135224e04141fd92b1059248d2873c4bd097e0fdc37c90e705aa058c0975481881e01aa85cc1ef227e39a401995289ccf10d489f9109032203dc93a901d005215a40498e691cce39ac24a82db0e7622a46c891352172046c33f848108fe4d3c27584a1017226ec53d8cf3224e081429b951707f622b40ad92b102021f2aa09d4812767148c3aa874f2906058293ace6924e94d3e0dc97ad1cfd406e058952900fe5eb2270cb5f031a4eca0f5c1eb09c1360e1038d8299db035480d4279873a09e2625c50319d92c862bb8c4a953714149a748dd8b4e2a6a025c04b11b912b63c684ac93472c844d14677840619da8f3c18d2b15353e0da94131a9d2c568f38b14829f053cb3a42638f5a098a270c1dd09c1505619c977ca33f0cc4a0a50c3870e430a303c18d2b16467c94286068027004cb45534f84124d3a9d4c4c522c5435e54c93a8a043408459f5003afa6435c7c8819b20055676b1e829c8c87625432155978e9a1e4aac4d4a72ffe4e5a487c24f070a243a3ecc0e30fb25edaac1d5830f421e8c6475583998e1ea4649502192f6027c5604e83a0460456a0e84d10ab238c42408e8302293d7e8108f5eaae7100c6f154fd806603dc70d503f816e07b2810d4fd0aea40fc21786090bb64082a7dc87d2fa140fe32b8f5fa07e10e4a7d8f5ea9fb4af47af54fb806603dc70d9021257a10b481f547f85066272991c5db09a24814afd8019090228542a887570ca636f23dec03d0f7a5012297c6250a5d1136ab99487089a1e149915425a84a14542848af6a84b53f4664462d8c5a1b1a035c06b284a010c0228e7ea87f07142dd404da61a2fb4026947e8def0874a1f41378dee48dc1759413035e06d409b8ba5047504de8f5923705d604dca7d9745054153ee09b829ca9db054c1895497800e0a82a3cc54d046d04de0188137016128f651e9588826f020c91b81b5282606bcb4f80c505ca0bac9118137052647a42a691ab23960c448b982a52d3212fa8b9d819097d04de04192372d3e04dc17580310522381280ad1731749381638b8d5d2e8a1dfc7024717a02a0a920bbc717055a05da322c5730c8a53b22dfc56d288251e42df529fa53e5032a42cd9d2e3606f2a3cc6fb0dd25bba412d16f18110dae2b58698846b0c2411a829506ad044e264836a8037044c1868825003551de11c855725a94ffe2818d7e9907316415a8c8281a3157492080d0a5ef15c4be842358f0a1df41fe8234a403105c97b920127914f96476952ca7b71a9492f91b0a43f1a94c0350f38d4a) (ReplayFast.packedGroup 6 0xa540c681cd056a0d1c11d963d081a182c9e882870af90736170879f03960f340438451052a07341274287868a4f3a127ca6914165db42fc8286839b0f342fc82e1052a021c22883cd039607342d6879f256a4f9446a41cd988e2ef430b93c9018e236c468888924164c941428c53049a093ca508c3483970b841e6808708a20a54255963d068e072c0e694f91166235c47741cd852a021c22883cd05c212acb1e834703960c743d083ef2a6e073410184190c2e4f2446a88db11da222421f84150e5a280c4e7932509d628ca396c5ad29a510665038a2f0bf24d621f7c8ad1166235c9e48a07100628ba0e5c31d0f42063447b83ef141a28dc396861d0d7208b420c8a4525ae105420b824f10462a1cb0788b509d6072cb4992c087df23dca7c88ad24160fba47bc18d14d6211462443ef831a0fbc50696c9146d0fbe47b92d726ce093c11683ef186d23de4228bbe89570b841e6808708a203dc14a818d0c1612aca7c88b311ae23dc4778a39141e2f148618be6941f53e4456888324160d144228a0e947333848618c78941f4d9c9b4824f082a30dc1a3952291ef53e445988d7056a0fbc477c5f925690fbe42283ef177d2116a7c88b1107323b43d088390d720b8c9de43efa9f222b4441920b116220d442283ef18924c9462a4845a9425b8c12682a726ce541c62444ab85c20f340438451052a2d7c25582b50e5a4ad446d88d1116a22244229575142121169058803145e4c949b38a330e730934a50472d831a28345358a37065e08b420c92d7082e207c54388352dc60a9cb0b44ab879a2d7c17087a1052a063425593af0a6a22b4459883d11ae4ad44ef8a0d15264f8c52244ab810e0f345af818d0c160b8436980ed01ee03ec14a8215075e1ce41e284ab081a01042d385712d4a07140de85c109aa1cb2255c0fb09551ce611d840d1b163dc43fd82430daa438c1788f4685c30f340438451052a08540c682e11726283c5368a8d152217e406387a526b228e415a83470792291c47b8a948afb06345218a8f141623dc54542e1879a021c22880f7052a063417082f5056a0d1cb1e8739108a51d410488ef258222b4905857d17ca337cb0d8c86908b34145f18d0911ee320a39cc34710410b860438451052a063439c82e127a22e4c6828be318b2336c68480c729e10b8639c83cd010e114414a8215031a0b84b1e8d0517c6316466d831d0bf2051c11680c725ae4d6440f876922511ce607b8739108a23bcb1e84ef11f249b42858b0c91f303dcae248ef89de4ff494c8c4a908b5a64be293ac8e730f340438451052a06345c982090afa2f9462e8cdf028e0cb411692d7103e208c41a88b505fe1da4960457d8bf22aac71143cd810e114414a818d17260f34b1e83470afa2ea45d68b3513fa2e3c5ad82090f4a23e406392f923e115f61e6963d068e021c2288b93052a0634422857d11de1e7c2d6873911f3140c6fd48ef96662e9c1f78b588afb0a540438451079a58f41a38845031a23bc5d387a10af923be14a808708a20f34b1e8347108a1e7c2be85ad0e732cc45ab873923e521160c689fb13e227944f493c90e73200c46843cd9726063469283cd13fa27e44fd84e12c890f36043845117260a540c68739079a2ea45d6820916550f3639c80f7010e11445c98d25031a182c07d8295079a0d1c11d8403068a43ec74f9522879b0634b588a2d079a07340c6857d174e2cc49ac8b569007482c41988f88e73021c0c6860b08a22e4c07b80fb052a39949e896b1068a53e445888ad11da220c401834711de15f4b35952d0e722d72401c23b081a21d4a9185ad082a2e349b48b328afb53e445988d7116223b41a2818d11de2114a968775226a2d621e6c3cd16562cc45c58bab16ae2ea4063879726b10f360c68bad031a0f345d38b8b16ae185ca4c43cd831a49a459586b916b10d9e1e684ad019e3d841b344ada6a2416c1209132879b453c124c0cf1ec241048214087810e115a067c26d2d7d021e06784c5052a09240c680871996033c30580f701f61ecc41086ed2b420d348ca8f9b0442088c82d800f0a9e59847d781c5088a109c8e38ad8819f0634043860b052a033c0c68249010e332c14a83cc8957169c8ca8218819f03dc84197951f59021e12480f7052a08541d787af095a15f406784ab1006021c84144ab831a2e044f78b83165239541049344819f15f46fe84ad042a0f243d7824901ee0a540c683af2d9635b42ba855d1b8a28842ed80cf157612ac2d391e70bd606341e68fbf1d16408caae4abb8aea06346b696cb0aba15f410a83c90f5e37dc988457d842a0f241a69311095a08541e480f7075e15f4b5d86e70e9e3ef22bec21507920d3425687af17e2050c38144ad875e08543d784ad0792131437c95930ec60d3407680f72f8646540de91392ac912b6262821507920d3498843cd831a2e044f78b8326762ca2124c57d04920f3407b80fb042a0ebc25683c9227e374a401c2150792169caa5457d8492200c2be8819079a03dc07d8295031a2aec5b185fd09c20194104853711621fa47368c5f095a0a0459285b11a152d8e1e68249100615f455d881901f606345b1806504123ce429b88b10fd239b479b90c321a2317a79bc21501ee03b40328803041215f429b88b10fd23cdc73680fb079a3ce41248819031a434461b50e39d8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30242cd91ad061203143059805038a1e440c78d9509c90e969a4807305d652ac8184383a5d647a217cc2f91a320be43288571069a0d248428383252a0a0c9318c0887071944b1692f718110be6ad0807305d640c2096d5452c6d01ce21c8072810747149f5407385d60b7c0418f4d05f20bb47af812d0e7601cc16483831e961744a17835d001210d47aa88471eb20e9426894d087070b7c17c8367a91a5b8c92142f981060bac2f58f52810747aca7e803305da0bac7af812d0e7601cc2b382df0592399c708821d0cce0be4041926b23d202d40c6854f032236741ad9399074a2ebc42385ed0b450be6333873b0ace0b242168fe50ba2002446388e12d7a16b43494009900e209c3338008825b0bac096842d29fa4022127c5e730923672124cc33100104b617582dc80e70bac039812d20225684806412d85d601cc6cb8249025a3b3c12d854f05f2093c6ce42f985d601cc16ec4391ea104b684882411fa901ce1249091312a09c417682eb1ebe0b7c0398667025901ce1249091312a0bac13882df00e604b67a68fd323d647a47fb854f1b3a093c075c2411d9901ce124909105da0bac7af873b04e2159c16f82c901d610d4096828500e609047a44073a12262547af8d03006647a4041828b0a9e15441208d9d1fb65b8c7eb8fd92a3a11ec9a7860f01e601ca142c6992552238a096c2ed05d63d7c16484350492424439d856705be0c7409691eb23d23f7481a854f0aa236741ad96e3050a162480b82dd0d32238441394e5085a409ca0e901c85bb40f4b609494850b36741ad8f5f0ace0b7481e941d050a173c80e412d85d609c47ad95a11ead03ae138824905d603ac096921d23d63ab2096d89505d63b6c7ad80ef239247a412794d681d7092484882ed05d63d7c39d827105be0b240968ead1e9200bc12d85810a9e154407582e181f64722075d89504ce5b8c16e8f552a3a11ec240860f01d6496a16ec21d0ace1a6447085f1100104b61249091312a0bb41758f5f0e76159c16f82c923d2020c2a7855104ce0d6cb71824f1d92160409682850b9e53f4769428594f21de2096cf5f1dbe3b5434c8107025a2382127c2eb01de56b40c093e903722e92124c2eb049e0bb47af856705be0b248f591e90492153c142821b04da17447f88667310a3b3c21a900f05ba238c42e8863100223342b385a528190b767af8489201650742169008850b0bac1278285310a3b2a142c2eb049e47a42a691eb049210d47f480f71b1e09047e891ad009639fc059424f8bd6154c13682711e950926808826d1fd5091e76e8f051ad23d1a10ac1d1115e1fc460c41cd873616ea063d129103d021e0e593110396050c07b80ed039607341e29271018e021c22883f701f60a5410a818d075e4a1c9a38f9b0442088c007854f2b961094089870b1ea646dcc008fb522da5c5c1208f6302f2082429b88ad2416091c59192d71681091e1248f6f014e3db20e6c1cb010e114407b80fb047610341108223001e153c2128159aa4604eec00824322d9033ea9181593001031e04380fb018e08ec20681cb08a203b407b8295042a0ebc1e488212d1e06349e8860b1b32033c95781c5037a594c356920d0276438c2be8f7102b3058c7a9413bae2e2d12067c18d0276033c5d389f9050e2ea209dc18d130a30a41438a22819f0e641cb8b1a818f03dc07681cb24e20a5410a80c714162ed459880cf02b22ae407b80ed039649c407d8295042a0ebc6349653262204ea067c39706fe2ae49578bc2818f03dc07681cb24e20c74043845101f60a540c680c719b2305c3b38b8b0c3207341a58cdb226a1e7c2d688d511a22014476920b048e5a5c11580cf19aa0b7414292c5072e31a4c0941cd810e11440638b8b0396305c07b80ed078a49c407d8295042a06341d7858d26224a1c09dc143268e3e6c1b340c781ee03b40e583c524e2021c22880fb052a08540c683af05c208ac11680c70276093c1a585a70b1a2fac0a19311250e0d9a09dc215031a073409d9679255e3202127c61d019e4d9cb328823103a482c20a8889102623449e48dbf049e4c9468484eb19fd033e1158143019e0be498893470b5a12b44c242f9849a033c98887fa818f0b8411580c70c3a0c740e58295031a2e9c229834b175244d43cf85ad11aa236c46888ed1112482cb4b9327050a2e741ea824d27490b8630e831d039603b407b829525ae4c6440f881d241620d440988d1039a4f241708b45175227e420b834b17425eec5ab82f916cd0b8607b80ed039607349e48dbf07060f34127851b26220b840eb84171a010b860438adf052a0ebc10a83c50396063422880ed0696163451a82e0879b03b41d7829501ee072c1e29271042a594c634808708a203ec0c6931102864d1c7cd822306ce572cac48c1c870703dc07681cb24e208541c1818303790e0e0e5824f2622021c14a81cb06965eec56f83af042a0f140c6845101da163417085a72f450b869e88c5b185a0e0c15490aa849f26146458b18839b08540c68ba7082e33f409d818324e206f209dc18d1852085458b813b2cfa0e5c0538f508397021c2288295031a0b840e581cd19b22f84545824f068e57bc62b424f85c2072c043818d039a2a2c1a2829517c2114466c80f701f608ecb1e840d0c164f4487e95231e22105490141cd83960b841e6808701f6) (ReplayFast.packedGroup 6 0x1c04b5490b30ad612541e9803d10ba219c8cd87e303b60f8424c80ff002200cc7c2932d218208a421b90ca84533834241924f0a6608a20edc4950a8a161c2c1962106ae1e5c39988be81ff464c061c2df05da01a4039801f0592030c0ed90cf1e0a431c2188563092a238c42e888b10ce1f8c43188cd04fe43048cd83ff0afa15ec07f924f0cc252d4b10457ba5620644be186ff097d09fe01081052dee4704b1884c72979076e16f82ed086209fc39d80c300d201cc00f82eb0592076c7818e07004215ec36982190b1210e47c145899c0e10c439d85670066399c04280af0322045445490be8af74aac1fd90c52162121eab98e6683b70b7c176827f018601a4039801f0592076cbd580f7006600a469084310e76159c2168eff010a02bc0c8811511523c0220cc19128d10d46a16821883b709fc16f82ed0862007c24a82c90ace1cec1428665018601cc0ed8241209610b47b1904906a204520edc2df03b610b421c90b529fa3dfa0edc27f05be0bb4218801f092a008416483ff0ace0f4c39d828510c2232495586d30a9216b4b5e826d098a0b7c1768431003e12541ff802107a621748cd840303b64244838427f85be0bb4218806900e6007c17590ab21523bf46f8827f08321b4c10c85a50d0612541ff80212156159c1e9885d090e41bc93583670e151066164849507fe00842b383d310c6233434b85450bea350a13fc01f00d20b7c77e802105da10c403990ab0ace42a4164849507fe0f4c955885d0da6466c85284c50806428c0edcca32809030e16f8073018642ac21a90a681870b7c176843100e6030c39e873b2195030e16f801f00e60bb421882eb0186432c0cf843708564db4a7e90ba818710d421c8f81085a53f485b40399ad205e40fe8827226205cc6bb86670206087424a802901860d8c2e88801007210642bd88c0807300e403c87b881871ae41d58147020608740148841108620fc41a88ed03b6230c687952d018615ec31b85cd04fe187a2c0c1730e8e241447d89032e0a00e40ed457d89321284a0290b28aa7209c898407d84da0d7403e825684cb1254132454186b60e0a272c667257512b64658540895743c48114453842606f220cc72911ea54b21f7c7a52e450f36100945a875f1254248915a874b067c0cd8fc8874305f426f8a7122ed0e7e0cd80250206199c1ae9221026509962b581030cce51b2034d349310a04841cf802f044a153c16f806906ce03ec8e482650eca0a5c22e406980d201cc841406982420d3401782250aa2153c8ec929700e60bb417592db01f601a4a2783a1024203ec8e483a5089e41521d2c0fb00d2011492d82a117da36cc3c68d11308a06145c48b9717323b5c4b143a180e60b7c1b38fac873f00bc02491de857b3c846b48efc80e701cc2ba801f05be0bb41758e19031a479c931860724964af4a559895010e0034604916f300a071476c839f057a3adc21b8f1a873f3ac421b8ef4857b16ec572826b0e5e3acc6c88ec680e7386495e857524c6479c0c6807305d60714844924b300a021c006882480e701cc14192bd210a06342ba8451010e492c00686090bb65b2c16f82bd24c60fdc00f80210bd60bb417582c9312a30248b78239300a0bd456a97d7113e10dc88340739eea4af4925800d05be15d4842841900e6015470c86090bb6612cb65860b2b2262540438c0922de60140fc84c50f2101ce95e8575210a01cc925800d1c3218242ed984b2d96182cac8831d312a021c604916f300a07e4648928080e7421495e8575003e0b7c17682c9031a194420c81f300e6105c96e838505f101ce2f58fa51ef63e8424a856502f2199c6b4963702be0a143cb93dd00e50d5e3e2975685f35abc4a640738506105a00fc01f00e642142ba924b001a0d3414e83491c32195c0769263235e0a4a128c575025b176ca48407385da0bac7af807305be3fe4333801f069a048476e82f92076404c36982c9296208d4b1b812d206e122437686ff205236bc1288f53055f1344afd934c84a336bc01991e90aa251a407b81b9203508d62b183ee8397423c0799528803f072c17682eb00e636bc17c83a50432007c019903b1dba47a4a7e854d04823f7c8d695291c69007e03981cb05d63d7417c903b074a3b7400f826129c5007e17581cb074a0be403994b11dba007c1768f5f20760b7c7fc866720260b247f6807704d60d741ab82f5055e08d4416882910ba21bc404975704a221941209545294a4c64ab991c320310d5e7af801f073e5d5c21b95450912529481b902909a2146c718933906ad0e7e1ab90131ff23fb41ae8f5f10ba209ca72902904d6201c432901f10ce212c1db839f074206440d0872f0a4240da11ac82704824e2c7ef90911fd9072e2ba82350506498c16f8607031a625484292bd074a0be403982ed05d63d7c164831d08a2072c3058c0906ae1cbc1849805038a2b54beb8ff12022403c3338565234e0a147674235b12a421495e857505d60ebc0e282351c310ebe17582df05f20e942ba92bd249600340078011210a0ebc17683cc857b4a14a2082bc846b06349319805046a10fe0438c0888334a14a2382bc882f5ab44ca43ef8e7a123c14243cd9ebe0b2470c86570396181c30595cd0e5e3fc476790111c8a199c2b28284875f62541fb8ed11c32195c07e80ed03963934b11860706ae)) (q (ReplayFast.packedGroup 6 0xb2401f83af03e2019c216913c80cf3a0c21c8fc2807f15a4010810325620f4c0c8819b10ba3f0c40380330452425403e92f1227900e601c82ed00d200fcc0a8073224a15a4721801f0186040c17582c9087210d42168fa5223e4434019808501ee02bc0c8811522264ac201fc2ed0072568488c4039807210e401c8003018601a4039801f0592445c0338d690bf60fec01f4067a22e024c21b8667020608740c880990e16019cab9872f220a0fec0ca4067a23a008488b95730a42147c8829111098e00f445296f8807301cc01c8e3d1c7e030c333801f000600840818069059215ac24a8067224217ec14288e31ad205e4b10879710ba057c0ad8827226214542c0406780e600e48f58fa2807f102488240398592007c06181b90006019c01f812703b647ac6b18f9907f600e20edc4090431019e0dc803f0322159c0618667003e000c010810300e60bb417582c904fe0acc0ed88271aee0bd42b880210206087412b8067049d0ace08186d30e024dec94f813080cf0634010806719521f349bd87df026109fe3ee88e10262124c9bd8acd2f861c0432c8ca884af17547cc424f8066093a033c0d9031a49dc2e3867907ee019a127c0af284601d4b5386790f7108668f58f9c8373007c24a803f0322030c001801f059206e41fb8667004210d41ab80390e5e148c71b41b98186007c0018069059208640dc83ff090e574210cce510373199cb1080390da6131471940398ace199c01083571b12588439a873110ba00e442f403f807e17442b380c30cce007c001821d059212544538d690fba196c1fb83ff07f620044728579281a1b4c61391151cce55cc88141019c6655cc715403f8186199c00f800300420b2418e84951ad24aec1fd83ab085a00fc6ee8e2b283e389a01fc5670cce008410e84951b22229c6b492bb0e6a1cc43ee87df0cb60ffc2f788270a96239489886bb281a22fc36f858511d620cc41e9390800701a416f8101007e000c21c8eb7049e01e62168f148007040401f80691dd6174400182ed1e42007c16480c30cce10d478d80730ad634ac16f82eb087210b475b8f150ffe00cc042908700f23c5c10c81b9033e02ba0dccf21092a199c695821d032206e40d982bd114e1f74445880127f615e424c83d92cb23c4a10cc6d3077649ccae89620833f06342e3821880f301a401f8101086a3c6c6958114807f0404001801f018601a4176831d00f200fc2168f31087253f4763403f8592199c2b3873b0052125421a81951b2250bc07f90e706d606440cb8ef51a3e3ac44708033104e222c898842d06b60d7c7778085015e063407480f5033e3bc4a3393fb007e22da0cfc08522a650741e5983d1dd901e6080801f018601a403982ed05d601e4abd873b1b2206441148ed880f3040403482ed033e01e403482ed1a96040400182df070647a4935822923d615342a7818d27324a946658e7f1e76540c794419f8202030c00f82c90cce159c39d819f11c2125434c419f8202030c034801f104e222c898835b070610e42168ebb291a50f426396f91d790406061806900e6007c1768f471e3e040477c819f1b22229c39e87dd1e7e209c445913106b60e0cc00948d287a131cb7c8f3282030bb403980691e8e007c24a80c30cce3c7c164835d073e44c4762882d104e00cc32d88e1114e0dac0c8839d1e5a4bc47974003818601a4039801f05da0fdc0018f471e3e095c77c835d22620404416425780e601a40018f1f07ee007c16f82ed05d6091c0cfc191033608a4762400385da01a40018f210186199c1fb801f05be0b2415e8435032a064478d872f0a45000e1fb80c3003e0b2400186670e760656014849506ad000e001801f018601a41768079006606540c8819f1e8210b4798808509a2108c22880ae845300cc72c41958ad20fdc08182c9256212447a08d4b085a0454798400380d20b7c17682eb1e0e3b7c1148f35000601e621c8ec6800701a41768d491a9a007c061810305be0b2418e827f056620bc44993fb00063bec127842d1e61000e08182b310522024416865b04da17440018257026204cc0ca807903fa1f6a13fc0c300d20bb41ad835d07063bea114c2eb05da01a476f873b0ace0bb403482df1e0e0fdc00f82c90d322394080c7e11b1103fe012819b10e5030e034807305be030c07f91eb2f5503fe16f82ed086203fc0808073018615c41fb83650e761bf413f8229215e163c2e18e2d031a01944a14365818601a416f90a5081255b213fc0630203007c16f82ed086203fc06182c9063a040413f8365081242921b2cdef1be61254010856707a621748cd859f214600f41ee94030c3615142c3962106ae1cd439888be84ff007c16f82ed0862125401080ff0ace0f4c42e81012336030c164873b06ae151413f9403087247ac7be427f8592007c16f82ed086203fc39d92ab0da6030c0edc5710b1e10142e2410185be007c061810103b6066c11491eb1efd08a6ad080c283b70b7c07f81db08723dea0edd1eb0185040624c801f004203fc061859f05be0bb421882c9063a040485280c30e0212fa080c567092a4ac4080812f07a6219c3f191c110961cec95583570d6e4f842a486631132225c41f88eb2d6a1b7c2ff87a304da0d941d140ff8186167c16f82ed086201a4039801f05920c748558f051c16383c01090c70812) (q (ReplayFast.packedGroup 6 0x62540fc41f7b12a07da0f6d89503d90796c4a81e482c362540b040c5b12a03121cfd89529590e0ec4a8bd287035134b68436f854e1a041b5c11d04690d96b47800323f50866248821886bf4b7472a988b1e1d0d6e1c081da86a3081499f433d84620a720fac20703e90cae16782d11ebd0bb62ee93b8821b625408642eb83fa54d216fd5fd0b56542216ec13f057b0e5c159c12503b509fea83832b04af0a9c3408234849f1a84354855c8493110c1f6423d8ce6151a11ac00305e5078e00192fc83b7076c76793492019076e0ed901305ba47ac0af81e32021087602a823a8433123c7af41f1881a117a0edc1db29563b3a0edc1db202206e40f1c2431ff9076e328921d1d9e15b40dc8ffd29f608f47ea41ab853a021c1504099813242741358fce81bb07fc0d587f30fea1fa43ea80dd02cd06e60019310835b0cf47a241979cb65e7a0bcc6e3270e16ea0afc003246d056e3139598826762543ac8fa88263625454f97ed151103fe250957300b63a14c32948881871b547af40b5a6ea385a057c0770f7901d661d962714d901cebb0894b13a101a635c86da80cf000c1a7405b880612f42018457089255cc25084a707d600fc262805b15121d3c28c857709d9016e2629025076a0ecc0f183b10f1652243ac942109f650442f48db7298635940de403fac82522a01dc5731c2a49fc54440398006149400894c48043000c7d9401f820a515a004c143000700fc01c801f0006008406182c90ad61254028800900ca439a004c2c9003e030c0018021007200fc028849502060024416865b00ca04c2004c039007e01cc034803b0ae20024164801f0186000c010805107ee12542b5810322620e24099865b11ca503436985c50b1e56848954051892a15aca374009807615c4061803f0cce00e410e801f0592159c39d80090c6a0144470819507ee17b412440518592030c01c803f0ace1cec3338699007e125400f4009807e00e406182c900a209b42e8800900cd0146164801f0186000c01f856700721cec01d866700e612540ca836b1b2203fc1fb83fb11c2209c898838500a21c042e3818d25b901468f58f731fce3e9a01dc2c9003e000c01f80c30cce00e401d873b015e00e401f803b0e760144061866700d2007c1648495032a364402d942f032208a4839405b807200fc01d873b00a2030c3338069003e0b2424a81951b2250bc0c88e67045255cc776403b80a200cc01f80c300e6007c17693b7007601d402d9131105a196c45381910169016e02880c3007e199c01c800300e6007c164835b06ba0e0c84c83ff015e0e246b4403b807e007c24a8039000600840618103043a01cc164815b02be00ec02d88271aee44c417a835d0a82422c8c1904480b7125401087dd10ba04c402d8d8882bf040c10e87b90f861f74470882b04c9056e01e83fb304101f601980b480a3030c01f8039003e000c034807305da0b249db805100fa066c081849525620e7c77b83ff2286507c84c407d8cce00840818fcb092a0ffc11a92b107a602bc0cb885d0e6e24142a94051818600fc333803900d2007c164873b00a201f48de819480a300e401f873b018601a400f82c902b6014439d8667032a121c75c415b807200fc39d80c30cce000c00f82c9015f0ffc0ca407d8e760142033c8c72d7901460cd8d90807f00e400f80030186040c03982ed05920144033803f00fa45a47e7819b276e3ed41ff92b1086e122c8b3940722a900fe01f95a100a201cc176806705d6071400f80391f9e066c00180c302060b7c1649169276e0ffc958848b22aa02bc7da943d07424274b99942b06ba09ac4ae40af80e6014417680671f9e028c176807300a2000c0338fcf007e0bac0e280d9003e0b248b483ff0072066c0618103276e4ac42459155294e0c747da84d11aaa4ce4922844f054901f6ad0803e80cf0bb4028807301ee51a420c803f0066007c00180c302060b24058807f1d4e47ac8f49169276e15441ff92b1091612448aa934f22cd014602894fd05be01441b38067007e00e400f80c3020601a403982ed05d60b2404c95a1276e01f4ab984391b0a3ddc7e68fab06ba17442bf87791bd219847dd84d12866318428d8519094600640c8872f214210f4424409984da09c47bb405180ce00e400f800300e60b7c17682eb063a01443b1807d006649ac05880b301025cccb7a8a3d1fc209b402f8c4480a300fcad080670072007c00180210186040c10e82df05da0264019926b23d21534c4a908f016251aca94836f00ea01fc8d68717069a0d1c028815b251e1264057415b84da0d745a6895d13d62d9caa98b6a815f426c3de908c813301cc1768fb480cf03dc033807305da00fcab98fb480fb0e940e284351f9209c42dd406781ee01f42a882ed00ce01a4794818d007e00e4039801f05d662541a8834d01fa03b404c8763074a071466585bb097209c457594a9295d026617582ed00e601a403380f7007e0d441a686ff1e52063418e84ef0132591c2fc962880fb0bb403380691e5200fc01c807305be0bac8f48351069a1bfc376807d013311447da97eb2f8643ccc0784391f9101f68f4807d211250ac0c1817f30d63ed203ed1e9031a3ed41b395cd250a332a033c18d035a00fe03982ed22c2000c03482ed007e0fdc8af912d0ae21a6a01fc01f01860bac17680030072) (ReplayFast.packedGroup 6 0x3fc18e823b01ee084421983bd01da5f7461c8451097204ec907804f018a08e494792fe81ff024494a818d063a08ec10880f7010e1034c1e80ff0082464c9578ea281ff592c6044091810e0c7411d80f70122114420680ff0442088c98897df027503fe10880f70dc60a7411780ff155e071207fc21101ee0244371829d052203b4277831d0476100c228840d0462063407f86c52b8e5a042a5820f02761e3c098985f0e0a1e541f98243213e10e471243f3831a40f46eb8b2127a2138429a833f11660de446b8b6f25c22de207fce9d2ff634341f885f91af50246371829d046208bc10880f701da0c7411d818d2ede1c34749950307e6024425d84a723964bdc2ad81c509de03fc74e97fb18de20641f8470d81da0c7411d8211097a54549e2847703060e0a371c18d053a03b4371857520c51b8e07b818d063a1b8c3868e9d0bf25fea386d74d2e6a4df4bcd46e3863a08ec77480411b825e6cba6452f957a2d1c2fe8c30890b298c19f8c94866712ec2bf425f890a40a20b2ca0902ca097c0b28a09066614bc3719855065a2ecc5dd86eb8d8a1124ae346e3841e0a82297c3330f66059418e8d5d17be28241998ab730aa0cb45d98bbb056a2f045ec9715054e435212fc33f179105965ec825f1792083c4b98a09040a0ccc0b28bcb00c22a8c5ef816d0a6e5a342778bdb00e214bc7868657069a2cb40eb8bb31e320dfc5e0452f82ca083c1998bcb17b225cc504806115462f7c12f8bc902da5a345ed94f70ed2081425e94830dc62eec0a393410fca1fac41987d505fa43e45e886250a5e14c4b338bc12d220aa45d946e38696503c8d0864d0d774de4a8a416d80c2081445888b30fd21f540b681d506a105965ec833304be2f241078973141208140b284b917aa1aec29b890911611aee2858ab709e614245eb8c2117bd05965ec833304be2f24504820f12e61aec55b969904262ecc0b28bdf2e260d2c9ce8bbb17ae017c0a384f3165a028c8c680df0ed21f4c41a82fd054e0aa49cc8bc082cb2f64107897314120814199879b0a124b0445888b30fd21f5402f918f27ea43e4071809317aa2f440ea96dd02ca0474bcd46bb97b2097c5e48a090666083c4b9850b01421aec5d986e317be1e6c8c746e3adf616f415046bb841e25cc5ec8a090d76017c8f046bb9412142c3e887f12a5e2cb2199c20f12e60ccc1068bd886671b8c5e486bb06662f74107897317b22cb43d0844f0cae2f440518bb70faa22cc96084ef09e614245eb978f17bd1b8e5ec8a092cd22f7235dcbdb17ba28241a28bd9041e25ccb4688b311ae22c44768bdd080316b489a87752d690cce5e58bdd17b2083c4b9840107aa578c5dd85b100c608343d08a09098a0d148dd91a517a9097e9808bd8841f1b8c35d825f0e1a083c19986eb19e60e4c2fb84512ce2333a375c3330d761b8c12f870d0bf2083c2288729072632143754729a5125dfcb6746eb872629ec19f85f925d90cce39486bb0dc6097c38685f9066611443964333863a0ccc518833f14ea1bac50e472d841e1e9cb0c92ed10ae185c45a853d199d1ca635d86e304be1c34107818d076e328458a885511ae114453286172ba51c360c686fd8dce1aea12fc18d0d76097c373ca7716fe33ba12fc6bb041e1b8c373831d066628c4b2d833f143a29d452d85af0dd629ecc43825e8dd71b14ae08de51481083e107820714e91b9e35d86e7260232da373c6bb2c32215446b86e30bf2576a371c6bb031a2e5c3d389f31b06215c45a95eb17291b1e2f284228a8b058438f85448d171a2c87f46bb810e1aec3638c97149e063464f8c9d0412185cb0e46c7949e3274104818d193e17e4a9b88b311ae1144aed8c8c8d77021c5b8469b8bee388a0a8c6c30c6245ac1f2876502a2102cb794699875658aa241c1e709050abec4a82ae8d2f62545fb4695b12a5202349d895276519e6c4a9412833f62540cf41cbb12a072a05bd895016d00eec4a803a822b625408a4671b12a4b52331d89528ed1986c4a93228c5b6254316452fb12a14ba32dd8952e951966c4a975c8037625400d45bfb12a16fa325d895207d1916c4a864480d762540354649b12a38ba31bd8950d291836c4a860c8c3f6254443461db12a19c230dd895144d165ec4a85968c0f62548ab4113b12a044a2ffd8952b1d17eec4a864a8be36254ab244e7b12a139a045d895011517bec4a97ac8bd36254a8845e3b12a54a22efd8951f511756c4a8dec8b9f62547b445cdb12a532a2e1d89519a516aec4a94c88b47625479541b1b12a06c22c6d8952885053ec4a814e8b1362548754587b12a3f8a2c2d89521e9160ec4a8e7e8b03625470e457fb12a60b22bed89530d515eec4a85e28af362548264553b12a177a2a5d8953009151ec4a98468a8b6254c374541b12a616a29fd89530e914cec4a86c68a4b6254b084521b12a596227dd8952b291326c4a86e689336254939404fb12a013a249d8952369032ec4a80ca890f625474640f3b12a03ca02cd89500b100dec4a8036890762546084463b12a2cea224d8950c91108ec4a8a8888336254510440bb12a287a202d89514290fb6c4a891687c3625447f43d9b12a237a1e5d8950f8d0eeec4a8788876b62543c043b3b12a1c321d8d8950dd50eaec4a853e874b625426440c9b12a03221d1d89508c50e86c4a840a83f3)))) (q (q (ReplayFast.packedGroup 6 0x3a5c2168e1f081206ec73141e3808601540368001086a10ac75080091cde387c0ddc00728a904560008e53086a395a086c0011b5210d46d840478886333a021c06d00b20c2c0868047091e12241f996d31a7a39eca1d96d7008a010c6a74047821a01b402c81151a7a011c09b8da8808f000402c8e9b00da0c2c2948029085a398c042954927d60644729843f1d2e10440238dcd039e21c443687e31122229cb7c8e031cf615c493581e31b25045600084351a8a4d24747410d80b201aa036c05900d903c61fd827323ca3622036c0f700d700940008d81086a35e202cc06d00b206ec086405980b201b4078811503da0214ab9908700d6345c1fd8d9a80d71ffc1fb830b0a521254270806b07f20fec6a08d3507c25be4446886b0ae2073c9418d1a80d755cc000830b0a52395c03596f9111623848e78e2683db01b402c811501e207b42168d3107fe47ac73541ed822a03c41fb8457000236c47378d4507f60ffc72b8ea10896163ca81858301ee000418585292846500474096f9111e21e4b66926b1bcd045607883f70ab503c608a80f10d290456000830b0a56149c2a592d1022a01ac2019573197e07b4250842d1d010456185854b25a2159c2e581151b41172e24a8d8909c217ec42e45678616152c00085cb092a159a2fdd19b04e634d22e5cdb1085a367a2b3c0010616149c21f8cb7081a399c750406b80020c2c6cd8e4b1cae1254270842d1c8d0166036830b00d634e401180591b4a159c2e592d11b1239dc42e84d12336484413984431c9d172e1fb83fb1bc6393a02ccd390046000474785cb07ee0fec1ff8e4f1d12163c2168e5f2ed6110c07a80588b970c2c96895d51ced152e01180291a2d0166906805880d701b4078854b07ee01aa2b3c0011d1e10b472f455b81e201aa2a5c0011d1e01b4185854b1b4a00a4968842d1cee045472f454b81e204da036c0250a9635446ba802500023604014830b092a10b46b585292ae6359c21f8d7d081a13846b796f925a222341fd886b1a26073c07d806d1aad152e012854b1ade00946b1830b091211b444588e11122218c01280011b02159c39d963105920b5c1688d5f1ab6475c0878d7d11c64774689454b804a156c2a58d6a8ab700946b185290a4e1344a1e92a71ab219ec6ad835d18fd152e0128001085a3602270c5290a4e134467343e3883e00d470443dd84e2076a0e7c52d0a560f8a012c43900023a3c00080251cae10bcab98e6e804b009400083dd1d42073c1fd8d4501f6368a0e7c001004e0c2c012842f25a239bc74081cf094f10dc74d41cf8a52149c0e743dd804e0c2c01280010a52149c1fc843f085e4b442478e6f1d023a6c0e7c4d1198104468c2925c804b00040e7810107ba0094185842f004e000421c8e6f1cae10fc24a848f1b623a6c08884d130be38c428c851b094a43a20e7c001039e103421c8ea087bb100c0e7c001020310e4747402587ee0c2c01392d1000210e474040018616073c01283f702020004013842f03b24b4472e85db2c0900061fb852d0a5635bc24492d108da0004011888d1a2621ac20383dd1acd040618581cf004a040432b8d6d094e0a0c6af8d75081a103c6be82431a25129e29685290a4e114466b8ccf091e03f40768d751af20ece26a83828203009408082658bb658140ecc52d0a4e0634188844f014626ca080c657061600941fb842f004e182c21b8e631c560404bab885d100e15d430494930b963784135923f03b20d742dd8df903364e7a080c30b004a182c6b684951b3e397c93092530972128c27590970a9604fa037c3b30b86498425184d302c10096012842f0202046c0e7830b020209942478d7908ae01bc2448d6f04a214a429585271afa4d2468983ff197e330425084a309a61d940b08647035509962938cb7023635f41ff8e0101f6344a080c1cf004a10bc6ba406f8ca61d5c30540498c8e5642012c02504a2073c1858d6b1b3e04047238e5f004e046c73581ed07fe34c4024806e83db14ac29392d12d8e32fa080c251039e35ac29381011c56046c73583f91702028c13589ad23ce378208dc56d0c9e505cb6595910c9504061288e5e804b09440e7830b03da046c01284a7092a10fc723810109c209ac1328de089c3149c5ca44a78616073c128842f023509962ba86572925046e0f68d6b023621ecb668d5923ce380208dc6570a522244b7c8d6f10561f7c4668495005210fc6b38d6d1ac60b6c1328d5b1aea046c85641ed894e35f42b6864f152e5b2cac885d903da35d2253c42f1cd6193c2b68a972d9656442ec81ed1cbd11be07e838281070fe41ff8e53010634f209dc5330c5a135c39184d30b3604ea124c4030942092221fc3f92eae0f6e8f283da839f03dc0e741d98a52149cad241cf8cae10fc04985eb28d2182c3bb8529039e07643b6852709d633f48fe89be887f195ca13860b01662ab415243f3891e12546d4410588de041445243118a5a149c2278b8a86170c2c7548575025a39cc95e842f1b0d0c2e21c8d87085a53f473942738a5a14ac01e83fb07b904ee9e285fa82630c441858006818f031c46c40ff8822117a048c0fb012203dc07f81311d5e04ec77480870d4e10ca09dc18d23ce4c442ba9263087d04c607f8091031a0c740438a13077a04c409d8239001a492a09dc5992f7904c604882732306) (ReplayFast.packedGroup 6 0x10e9c48962807b2b2c89b403b8e9a00ea012c785031a51ac059854d288e124c298938d1b660a4c018966e8033176cb508e1a800300048f48018800315dc0004019807a00942948527003202ba01ec5290a4e009467340198a52149c0218025162614b466b801908a20922012c03d0086006429380a1004a0634083844f135a0f444da4025803200f4050843900d60094000852700b620c40238db109a25b7c4da405b803200f4053843900d6009402d845700da020c6d8819b1c7d020e086800080b7114402d406d803210bc0128d9f033638aa02dc019087201ac021800100b6107422293c30d263a3a02dc019087210bc02180011cde1d64291403d808614b42938aff007a2544228805a807b00642938043087214b457f891d0a562c440358025004e000406c80970106117c02383f710620f942688db11d02395cb6f810500da00f475084111a89020e02185270a5a2bfc227805a80d7010c00c852702020634083844f0106043c0358af681070064021818d020e113c29389ad00d710dc03583db0106193c74b410f81420062083c52d0a4e2bfc05089b282030004035931d07b5016e57b83d11611010e01281c5008600040808759021e000408087590a32000408085730086009402d81bb0ca6118c3128651020e04ec2ec81e283771d64b30845e820f1d642b9818d0ca6189432885251c32625a080c043020e040428b802500320004293842f087239bc6d8844309a2395cb6f8cb707f23a8430e8e8e820f010c0128019000214a42958527089e041c67d8439008e36c4222948d1bce14649b8874f0eaa339c63f81611c7e5b7c251835d1bfd041e021844f008e145c021844f07ee13bc293844309a24f4401280010d021ddc3b9876d0a4e36c472b96df00da33bc31d8cf28087009400c852d0a52149c66b804308ae10e408384d10a2e333c0dd96df1b6106ee00c83110001041e22b852d0a4e14a466b8183004a00640df81ba808700640008457085e10e40358e6f03b204cc72f4025803200042968527004a10bc21c806b1cde51942b987591bf2148c6918e2b008631dc176835d1bc1010e012806b0002006421784391cde1d64a458523020e010c02d810f889e182a021c573008613b41f5844c80871d642b984ff0d8619cc2699409008637140fb82ef293615e2083c1010a52149c2968cd7004a113c02341018a52149c67380af87a23302035c019085e10dc7314047803200042178439086e39bc4188e62804b009402383da80b34f142dc91be808f00042ed806b0ae6011c339925328161374299927f2b21011e00085db00d6009402c8047089e4c72035c5730ea6194c30240478002009402c844500b6176c2b980470e9a14ca02dc52b0a4e0c2c65f40598bb615cc8d993b8804b016c00080190a5214ac293802500b233ec1858439083a32fc22782e880b3009402d8443088a0004a388019306a5bcc3be86370201009602d8445003201ac13285db004a0f4402c406b8002016c2219471021e006421c8e571d02383c035888d10d609cc0e78d45296e375202dc00128e2043c00c80270a5a14ac29391a92bf2016c22b892508720e04132840f081a395c7408e0f1bce3a846a28107015d0e0600098352de619bca1a8e8e80b7000402d801908ae10e474787590623176c0ec96e8861714ac29383d119c50ba69e18e8e821f006400085290a56149c8be82e914ce0e04087947128ca2314007908706160c44222844308a24f1467d89bd0872028458885171d1e108c3564311a41a10948d493608617115c00094710a56149c22193c5197d043e000917d14ce0e04294852b07e6043c9f68311061632f2087c10f00010fce00c826507b7006421c84a687030e040008a6705d219d48be97bf001a003c01683db0d8a0fcc35887210f5656ec2a9844508490fce00085730ade3a841ff8d4487b70fdc17486752702309411385731ba23bda1c0c43900310c4629685290a4e335a087c675021e45f492986cf02ae115c2228443081612d437884c48617110c9e24249814226fa0f6c64f2c55078e3ac84230d5506ee0ec845c822b028c2dd410d8ae60c449ef40f1881a5bfa035c66b020e11d202cc0010a52149c66084c509ae108a024c04902c1011e00085730cae36f2012c0010ae614b4295852702661d64323864f0ca61464667813b19c5006600080192446354200cc001003235e46ba80251afa103430e86f50c8a10d46c04025803235e40128d67092203c2012c0191af2124429685270856011c6b54019804a122c6b78d75000219cc0218d81085a35ac6a384d12866006428c84a30eaa15f2021c6730eb2177ca1a8b270c8e108a012c0010052009468980431ace01ac6c0875900b235f4078c3f900d901662b9864f0822566c02c406d87b616ca035c569085a35ac03583f708220f4c1ed8d7c80d7000429485271aea115c67384d7098a111421140598c9e0e04bad85d903ed00960128d67008735d402d8000804b149c1fd8273233635d442e85b3196e10346be4001800201b402c80250616123c1f981371af10006036805900d604dc02c8043061604340dd80f111160454236800103c610d47478e81049210ac73741e380023a6c7438e7b085a092473141bb80b2010c011830b0ad60154036800110ba238c1e983f707f604540f18e9b1d0e)) (q (ReplayFast.packedGroup 6 0x128c26a84e70a8e184425392ed2be90d5e3a8851b0eae04fc92b91972b0a1144037948f006a61e208bc7590eae07b405296b90126195c6b68199022d06be800820e8333083ca709001023250aa08bc6570eb2425c22f40a5814a1d6428b97130cae0a946b6847b041e538480040a583da1d6425f8c6d0cae35b406584ef0e5e029409f8199200e562c08b4199827e0bec36984e103360fcc41084d2832f07b43ab8759299d029625f875903da5e7c06587570e5e0b24276806f014a437486996090cca009c1ab40a58eae1d640f684bf2f3e13b4037811d059231b427780a5032e16ec8e681990a6e22c43f48b55035d065e05380a312a22524ab88928814b032c3ac872f23ce02940538196814b024c2dd80a5210209ac83d8665095913b63ac823508fe4004107817889c34aac86e44dda12e07ca269d66d0b7512d61648f970ac61994a558eb509120a120f6c65103d912b62448356894f04fc6e482fa83db07b420680fe83db1d5c3a883ab03d9032e10e83f7098a0fdc06583f70ea2129c1f0821c894f0ba473440cb8eb2032c3844197894e1d640c68d6d032e0fb436187ab0ea2150cb6591e72b3a0334149820f0a8246ac00b85ab1155129e3ac818d1ada065c3d587510a8658f421944a1aafa04fc17d42d78c161b1429f8c6c85ab0b5c16a8f5e843b087478687bb04b500660198018892716442b885c0891f2b1c09f81da89071bec37481d888fb03bc80a447587c21712236d879290e508a0a9c15314ad046608c9578889730fc4ed961d01c911261e287b6880f101c11d4283b0ba0d6207fc0ff01f606e411d40ff90620e04141870901fe08ea1c0c831212d0dc6284850f14e90c5610687d885f70c547a782fb085e3ffa17dc2fb04a2401218ac2fb257a40120e5c60f03950c4e109938485f710e42168f4f29fa3ffa179c13f1ebd0b9606c8ea4857308b446c877505fd06ce33382d32c4104c61b8838113a5033e5c789f106862dba015c131063a5d1432e802b1f66001c1878a57268e6062015c31d25460c74ba2829d02620b9401582b9031a49941878231063a5d1414e8627038a033c32a85750925033e18e9745004a06cc38580cf147906ce18e9745053a189c0d9855d0cbe154a0d9c1c5004a197c0b084d7245d00ae09882b705ce0b9418e97450cba009401991e9053a492c2a7862701a63674149802b061e0c3411793d73032160c04297fb1b9e38d44838a3c82630c74098818d026e48dc71d82f282630c748e5865d03665e6c01a922303be0634241813122e506ce18e91cb1b5612fa087c7a91969009618e9713004a034408781b308921b1450941b3863a009408280d1021e5c4c0a9cc6d142500ee0a9986500762fc20a9c651300d043eaf88651243d034618e971301220a92065c7ab299d02de0828762804b009418e8517089613bcb8980cb13465fec1a083f1014614dc45987d501be015411d84c5266212fa012c0d10196112c18e971300620a7415287ad0c4e058438d80250ec604ec3548315046202da012c0310f5a189c0b0971319a2043c118802522f500c69b78031228d034618e91da81970c74b898a5708960c74065804901a2054c2a3830f1f0d054e10897132e0e451c2318f1d038a04e49b940d1831a032c18e97132b0a479c60440cb88960c74b8981530196472c25f81b305f60c54a7683130d9a1b24a3d979b2f26034414e41b3836602ac054918901e50bee18e971308e9032e18e844b02a65c4c7d882b701960bec236830d1c7211d677997fa88db112c18e8153056e032c17d831905ca5e6a17dc2e717e1032e0d980ab01523c748c480ca82a70844b8997070ec64dbcae0815306320c5c53381c505f63c720a9c1532c05118e006801505f64ca2225c31d2e260ef221fc3e501aa18c42d1442b8fce1fac3f887d50d6500ee94e86010c06155c01d984c882317dc9a144099b7e0e64913935687f7050c8d1905a87f31e8ca8643f39b92537c56243efa43a08ea036c06d07d71ecca6743db9d0a150a1d7c7a507de074c47e4381824e04ac50c4371824e04a4560433d87fa46b2188c3d50ec90c2e5d3930316f10bb625284bc85d3162c0c6964885c74594830427fa46e197400197f71c760634a2787b1008e61dc00342738e7612b4b5e42658e0a3a1436297f484930d1ca85421982da14da0fbc64d02c1078e3c286c30b2d07660b087230af9010e4b6895b008625a20e7c72106e20a340b041bf8d461a7492095ba83771e8402f83451bd506d62af82a0806f03ec20980fd01da114401b9451018906be050892a83270ff411b413b8aee041433a82e70d5d043e19e831881cf462cb4640498ea61d342b98049006300c43ac972a8063195c3378759020a043c0da81af006204ec07380f30d2e187cb6586d08277195ca3f845e821f03dc32b85730eb259bc3a982a5289e084c8fd944b0541043614695b0820f0d3c1188c08820b1a943518222800300040c94101800222f206cc0010f9502be35086a91b89020e23e93f908f5013e027823880db425c262406b875e086481640479d0a1502021c7a1125608240a38331008e20e44588539008625bc03585bb2572258a035c213273a259c278896280871ae4021405b85c60bfa023c7a10412257c023895f10a65a1a023c331028e1fa441a88ed29fe05a44ac811d04fd) (q (ReplayFast.packedGroup 6 0x1c4c94881a7255a1d1408e8257168d149e5ac8b4728522da2292d38327b214e2193cb7909462d1c92a837b064e079c4fd834306522eb4b848b58864f55041938b5889ff5a645a3864105022d6217fc33913f50b36121824105fd07ae0f582cc89db13b436a8f4302c640ea276cf5f02c63d1a06ec05f01b9139e7d98f9b000d138655881648383084c0c192992172070226ec6ad0861134e23091868983001478890910b6d12d60018358861b48c418644ad80be037a21ac28f23410c5e22e965508bd0c3676084391e7d0bde9df82d1a4fa14e2167c32b05a6076a139c2731ebe076c1688ff684e709cc85482db086109ce167913a84cb1ebc8fb4253a9d608720c9c003059200ac11d800704c2064c1328db905ce488c35280110486094c13e826dadca41fa132c1930f5a000c0038261059200ac31a97712f460c3438d82431d8a3b1c75886d50ba209b4139909f092a4984756419385ee000c00382970056167c3da823b23f6077c0c98265098a10d42278225001a003c11b8555062d10d60158003000e0bdc3da829723f6077c0c9859f04ca08ec262854f28f200542278317884a090cc00430d84863ada0c9d07f000636e4173800d062e1e140c942f78006001c13082c900560a7413e830d1b720b9c91180110486094e7628eb71d623acc75685d104da0d740818435085a094c7608ebb1016351c41582f71d790c360158003053a001c31382610592167c31a830d0daa090c7628eb71d621cec2e8826d04e62ec484f84950f625ae42e18eac861b090c763407b84e242f2015d2bd031a00cc058807f010a424ca279463246e000cba281371c7647a438b854d047200ac11a830d0bc64392015d2370006063409b8033016201fc849974528c61c5c03d823b1c76513c8f4854d04725d0c01544a3871a0e2c2dd41ed8f5607b20e5c1cb26a90b56198951a81cb024c07241cf8f5e073a0f5c2d51fdd02362a9808c81df03bc8fa41e983d207aa068c18d01a1123600483ee811707a4045440183de1002177c2ef027e518402486f9097e5554a82835502ae1ebc8fb940b1c7111d6206847489131ebcaa64479939605820c3c18708f111ee0f485f088970284ad544078aa63cf21cfc5cf073d022e0ee808a8803077c2f743f38ce208d21efc3df09a50fb6028896d014e25521efc051014e2562133d84f261506a6877938f03a606a445741a5851a099c38e816082d322c445787e90fe205a40e881a4842b141cad982150a6d0ed6b5996b687470e8c8ef43ab873a080c28685f70d361dc49674357ad1a22c445988ed11ae1002179c7af2a9630ac3ae4299853204ec9cc40c7845a031a16bc3d51b7629ba142d50f2b46289419b8a9083db1a8c3c941e381f6496a0e5c1050f05067609f82110cb5066666494df1929065e31386230c4a474cae44195801e00546b28d3e811336d42be8089251e03120c5c571075617020b5ce850ebd00167b8865702d60014305416b9ee2054e1288f8a825b1e6c09683392b3e16ec0a98087026208240b5834b12da16c48a4896282d70fdc96e879b026208746d6940f04565d144b594f70b5e4dfc4584153825a021c19c879b0262256c0a394db12c504b63cd82c9025a4a84098412d85924a8409682092a6e22c43f4969d2ffa5fbc0b5412d825a2de40c6895e825b4a4c096413182da4f9a096c963031a2e5a08bd57d05e504563d5930d03c62a7cb5c40ff8eea18e2079d45329d1039608e84ef033a50fa055c3c903c202ac15080e5212e15cc30486310bb61d9441b840681cb0a8405587af01ca17742ed98511bbd039615087af01ca15ccacb40e581961ebc2ba9206819702ac22f83c903c215b41508631025a56d2055c08708b902a60ef81ef22f61962028c0a10229013602887510eae01d405480052c7a1d640a985472b0a063406891e7077a30e4b5c86c108660a74066804d05260f7c11c95bd1c91014631983ed0ea21d5c03a80510152063416b84c08153063434c405180ea06343ab87510eb2014434c870880a301442ed818d00ea1d5c20c85d70aaa0014b1e83bd0d9e5cfca0d823a80a315d403a818d000a58f43ab8751076a02a4b1e80050eb20142054d3f7077901d60c680ff000a58f48f387570ea21d64201840d08a24b0c03a979f18da054ca70924b046a00441ec4075831a0014068963d15aa12fc03a86cf0a8e29ca03ac0e50896185c03a40a59b92076a028c54702a5006609f82fb02625f3a002c21d000a006402884bf014a02ac05481ca814b195c6b68019000a1d640cc4051800a00648f393710a2e5c4c05281ed0eae1d64397979f2d72161c07b8f971f263e247c684b518ce123490b82fa80330014b899736800b1d6405280191f2e07b47c98563032e195c065872f00a23e3408b866509120bec07990970da61a449d0851b11c200142638d7281e7158c07d813f1d6a0b241424051803202940cb865703da032c3ab875900a203cc84b40519f123e5cbcf96b900de11fc17d8f79200e00a402840f3814a00647c481970cae17ac8f3963d15aa19ecaef925508a2602200cc6571ada02cca398019249e120426a84a501e5006632b96cb2b7a146c2ba80330032062a08bcf971f123e3416d8665032902960cb87590196195c3ab81ed014a5ae408b84dd2c7a17ac28d8ad506ae0bec10790010cc2) (ReplayFast.packedGroup 6 0x21673e969919ea084c37e813723d638ec01991e90006094c2c080b10aa23574b868401010a1dec2368518885726dc215952719dd10ae4db805f067e0754b1a8cee82e3083c15280d9041e26dcb8982b5161631f40b8809f070a58bc677417182e205ccaa08c7c883335844f940498c16012405943eb8dfe11221e6d1ad0b050e865948b8113de25845c380bf04124b1cbc4437b8786085a159ca9d0e420a6a157c82101563a4492f8e8485430e6c15940cb8cee0b04ba9406d80da032c152406d8f560a8403685dd0832176c3618ced08b501b615282a1055e01b438442af8e9a07b20fcc45f036f041432b87630cba04143d5845706f606dc2a685550d825a240fc81df07860a7425e86290eca0abc25b41f98cba041422b837b036e15342aa96890c9a09fc0fc859b08f648640de41f9820a15342aa96890c525d920dbc65d020a1eac32b845706f6145c13f864d079a0e840b080710e3606dc14e969907860d2c0ca842b210e46549dd8481272e0c9cc0041b78f56193432b8457079a058432e810528fa0dec381807103f20e8413f80d507d606dc2208293034a003c001822088834e8c11a8221001e421c22043eb88ae195c038827f0c9a0fac21591ad27561624220d80129660c9a215c595235616221f5c0d50abe2a94a8180c4879b04145f8437b820a00ea1b7d69905a243ca193c9a900ca018c49b4099864e02647d24343a0ea09ac7c2432987322c6a08bc0f3022d0c9e04c87ee861715dc17394ba85ff0f0c08942fd8182185c18a42d1869a1a9406580ab07d65bea0d4c50d035103260ab951501924f5a14ac9b9126e0d0c4d0420180be0e5ca0a8125085506b610089b1010e06b2100c1bb199106b66648a632cd232520b5c2d10db904ce2f28df480eb06e40c6807508a22a9c099860b0a7e58f437281ac829b12e43844075831a182c0dc8075029a08043d5816a840311440c6860b037258f403a81ad831a17ac2ba92bd1bae18240e285db15aa3e2c74e83f12e1e34320a6c14d031a190a0d3c08706b105362068aa681b7063452a8aef024a301a026d147009a2fc206cc14d01b22e5c288819101b62e7c4fd8149174e0bf40d381ad168e0ce4a7784a10fca0d2c419829516b2569c59941ad834e03645cb851103222e9c17e8b930299069e5d380d9172e14444fd812703fa06444b580510a6e22bc45987f10faa47e4220414d81b22e5c28889fb024e07f406d8b9f02922eb4a7a8b79174e5f2c29c92b92b5e22bc18e8331168e1fc45ac82b516d205cc9488441175e58f44b540d993f6036c5cf85bb01b22eb40d68b792d322d1c0d38baf004a04145569713174e2e8c1a58b59172e0524a7788690299069e2dd80d9175a06b45bc9699168e27ec19c89fb0b7603645d681ad16f25a645a38b970252069c06d8b9f29ba2e9a0d6d841174e0804a6f41a78a1e2e5a06cc5bb174e036c5cf86b713f6052410487a101b22ebc0d38b59035a2de43d79775168e50e45cb41ad81b22ebc01289fb01b62e7cb4394df10a613cc44d8ba309a64f820d3c9fb035a2de4b4388530fd220d447681a6835b03645d780250f4227ec10480db173e05246108ba309e64acc17b8525023a1a0415382d3046a2d1a06cc7a113f6082406d8b9f029256e428488b111da06b45a380d916b20cc429292b306de0bda06cc9fb2b7222e442c968716f2036c5cf87a1116223b40d68b47113654e41ea88ad114214241048149056a5dd45b4877f07520bfc5d194bf262e05ec5c684152eaa036217fc0db173e27ec3d095b9116223b40d68b4711722164b438b792eea1dec1a3889b2a720f549f084610da639d4a438e9f068a087217ecb7925120c9ca6f42578a2a482206dc0db13f505b6b8e91e081b7036c4b5816d175a06ec5d340db81b6021c5bc42018a062e5a0d3d3ef03ea09049e940db876e069c06d416d81b605b404381a796f22e9c048930082db2e9c0d38b830412036c4b58b7f16f25a645a3812d05fe2ebc0b68105155a14dc5d184f1172d069e0d384b90919069e5cb86c3174e069c3bd87ab0f662ebc5bc830b26020e3c1be831d0652149a0d3cba709721b0c10480db1a2a1c0c18e810526022ebc5bc84ff256e5e2206dc5bb01b62ebc1008b79034e2d6419483a7172d069e12b8bad01b62ebc2dd820116f2496442888cf109e20f442b87f706f62e5c0d396d9091d095e06d8baf0b7608045bc95b7172d08065d38b970b76036c5d7850d03fa2a6c09388b1115e1fa444a87f125222da41008b472bee04b43209577175a2e0c5ac8461097246fa100c5bb024e0ad45ac832d05d5036e2dd81fd04022d1c06d82570f561a9417e8b79069a5f143838ba712d612e45cb92dd0a0e563454c853685fb2d1c5d38b971566493418e832916d2555c5ac4257974e2eb41008b470b762e5c09397c7116222e43f488592d0e2de41168b59068e58f4bbd896a845b0cc417540db8b761b3c3618b59175a051c19880db16f20f3442987e926422e5a06dc6cf16b21b0c5d68331028e16ec0fe8b9715ae049c990919f0fce1fac11687f10faa2ccc14a896b00be014406d844084030ce42dd8ba7172e376c5bc82c9027e0494250820106962d640a382eb25721f94247876910660bf42d3832a84030b242508b97175a1a342d38116834f16ec5d7851316f21e741bd820116d2))))) (q (q (q (ReplayFast.packedGroup 6 0x24400180f7010e0d8407d823b0422063400280d915e206c4228840d02a6056443a84ef1c5216b412080ed03565854632831507960104148906b084617d482c910086c303ec11d818d00ea479c2628005008203640d892450b7e62221add65118c90bb600180418f565614352818d009a582c0b0840d0e4212f407680fd00824bdca0740418b1a010411a414181f6024426090fc819b03f407681e5028102a609c80ed01ee115c06680a88363491c0329244827b6234b878bc682370ecc240411582a6544c121830c819b13140668519020a1eac8ca8041299d03360d884bd09520bb426283e30899014e09e80f706c204f41ad965d232a0a74066818d08a20d8c08d91e72d96182c1498053022a13121b1c44308a212f425481b11f5d0d86201845686b7021c09ed19508061314c3484bd23aa197491196b8821704f48cc810b097d0c0618083c3078a19f219ad79f2d72170a103c20704cd0cc60c680d9163e0e4465943159eca10e482942fd87ee45d46f190e082a7054c392402d805a495c8ef42e5abda117a16ad21d00120b4443e85c685a3002416a82d11042458c14b81f085ab1ecc00491fb03be0b54ba68591046e00348c942d580120b4496d8821233a525a168c009081a0fba158c28d0ba90abe2f3874a85530cd41918ace84ab0b24c454219ab86049c0948ac4838303dca91419ba5b608ea0b8c0d52b69049607888dc82471d54356411fa1da0bea080c34707e5007e1db8a4f02e20704080801f172a474408f8cb700c2037c3e987e9024631ec15a8c4d065a4d02091c3b7149e070400f8101172a047c65b806102e2474404280df0fae236c3e887f116120d3406592f309de048c67986a500da1d8a091c5f72bb5047e0b8801f23a20404042811f19e617dc059809a823f0d34220409bb01e148c3058fc6803f04041a6801f0136015419384b90475026e04281c12d1a22cc3ea817102f2037a00fc1c1076e293c0b880cb010a007cbc58164803f070404287a502020b241db8a4f02e2032c3d9827d003e16ec5c88419123e0524b4693f51d3222c445688b3065a2e243f4883d0faa2d4c318816701c6037c15a85430246047c0e980bb017a066c5b2870f0f861f041b0836310562024158854904a9007e08081c1010a1e9416483b7149e05c406587b3024a246c582805f02925a349fa8e99116222b4459832d15fa1fa444d883d0faa2b44318816701c6037c15a854303a602ec05e809b15ba1c3c00f94570936040c3ba836100f65832092c1c1076e293c04280e724f104060e083b7149e05c40428101024a08645618b0502925a3445887e900be48f210cc171076e293c06581c1024a021410c968d11661f5493c957c843302141db8a4f2d1a22c445987e90faa05465fc81d52d89049609f83b7024a293a080c171027e0edc5278101024b2c2460e812503b60e5c5ca410183820edc527817101961ecc04287a502022b0c02f985502622bd425c821902ca054457e80c105fa4b242cf84ef1a2a06e49d683e90ec108663d98219017e186402f91ed062a2bd42cf8d1484330d2c9978ad0820304040e080850f4a05c41db8a4f00be086418e81b902624d8ca6a8125013e30342b083e9269508661db8a4f038205c4080805f010a1e9410c94d5024a027c9998561181a13bc1f480ab245508661db8a4f00be02143d28400820305c409f81c1076e293c042821926260404611975103b508665a182a1173507064b18171129e26d40e089bb075602120e0c1c10e4208641688e94843305c44a7813f1c2625fc0ed839712c507060b8894f13320dbc09f8e1306b625fa0b8c1c1010a5a644bf89630f661fe414081b9043226ec1cc85f702e201541fd4219931625fc082947d0c360aa44cc41c1876e293c04282190ff20c740dc82af09de070405b8c4a855f017c3d292c903aa4cda154c37f055217e48554219ad3230741db8a4f0f6602145ca805f04320414b8981b928fa31ec1bf85f902e10866b4c8c1d172a02141db8a4f00be33cc2fb83990ff205c60dc80211e3d04065878125184502160428b0b0202307c53b848f072e0362080ca770dfa10ac64f89b700be04040b88cf7043233d40428b0b19de0cc434082d4820305c467b821919ea021458586fd136e249c6278a770856327c1a382b518fa0e240b98713020233948e582a706c2210c45a891119dd04060b983a9068a017c3cb81ff0d6e052498a94d9276a46e417287e50b6216942d48683017a030441e81012892174c617417184321bf453b842b193e05c462781470dfa33d41a289b700be021458581ff266a47820b8c34702e1086637e89b7010a2c2c0ff8cef0dce327c1a6844919ee1a941578a7702e20b4465c8c4f0ec60cb42778218889333bc37e89b7010a2c2c0d48b9688831a941574085810a1b9c64f4085810a2e5a1b5c0b92e450cc653b8cf50dfa26dc677931f122231f445882b50fd2313cb73833105d60a9c1b54401841a53dc54c935e822314248c640b18f3614249ca4085810a5c4c0dc86fd136e33bc10687af014647dc67484f314ee017c47880de810b021460f86fd136e028c67b8e7d073209ec40b87d70dfa26dc2568a76810b02c4305808481635a6467a87af2eea33bc53b8845189d021637e89b7014633dc73e80851f460e1c63e8d2726ca044453b805f1d89) (ReplayFast.packedGroup 6 0x3594a188bf108f206941344013810e063406c87a500262d3c19181472ffa4fc2009c18d0356021c02092a1010e004c5b6818d01b20824a9b88b1100a5fbc1254013831a03641049537115a228404886c5003a1eac3d2808700ca11445b786172972167c00995bb0a8a1c7c39080a916e9004e3c3862b0c5e07b40098d8d09de12e45b986bd2c2902460c680d90412021c020956716f60b7c5b6845125ce2dba00ec08700ca010407d818d003a029c29780912cfe03dc0e087251f2a001427782fd23521144bb140918082029c043809118160cfc514409181ea01040438091072603a2048c0a70082021c07a8c050122042a07ac041010e4a82053c01d00ca029c07a81070bfa0e6486d410781ea029c00e808700ca03ec0c6810706f203dc0e08f95000a0bf48d484511929041e07a80a7031a041ca9d8d06820f029c1c580f5003a01942fc90da81eb021cc1380870082609407a80a7073217f4a51820e81eb029c1cc85fd010e063407a8a5314aa041c3b892cc820f294c28484090d1e293a07ac0a70732021c02080e9af726092064d56b14e9029e0438041254200740438065006e032488080f70e4a13bc835868f2c2900de0209346803b063400e80d9063a021c03280fb01ee029c074845701ea45b401b84431dca41aa07ac041028503a602083f7028600de05380f700ca00dc8b640a7810e010400e831d2cfe03dc0c680d900ca167c2d78037232a4d1cb8b403781d2021c020801d063a00dc2bd924508a210940078220806f03dc0328fbd010e01041a7818d03560c7407d84ef2c8e114420991a9241a00dc2c98106803b03f4076818d01ea4f440438065008203ec004834f0446154400e8303219a0ccc14d905a803b0104110801d010e0d3c17a934700ca063407a93d1232a03dc07d81251d8a5eac7a395a9014e0b4c24a84e4824b0104110800f0446153c2a6818d01ea4f440328009268e03a4043834f0d8a465407e80f70da603ec099831b258a079c09a812522d20904836413587ee148477b41338082088400782230a9e4d1c0438065031a03d49e88009232a03dc07486d301f65dbc04c812507ee39241ff8de322d9049603281251eba06cc7c2412580ca10bc0538437024a114421297a51ea504960438041031a297c6478cc9198a59cc10340f581ea06340438379021623e407b948b042203a40438065008203ec07680c5024a3eb4c008701069e45b4183824120bd0496a45821101da031428c80e900ca03ec26884d702661bcc37c8125067a4192099c21100ca01040c681ab041e452c24c81952ee5042e0c6808706f20194020829b01ee3e8c053833115e503d618e9685041d03a602081a68193063406c80870bea41aa032d311008303ec0328041019206e403a942104750326001806500821a9435480fb2c7a08ec25f91e905ce489409983bd1ee20d9ca91404d81ee070492180048083000c03280fb04760bb4262804100ca013407d823b05da100c03a8763021608d4228963d3022146c3bd80c9006604cc07484d50cfe03b423740e9897e100c71c93c520720ef48d480048193010428d845101f608ec112854f0aa2032407480f52b7a51cc8ff811b30f1032607d823b00ca0bb425f840300ea58f40998135000a0ef407e8463019104d603280fb04760bb422885510a9e010428d84bf23524a9481c81871c7203f408d410b806a042a099c18d01f608ec65480d92ff60d6a054c0f7236d026e2fc8be880cb01040c680a9013603646838b1715160e740fe808719561e748c0885710a21fdc409806508a233649e8884d0a2a09e468e8cfd049a52846404065831a026c06c80a91a0e010458b839d151607f40438cab0f3a460442987e9067e03ec6628065026607d462b83491e1104ce0c68a8b198a019419f8041162e07f407d8d050b8e5e04a2f83f91e1e1a0408e81b9033d026e05480410136021c87b8ad501f6063430593d10266294c5548c8f00ca03dc76241338f4e460498588550ee2235caed828c813702a4020818d08a24f4404380f715aa43dc09990f7026a4f441338aa90135099e13397a90a2a2bfa09accaf2f523372099cb7713f22e2c19f81348153021c09982f10082063456a833107560e749c7850d05d222bcbd38c6b102602a49b582790e72329a198cad5031a050457785f72de25ebc30b88b315d2235c22895db15cd04ce020808702660cc44f18b7f15e504ce0c6813319650cc6020808715aa0bc40c696330a7a22cc45c88d710b24c3c1988c9506f2576a198c18d08a2326c1bc970e85e301042dd82f10662021c5be433193fe0cfc28594de85e3010404385bb271e22e442c92591166235c101818d01b25bc42e485f50c2e576c5b784510e7d0ba69bb938f115e1fc4286953d04de2432146cb81199250942084133831a0364099814187265ee2099c18d163e0cc4bbc40a9831a0de2020c0f70122000c043836100820d8c07d823b015210340a0818d2ede1bbc7b540a9800603dc043809106c201041b180fb047608440c684bd098a02a40a080ed03565dbc1468f6b041e09c4099960905e2108c95785e5290904ce25280c50232156455240a981f6000c11d84c500820244108818d01e260f417486fb254a0f841cf8133018a02a40d7436381f602441b181b115e10d8e07d823b08a210348d481588083)) (q (ReplayFast.packedGroup 6 0x2e1496e905080e7004c00c8ae7133e292c02f91e10032292c5738c8f0026267c3e987d50fd222cc9c794f9192a324c32e95c7282a2fea00cc013076e049400c831d021e01cc4d68a5f15ee017c04887d510aa0ee41e0838d2b060d24607410f824a004c4d68a5f00be19a400c831d076e048c1ac8c0f036e332408793f28247049400989ad14be017c3348019063a0d24663945b021f215c3eb80df01462e0200cc125076e006436987a318de004c4d6866914be300c02f810f2d2902468f08af68033049400989ad024a004c1058019198e297c0db833f00be3324b9e879d024500660928cc7012204941db80190cba297c57b8c0f067e582c65b9425074e066200cc2c9076e5f5400c4091876e1b1463786cf012104969808125076e004c18e8c6f036e1974362960b0c420ddc9814125876e04946379300824b004c3d48125076e1b14980831d2b021974a4d9303097a0df4aab833f147d04964d8820b076e298c242805f2d2a048e1e0810f83aa4caa086c2051495042e05180b0820f07e426240fd9eb23e440b18ec081f74e6409d876281f35fb4211404994be0d146634031806243640dc80492241033e7d0803102be4362018c031009310e473394fd1f4100c688a91210cae01240ed801301f20fdc305872f006218341c091230da60b6495540318cae182c01880ce81f3195c07ac01308bd033e88d84371f4101d61fb8e931ca1012600981371f42538421c91208063195c0dc8075016601240189865212d029e08380fb014e1974326865f2e8a295c50992390a85029e05380fd2e8a033c5d48b770f46063402a894501f2113c07a40cf814e03f4ba2818d019e251483e80ec819f2514207844f014e03f4ba28055043a009406793c11d31029e0538107928a03b6207821c814f00944a280fd08e25d140c68055089e029c267818d134601541f8810f0a7a03b445982950faa5c9a076c10f0a7a140c45788b9231a233c42c8993230203b4a9589a6814f30fca1b8503014d03f64a285bd081e5a0c12d40fb881e2512076c9a5195a03b464c40f79fd63d6c137903a81eb2ddc4b49305171503b60878e9881d3048c068d3550c910336104820d126902de28496012f1102d679283ff225d0296052823a814f26244ed8c3f021e4632052c18d2e8a4972043c0130545019681182972692050c7cd9396809b004c2c180b280830f141e1839e806f40ccaf4401d9c7212ca009c04d006e004c00e808700ca010401280a50ec613bc05392893049029e1598e90809b00740438065008202dc10780f7016a034410c80a7041e010405b80d1043202d4032801d006e03f407680f7010e1eaca3e804d069e1b1406680c502fe060c2be84951f69033602080b7019a083c068821901ee5e6a068c04100ca007401b80cd01fa03b407b808705f61b847a9834f06b215ec3d586c501a203140ab84bd08a25e8c21040d1880e41a205ac04100ca02dc066820f01ee004c043818d01b22d144fc87a72e9204a4bce950d016a1b845d481b1028a05242018e411739033602080cc816f4c0400940a98a06275a053c3590e4a00146e381c0814b004c00e80870082009482783952ef2128c1ca839127610246261821c8027007404880ed0026021c64e8b770082029401a819c814b06340438cab0bf203dc0688041180a294c094806505f63d4c7ae83d1086e323c81b84510a2e38a4afd82828123021c020813f002630145298c9d02525c0c0ed40138026021c4f6818d14aa17e452785031afe54cc30b88b3149a235c22895db1495004e043804100262ffc28180870082004c59e8209031a021c0208c070bf2026cb878bfd08a216bc5fd4013841200740328041031a004c04880a70f561b1405480a50422034408280f701da51f405b84ef0a7622c43f4820f025253bc0a280c502fa05fcac983bb03d243a40ed832b0d8a1eac7aa81ab034a036e1388342814b029c00e87ab0082019404380a509de04fc6e487610566076a052c0a9014e02440098209003a021c03280410a7622b444180a505660e5c74895bb2d7606fc09e842d156902960438041027e0292054c209010e06340548ca701b654c45778d3709ee1fc4457853681b7007405387ab0026021c032818d01a20414076947d18d60dfc05b84ef010a04a4aac814521d2076a05bc065003a02dc05340a9803a029c3d580650e3e02a4082875a8153063404380412a62123a053c091003a021c020818d014e0a1465894f91162226c0548ca701b654c4577928d0109036e043818d0422461c0c180ed08c203149f08157194902a6043818d014e32c4a7c88b111da01041428091002602a465287bf010902a6043818d196254fc05480ed04220104142806502ae12ec1ac804c8153021c020818d2a622bbc06d928a814f0824a9b88af0fe2004c00e80870082029c043804106b202a2053c0252ac60e52048c0130412021c020818d01220d4c8bf80a7015354dc45988d700ca03ec2fc8f110c7a090407b81c1062a369c00240a7996254046204091810e01041a78013003a021c0328041031a024410e8025063e04fc6e485f9206102460098209003a021c020818d0122009419182a9063e30f4a9b8507115e1fc4a974091803a1eac04380650082129c108810528fa03dc0768005021a0e7c0d781050f5651f408681e521d2) (q (ReplayFast.packedGroup 6 0xc5a159c01307d902ae00980aa8553004c1ef42a58026539a0dac01303690a8e00998688537004c1934299802639a20adc01302b50a56009835e851b004c38b428580263812141c01311d109fe0098ff284f3004c41b426d80261afa134c0130ced099e009923a84c7004c6ec426180260b02128c013289d092e0098c448493004c1a040ad802602b2122c01325b908ae00995be843b004c93742198026499a10bc013042d08460098936841f004c49f420b802625da104c013130d081e009897883eb004c4ba41f3802626020f8c013125907be009896283db004c4b741e5802625620f0c01312d10746009892a8383004c4b641bf8026256a0dbc013133506ce009895c8363004c4ce41af802624c20d6c01312e1069e0098996834b004c4a141a38026270a0cfc01312c10676009894e8333004c4c54193802626e20c6c0131381061e009897c82fb004c4c14179802626320b9c013136905be009896482cb004c4a3415d802624f209ec013127104ee009892e826f004c4a041358026254a099c0131251049600989548247004c4a8411180262642086c013138d040e009898e8203004c4e440f1802624ca072c01312ad033e009845c8167004c4e24095802624ea03cd21b07e9009e0188243000301e475b80010372009a000c0cf1e1202cc01880f103b6000479086d5092a2e6404a87f9274d0256009807902f23ada000c0f103b6025400080d785924d1a04ac0791d6e035c013c4391e3d000607881db019e2d0c1738efd02063c6403c8eb701ca2e540098963041a14dc48f8f09004e02cc01885651a5227cc0ae81011e2e04341e992b110ce025400080bd001504361fb94191ca1040603c8eb701ca2e540098963041a14dc45788cf16860b9c77e8681016600c42b28d2902020fdc72894212ae62e6c78a842d0e910406081802707a64ac442e8095000202f437b40f1a9c23c7c03c84391d6d033e03c8eb7019e3bac1378f1f04a210bc78a40d78cae12542488f2110623c6a067cf09016642447714079819e53f403c40cfa57a3c7a059c0130cba07c478c40a780260a92052c0a511ba029411d80a70cae4422052c0a5098a195c0b78bf100561eb40379811004a548a052c7ad01e2010401592230a0236e4003800d014a13ec3a781c5016616ec4ed90028167195c0038261008200ac0c68f711312278404f8072814b0b9cb7240738cae064c7e597e7019d01060208073052e139c28088dd000e1a94173826c81231b3c35d40738b4e010632e804080df1eb422785448083195caa587ad031a01bc020816f046a2fc40398091047600bc92d91c908e24ca41ec409180060102039c0410cae2fc4b48954b0f5a05bc0378235074a5e8caf28073078604040f78e3880e7195c02087ad2f4601bc11a95e517e25a441e481df1c7101c602f812480830a5c273804100e6195c038806f005612f422782632e2d01ce32b977100e21eb4bd1876300de552c020829721e212f4032844f02ca30745fa8c1b110a3052020c0410cae1d8c0389593031a12e40db86788083195c0388bf12b261eb4bd18297031a0d5425f8157098a38e4227840501ae0102038c06f052e195caa5802b0f5a01c4ac997710e361c7463185b509ce0d5412484ab044200441dd8ff521062d0a038c6570ec501be3d6865700e25a3c0b7876317e201bcb488e3903be0d92038d19501490136077823a80933b0c1388f428033024400c80130092267c647807316da292c012805f02210126048831d2e8a02440098049009a25842dd8b8113de0ce498f8b3f056a2d82026c0490026013457b894d05f2043a026c0490122004c02689ad126a0ba419c8995056a25ea026c049012206a452f833924f2303c3e782b5052e20f463893e3179901260098091063a458c32b8071126a274c4f78a63013e02cc15a9421147e0f243b1865d070a01240ef81e1009a3882059c31d052e139a038c091063a0ce403882b50962304c362865d0c4101c60488339068a01c45f98c750dd631ca038c09106720d14009807101662e1c3758b848167004c048833900e20d1418e916300922bec66489b115b205cc04f94251a5d01263da831d0cae5084bd182970076330c5e7804915f21164487407180e212c459f8ac1076a408413f83851d6d02460488019002602cc4cf8c8f16da0434525805f024a324c0db8111992a043e3cd8110816702cc04880132e8a043c09184c5237e1ed414b864d04925f0418295e4824701c43da97750cae130c09183b502660e641bf81350532105a09acccd035a298a099c7b52eea0a5c32e8f9b20ad048e0918f18821f043c5c041238cae3ce4138802b1d7d02ce048834b2e8902460398091069609fc3da801301664b7400282970c9a150c631836921a902ce03980910696004c038827f03e63ad2048c123002601cc52f89ad00be2bdc04887d30fd201c45c0809f02660d1c0594133802626b452f805f15ee5bac6079777072e07440d140b381663ad2091c12315f2004c4a6820d05f2274c092d0d729f1048e0098073021e048c49a89af29f21e8445887e9100a0494099897b072e4a34193413380260d1c9d441258026618c9fa897b13565c0411582448247043c04f820300e6048c02f8a6120c222cc3ea9353052e2812091c09f04060b8c53082151975043e009896113de) (ReplayFast.packedGroup 6 0x600403380050056195c174870b1f6a4654aec406d85ce4352033c0050056195ca9180050056195c033865d22d9019e1218067000a00ac32b980080cf4b6c2078007800a00ac32b8fac800b1974033806d089e4b6c3128005000e029432f807300ea02d432b8ef700563ae479180070c6a0a746d3827d1dda174403b9215100e231cb5e8f29244636e4768801100f6053cbcd971e816b01b4033844f25b6001c052802b1d72001406397450b76068405a407380ce113c002807300820a5c12282d880e7019c2278005248a019c2278072818f01b4033844f0f6a0a5c0578232814b110c033406d8006019c31280a5088e1ec418e844f25b600140158657022a050c02082970786091413697950226000406697ab01c6031c0f08b3116ae081403640c7825a031c0f640e3a98e27fcb9981cc818f0c8c0988b3716ba1da43b58147018d03365c0819f16a227bc59480cd00db051c05f806d01c5050e0028067089e02941a78115863a0d2c00c8245049600ec92397f320d60c8c5bb973d071e075497240a58006019c227865d25b60bc4221964e80e7006461c406780ce000cbf0406780ce48748c98571091a001c00781970b2210a423a4067856e019c01586570229019e15b8007032e197cbf080051c52019c291803b0149019eba280672ff6150c2194067829a092c02f9246800b00143d8826700e6001c03381972346050c9a383da80e74b6c207865d0a021c22033c26704d501962c891930ae2003c241400580ce0194133828d0056001432b865d00e64b6c207908280e700ac03980a304910a36033802b04ce0014032865704463ecc0a18221000e153c11d800f1ff61094bee844f18dd099e03280670056195c01080030012088c110854f001e10942278443088e5f7400c91a305190196033802b0cae1ed4326865d04ce0f0c1b280210006169c11182210a9e003c0088425089e110cbee82f121061ed401586570dda1264205908700ca0a6c1864267852e099c2278299056f096c2a782e108490a6614b833504d7019c01580050cba00ac32b8073004e09ac1388ef904864262133d2db015e41da033d795052e46a42279243291a1cacb2f865f0cba369c0fb8267053212d4264917900cd0a6637684c484cf4b6c0034233afea41e4119416d8a1605b2131c0bd01c5081e1ec83470775066e17a829282ff4f1c8df41678d1a0cac2184159829a03b607692da829b05340558f1082a70b24b47414d88723ad4a7e842d1e1504e6a458452815f03d43da81210082066c05786c50e0a12f418591ca8243197407a4119868e472c15b970102ae1b3c1098139009603140bf81832bae60741e740af898a066a048c09101ea02bc32e8152812302bc1a381572a325c043678d110242100c20693c502a6033c048814d042604620a6c0ab0299054e1a380ab00825d140a6d469301e148c7e24121868e08ea057c157068e5464b8086cf015e5d14b4c8213058238e408cc11907060a3c0d540af815e1b3c0ab8d11068e02ac09080cf0122148ca34830d0486054a090c0af0d9e055c688859f068e472c15b80ab0f6a5ce4a34823b1c720564326840a815f167c1a386cf01ea4b6c14c87b5047605841b684c481231ebc1a3971307ca0c9c057809081cf0414384406d8fa61f3c41a920b0571018650b806101ce301c1038ed7130a01b410380e7180e018450b80c117f21f5c46d86170f3217d431f406197fa04840368263180a14240738c070bea00dc34082071022158c2cf97af11661f54458889b0fd25bc430a86130eea285c3d280611242017c8c78bf9012e02740ea80bd02ce300425c814d2caa0d3a0b3c1672982126a090c985142e30140dd820681cf039c5fe844f00c1039e1038a17040a30140738c0b2f1222cc3ea80c117dd039e01d8a17040e017c6028a17130a53e445987d5040e081487c406180c22fea037c03b13090186602806f040e285c9f388b30faa0d440378207142e018407393e711621fa40ea9393004a302c0878b3c81cf081c55f8dc90895022635b849d03aa039a037c7a10f362614036cc0b00770414037808900760b3c03691b105a2029a044c00300df01bc19f810501563a441988e85078634cc1f48bf10e3a1d8c3d597a3011248dc08280ab1cc2041419f80ab066201bc0208bf11b1a564cb4794a704f101be19f810501563a441f483311d0a0c745f8876309de1c84ac987ab2f460484053802b00de099c141c70b1f6a0b6cb478f5284cf618413382833002017cb85433f820a07e43d58326867b027c1d742f78f420bda19ac4e703550cce2b59638866302ac92f42cf81564f6a0b8c63102e10a5634082ce81f702ac07d4265815609920fed2db052905a60fe8168842b080c10a432781566042191c061154504be24a812e83ef197c0fb431f8d8e1a7a18dc5f514a907fe10181ff03c1039e0739724836f0364570809f036d0c5e19a84e8862b007c5b841b9acc63e3a055c65701ea195c3058657037202ac053430591fa074cb9140c381860bea181c33b0b5a44d43ba980c85fb489c95a42f98522021a17ac5e909f50bc600c83548087399c8ae40138026010a083c013020d033600980cc85db004cc4842e580260b92174c01307690b6600983a0803f004c00f40cb8026032a169c01306f501b6009806c83f3004c0fc42c18026)))) (q (q (ReplayFast.packedGroup 6 0x3cc03391ef038903ce05582c9246a3d4a050d3550156359421390b91f5a0bbca9140718256141ca8f86d305921a340c8813f1ebe1ab410197c7115e1fc4458922d112a125c23080710b5a064405581f7019a075c03387270a3501c6346850704060cec0b5406f864a01a2030c06100e22d0a030c10b00e204bc05081e5257e22e442c806f00c24a84bc1406f80e204bc0f2806f130a06ec4f3406f80de01c42dd812f02161e943fc828113ce0bb418e954316710286281812e80df04bc283806f02161864101853b1166235c45787f10f4a02840f897b70c7e10e410a8c190486372a050c12f0a0e01bcb9d810a80df04bc2838191021602ac09f806f0a4602842708bb90bea40da050c0f3032204bc101810b0a0e14ec457888100e2148c5a580ab014217d421d801902b6105406a803d841e00f2079c07103c901be079806e80af015c13140f3825e03cc0308ab301e61b4c52b40f381e604bc101810b0a0e14ec45888ed032201c43d7832713ce1a0469640f380e2064409785070da6148c35682a928d203cc7e441138d720cbc2d696b482170364038c10b02fa04bc03889850076044c550814280e3042c0be812f0da6050c106952500e1042e2fc81393006042a09cc1770c7a236c45a88d511da02ac08584ef0ec61a0401d8985027204ba0bbc03b0b5a261209cc6dd2a6e57ac18e81fb07920182085c12f0216002c104803b2c8a2612005c7a5041a4afcb8c88110146463445888ad115e22e491487750ee2185c30a86132e4620f445088131102074c0ea80bb017a017421d83ff0aca05140b284cd08365cc443f87c902721ff41568177001619b20b2c10908365cc443b87c910ba1ff423483d2828b086c13b410988d621741e9846708ca4922005c56507fe051409c827704360d740058165083621ec43b88cd10ba0ccc6c4810882cb133423588e10665051643f88e708360ccc2664139901e096413b410b825e1e942fb8139041a051495f92e32e32204401b88af24520e1c30a86130ac6204c051810f021602ec02e83ff04ee086c12c880d10121f8445d868507a505163979802827304bc28483ab02ca17dcaba90c31afe584c45888b31172082c3ba86170c3220d446b8859030e06b41df80d500c2084c25d8145256a26143fc828103e20c740fa82cd2ad104be03a8b45025e0c7409c81f3047e30b40f187f914462b141469279073a091a0f1c1e3025d091e2fb87d1102609ea11fc12f0076078ea928a22825f008402083f703c604e40f980ab246e2d1403a934700124654110800f048e26142d68031025e17dc11f97e6825f00249db91691f963d0c81d809f00be04ba123cb4504420044111855103c64654004934700ea008402083f7027207cc055803b069630b451191a3058617dc02f905b073a091a11fc2f31859078e076814d03e6017c51141b984fa029a0c9cd3307b10436a348f528043008496d40efa8d23e7a067c20f1f59030e14d84ea80f716b43454045868a286a017c0cf065a06aa016c137065a0442010c501005e00842078045243a02ac129802d01de030c0dc807b2465034e05a809f021901160c9840f0042487402a802f08e200b40ac983b047e419a017c021005e08942a7847105c2078c8ef8075014e034c1428045042611520c9c40f00424874384802f015601545cc80a700ea096c2a781931aba084c3bf83a308e22a920c9ccf10326021458682a50352158467c84ef2f1e33aa061c0c3205d0a6e03a829b00ce0a7a14dd7130f5e084c0558bf12b260a6c046c08d232a06f2157c0d913fa0d5c4fc429f81564dbcb1282650f5e084c491808d03850a6e05587af04ca2fc42c242998006468a14bc1a50bee0812146d72d03e506de05281290109001600281b68507001418a4279800a0be2136c00505a909ae00282e484cf00141f5401f800a007a042c0050109092e0028e648493001416040d9800a03620c5c005031508ce002849283fb00140fe420f800a09e2102c005041d07de0028a44839b001450641b5800a29aa0d5c005152106860028b16833f001462b4197800a2a2a0c6c005031905f6002817c826b001409a4143800a289209cc005185104c60028a7e825b001451b4115800a277a086c0050219040e0028102820300140804113800a30c207ac005190103a60028b0081c7001454340d1800a3412067c00518b903360028a54818f001458f40b5800a2c72052c0051525021e0028d0680e700146444067800a021c067844300e6019c3a7810501d25bb40da4087800a019c3aa80cf1b6a01cc22382af020a034405280031aba021a053c005035501ce3aa8073016a00140018d5d014d02d603987550e9e0ff412780a5800a3b840674077adca08e203ac005014d01ce3aa810501a2019e0028445019d010600280f48057001418d8a588033001406740078762034401d96a2800b001c0339195096a00ac32b80051f5e010409c8522800f001401586571f5e001c01d948a800f001400380190056195c7d780670dda07dc25c90f100e61ec403a83c306ca114a03ac657000a00ac0338faf000e1bb432687b11cf21c2c01d80030df20c7414f828326020182039d6432049006603a865d00ce001c0398003069e00640158657000a0ffc8b64075800a195c01592db300101ce03392db0df200140158657069a) (ReplayFast.packedGroup 6 0x18c4055803c805317e45a4820d0f4a4afc04d918d2e465c6445781d5017602f402e87750c2a184c4098881028a10ec2b28165082a0c4424f402380a6083448a802313fe5fe42fa9789159222c445789e51136220421d841500820fdc014843d0eca0f541f289f5016200dcb7881d5017602f42b587750c2a184c24f856100ba0592014c053041a008c4ff97891166235c2fa87a527aa27c2011c00b00a6083400c804101860a6c4fb84f31b8627943b2803b07aa0f9403889fc80171e94029805128d20064011800b0bea17e44ff85bb13ee5ecc4f280d5007627f4044806f28d2014c0288019083e10742dd850b015627cc0148093012a11dc90284df07065e3c10b4095891652bc0338fb881270c14029406f815627cc25f80299f7a13440338fb68017014ca348051003202ac9ad800b0b762794285979102b60354457888108761054067400b80a600a4285931325f60e5c005402980820064054805326b6273448983f7087a08343d292bf01364634b8c9723116222bc3ba86150c26075405d80bd00ba226c440843b0aca10540b2876507aa0f9424f89d88047014c028804107ee08343d284f31ae222b445988a10faa235c01485bb122617e404d918d1ce203842b280230ee2185430981d3017602f408484cc8053014c6b888af0fe222b4450805109e6370c02083f70f4a05d447e8d5300de17d42fc89ff122a279401d89fd01121054265848b005102262fc805300a2010400c820d0eca0f541f28071811227d2014c5ed0be605d46b888ad114222c447684f30f4a10b401483d32ed2132c42e87152c76200496582db0b421b62037c05300a213cc26394690156146c7e3405383a2014c099820502ba09a4108850700de026c01d85ad026d01be029813302ba074410283ab0349014e037803b034a057402988af2ae9014e467881300de01c401d81d1052e069402980610732057413a824d294206bc38994f3042101c6037807100760692038c0710e5e0a5c0e84071812a014c03080710d1e0842038c15d09ea1c4410287a50e82240c45a853480df014c030815d026e00ac1084053840a05743d281d10bf208442818053034a05040789699026e1a249ff85350ee222bc46795e680a708143d2803b004a581c09b402b8d1a1b4c029802b00de01c4230847f0126038c07981312d1a22c447680a081e71a34015806f00e21184369805308fe024c9e640e3a79a04f2049c2c90596009426e407180de1e840388093041a04acb4692c1230e13c4071409380561a3409e809328ba03c2049c02b027a0814038806f0da612fc05587a10d1a0b2419d93bf11e622749e5810b0d5a050c0d2407180de1b4c01580530d1a0b2445888ed01e6024c09e8b07063a01c411540f380561a34098833b160d024e03786d3005612fc029811d059204340498a510d6e03ec3569022812701bc01580530d1a1b4c0978071897e047416497130d5a5a92037c02b00e21a3413089d90676527a015c0710d1a1b4c049802b02660454b4688b1115a23b4441806f139e1b3c0ab93c5237e0f542628dbb2be62752015c0930da603cc3698053023a00ac0498025260203ec35a86b9003a28acbcd815f2e2503ee012949c812700ac049813901f63ec49cc41398056024c012846100a61a34164813902761b5cb42827e82770094b4280cc8273099409d820d0272038c0fb84f12afe228c29c413b8f4206bc04a817b09e21c649cd84cc827300943d0868d2d1a22c445688b311da228446b86db02161dbc3ba84f1099a18fc0e984392e45024e015805300e21a341648133022a5a3408688b11b9223b403789cf0d9e024c48591cb025f0c74050c5ad0db9024e3d7872102c25e340ad84e0805701c43468139025622bc45988cf11ae00ac4f181150e8616ea015c0190da61a3402982c9025e04e409588b111da01bc050813b02ce242c0ab88b910b2083408e87a107ca05dc0c1850302d6216c04980cd005600da049c1830426349c062809306d505ae0db810d14b2084c062978d01aa28420b3c68d027204ac45888ed0da60b243568053023a10c40b382cb02d505de3468139025622c4476806f014204bc36982c90d5a014c08e95e52a2a059c18e816ba2821b742d681b6827713141244139834a04e445788cf2abe074209cc1a50a0a442a097c6d30f421a3407980a1064a01a447988b502560694282853482570834b46954f0149028609d812d1476141441d89e880a7028402981a502561a343d082050a6a22bc45988cf11ae1d0c0e840538d1a04ac1068539116223b4037812f025a028444a849708c20b2436986ad1ebe04fc09c91bf00a64f1209cc12f041a04ac3468139026104be095812f041a14e445888b311ae23b418141438bea4582097c68d0256083429c88b1112a125c23088ed00de22b444186d3014228ec0978a8302730cec17b412fa37e1b3c0ab93c5098a57cc16b412b8d1a028428281a50dae0292086c3370555028628180a08217099404a86d701c502863d0868d05921b4c29a88b11166225447688d7092e01bc23080a11ebe04fc01286db277e1dd408580f3226a04c2085c775226a04b2050c6d30d1a01c43d085351162225424b846111da01bc05040f3a37e4bd49e240a181560b2400c80a1027e273c0868067088657fc81640a185924d5401291870142)) (q (ReplayFast.packedGroup 6 0x51c17587e50fda20cc4798eab054e044c07a8087039e0974aa586cb049d00ae0bc8c35033e316c02f85ad00561c843d7818b008500de1348015010a33c40b9879f0402017c2d680612a8e5c04626401b824e006c00c803705f6465c85c80ab21b63dc47c4809f24460bcc0234037878a0f0c1b281da803712e400a831d281e0114c1f4019807e000c6ae877b00a25a64109801900aa00dc00d81c3037a031425f85cd094a023ca44401b807e000c6ae877d2d32006400a81e703025c6c18c854f0116375ca2c801a806f015401f80031aba1dfc00a803680ab00fc02890c9014d00fe028803380c2084c055934704465a3c2a78551007e529ca42857f00660262028c04d014d0066083829b0032029a027c041002a2fb492190de809b010402694fd0033437c00c404d82be009a024c003078600542ff8354808f17f405940438156012200dc1eb003500fe0158d26801302ac00a8009000601841cc905a807b02ac00a8ee9205500ce14a803301b642ac137906e80670a547bd82db1e99009e010823a803b01b46994015803a02ac01980270b36012c9098015041e420a019d6d5004f005400c8765014d007603a801d042651a200ec0a7051e01d401591e90aa2153471d9237006642e4013801d010202b4b838235058e121a00ed0b9246e029c147829123d2153471d9091003a013a018c9dd068a2c62013c0a7051e0a448f4854d1c7648dc01990b9212209448478239003b11cc11a401b846a018200ac0150b4e009c00d80a7052201d400a80ab24464d1c71d8db905ce00340088031007a00fc3d783c9097e4dbc9bc97cd03be007201fcf2700ed00f60338522806335740e284530efa00fa013c8dd0029006e03a82a3002a041405382910156369c01088dd24464d1c71d85a71b7203e4b4c8f7100220c34005814f003e603c0b1803d07ba03f200ac0a70522005424680650465005601080310442000c112854f29fa0134053829100ea02ac6d38f71003647ec0ee802700763a140238375002a005c0218427046a148c18b40278016009c1a28327056602ac571824b27fa528428f8fc6803701d40188221000653f46d380ab1ee20264112854f0a9a0134053828f0efa0f1c028822f0036608c8cb823480a301d43d782a3078e53f40558da70472013c00a8db5084e528407795130daa2b8a018d4fd009a029c147829100ea00846d3800d001e004401a8051078a0f1c1518031234608e411a85552b0e198a018c0ab1ee2029c03a80af00160fdca9282c9046a0ad42399153031e1364018830d1a760872028c0350022003c00694fd014e0a3c14880750156369c005805104620154111854f00ae0c1c2f484270786138c0624057814e0a447b880472a49015601a800f046a087c18781d880a3468c11c82350aaa16641ec91c7084d0136010804d047601d410987f900a25a3c6eb854d0a9e12fc8bb8119009d0146026807504265c4c40d403181324edc36a80f700625f9c8a884ed2c75013603a8213014e0a440af83c505320c2404640438f6655440c9403d84be40da015d0b923d200cc91b854d056a00acade822900fa02b411c837500fe1e1c01bc293014d00ae91b8e3b046a0aec0af82b523d215442a7803300560c4cb4c8d5d0ef6029c62181890b06055425f402b80560604a34402b82be08ec015821308f900ae0af804c80532ec40dd8baa804b0ad403040238d5a045a005c00b01b2008c052803b00a6065c04285030146009408a97a7019a083405581ab0f4214e401592ef116201840fb88ed056a552c0968681065e01a2012c08500a6065c106802529be03343d7803b03561e8429c802b05c65c8c458806103aa20d44769775025a1ae402d402380a6002c0cb820d0156036405197890352142408785fd016222bc08a8055017202fc0608881039a06d421d8631082a1d94107826b00820f9c11d90651f820f348ac400b801600dc4fc803d00a6008c54689dd00521e6428a839d04ae236c4819308806f00dc01ec00b0bf227e201bc6d300a6008c0289469015616b47e58dc10919008e03a80a7001600f45478265150a02ac01b80230bf2014c05185ad256a480446d8a690fae18c406a80df00c6297c14d8171041e010a01ec037004617e402980a3001600f495a88d31026233c02b8a43070e0dc41d64057a942093413b403d806e008c2fc803d09fa1c440c2868905fa579a01ec00b150900de0058a8d0016008c03a80370f3217e402980a32d3201841cc827b102a24040644037951a00a601d8a8e804727e4005c0530046028c48a809d012e002c106802913fe5fe42fa9789006e5bc440888b11166158c3ba86150c2620d43ea80750b5a015c4fe9699050201844f498830d0e052c9244029801600940298023014600ec1574023814e006401185f90016014c106802900820f943b28415053602dc029805d007a4afa02ec8af110210ec01ec50314f500a6011800b00a60834014803d1506009402e81f914ba0b7c540405d9232008c2fc80531692002c10687a507ee030c53e84f31ae2026c8c697232e3222b40e980bb017a01743b886150c2622840e484cd0aca059201ec5f900a60834bc4850910760504459806114a2235cb4c92b5150100a602980410052225cbda402980a6008c00583f7005213bc2848503007a0a6c53d403d81aa) (q (ReplayFast.packedGroup 6 0x603a8001008200140134001800602ac00980750012078406c8003000207b4b8985bb0016070419d85ad07ae07ba005c009000200ec0f6400180120364001800103820cecbed80d700f5000603a80090372078400187b300020b4468a8b2f00a6007c0a4833929b5002605580030026002c03a80090156000c1688007001a08ec073955b01da0c845ae400d80ea003416880ab000e002406c8003081e007c016820d2d1a22c445987e90faa003c0948150801b00240558003002a00446fe800c802b04840034011800609140ac8339001f00ec4ff40098156000c004800f0022004ebed80068023000c11d825501d9003e055800f0016002603a80ab00060b4400387f90b760e6c0a9800903b5000603a800301560b4400387f90b760e6c12292db0001002e001825502b2017c15740038006002a007d5a1000d002e00580410032009a005c00b07de002c6e0807505a2002e01380750022005401d97130b76002c00780128017002c06c87a500be006a00ac015002e07b406c81c10156014c2fa8286802f0084005807500be05340078a2c802b004400a81ed00ea00dc2dd938f115e1fc428681ff00a6010425c801f02de049c94894dd03660cb401281be802b004403a80370b7607fc005801500ea0364b4688b30faa22c43f480370b7605440938282802327e403a802103c2017c0a6832d068a2d5c0088ba8802b0edc03a400f801e12fa008c01d00c1003e0488060801b0b240fe4009859255f2003c0410042000c164800900ea0034b47815f1a4e5e6c003800f0df215dc0e580392e9e0d52007c0070012000c164968f00ea057c1e194a71a4e00542f0857e800f002400182c9001a5a3c03a815f08a60714a5383c50786468c14084bf001e08f400392132789003e0078291087e0e7c02c400fa342168cac9948a801b057c03a80090006169c16483c32d1e00cc2098195001a0f141e182c91a4e4eec00a8207057e05fcbf19767005500361e283c30592468c94d92130b3610d42438281060e0c24062803503d2408c257802a8013169c03a800305925a3c0048015001a0d2c00f81c7272d0036001800900ea0b24006968f002a006405382c907860d5411182210b7600f42a8801104d22fb416280312a960a84014400da32a003c01785a70006002400a80a700060b2403a83c306aa104c0048223044200f42a6800d17da01e200ac273002a0cac21882db01d6511200ac0010482411c82e400f80060b24b478003059201d4007934700d6007a007c00300ea0f141648aed05924d1c011806b030a0af4584819d03762c32004c003059200fc021968f008a002400b827305920114b47801705a6468c183834b014e0054164828f018a088406c85bb001e00442d6848913fa0a845d8401780120f1416986f90d5a089c3a7804b008e17a425f82372fe2005c339811a808f1be41aa404585a60b2413c829d069e0a3c1448307045e031425a803b04ce147426d819a8087000c164813f00060b2486693471fe900fe2d3807500060b248d1834b002a1d8c011400986020a3c1488008807b0a2c3034037ad320182018c0d913f227f497389f0805f00ec291402d93f2078419c805f029900ae06c818517322e44b8881ee805327fc01481ec8007000c030401b841a05b200cc00500e900261e282fe800b006c25f803b0032148c0048005003e006c00c97b100560d3409f80831a7500ae002801b2f62002416887b32f3e161c3d991fb03ba0b4474283731402007a004c2d1000a00ec00f87b30036006400a840f0df21b948fd81dd03be5d34004851d09f259dc185974106e61e1c015813f063e100c2ce402b802a3b9c08f4009a9425b8cb7082b12f290016002803b005d0016004801b003212fc130801f014e013c015954f0a0a1e6c45787f1119e00c40058005026a03a40168e98800b0e7400240318bee5bf4b8781a726262b6a015c26100621e94a9b88b30faa00dc0158385149249e40d8403781ca278c9698b028063031c08080730a0e027c1c295dc80571e94283927b25f6002c45781b1024e55ba002d561024e4a440024009805600c400480d1031a007c04f80370016144c1ce812701b9002620780370bee0024206803c806f00c401580a7081e00dc04f804300c2013401f4043814e103c1cb8015009a09b47b3403f802a000c1368f6a806f068c01d80b280631b4c017c01b097d00b6005805f026900ae00c89dd0032048c0d0801b1622103c02f9711163200ac0ac8001069a00ec194806080571ecc00c8015063a0cb48a68ad28037006400a84b90036002c01581a102462c640dc8ab900623b5c02f8aff02b22fb406a80488057006425c801b001600ac04280b5026a1e840518503231d00ae00c84b90036002c065802b033a04942d68503013500ae00c80ab002a5a3445987d528d2103405185f91eda3f2c12080de8037002c13484b90032006c016802b005e06ec4228198805f1e8409385070a7222c445987e911da235c116802f068a16b494681690dbe09c407f402faef6040a015c02b005e02140698214805b0054b8082dd00c100ae3d2802b18a20874c21954280571e94093850724f622c43f4833d005a0bac088401b8972103c01b8127003600541cb80612e0200ac10c983f00060562015c0a7002a0e5c0309701073a0e1405580450056) (ReplayFast.packedGroup 0 0x156000400397db0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35220 : (runProg 6 (evenMask 217) (s35220,get4 s35220 0) p35220).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 51] [30] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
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
  intro h20 h34 h38 h44 h76 h82 h84 h86 h88 h94 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35220 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z7112,(R u1 Z3 1)⟩,⟨(R u15 Z761 15),(R Z4952 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5536,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2781,(R Z6432 u44 44),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z225 65),Z3672,Z7433,(R u65 Z225 65)⟩,⟨(R Z1150 u24 24),(R Z5045 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2134 u106 106),(R Z5702 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2965,Z6667,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z411 1),Z3877,Z7687,(R u1 Z411 1)⟩,⟨Z1369,Z5169,Z1369,Z1369⟩,⟨Z2358,(R Z5865 u112 112),Z2358,Z2358⟩,⟨Z3117,Z6812,Z3117,Z3117⟩⟩,⟨⟨(R u79 Z647 79),(R Z4822 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1506,(R (R Z5378 u86 86) u112 112),Z1506,Z1506⟩,⟨(R u49 Z2598 49),Z6095,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3251 127),Z6967,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,Z7151,(R u1 Z37 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R Z4974 u76 76),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1918 u102 102),(R Z5570 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),Z6480,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u38 Z262 38),Z3733,Z7577,(R u38 Z262 38)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5078 u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2217,(R Z5736 u106 106),Z2217,Z2217⟩,⟨Z2998,Z6703,Z2998,Z2998⟩⟩,⟨⟨Z462,Z4377,(R Z7730 u94 94),Z462⟩,⟨(R u20 Z1396 20),Z5192,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2399 u102 102) u106 106),Z5978,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3154 127),(R Z6838 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z691,(R Z4852 u106 106),Z691,Z691⟩,⟨Z1522,(R (R Z5408 u86 86) u112 112),Z1522,Z1522⟩,⟨Z2652,Z6147,Z2652,Z2652⟩,⟨(R u63 Z3270 63),(R Z6989 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R Z7296 u94 94),(R u1 Z104 1)⟩,⟨(R u20 Z980 20),(R (R Z4995 u76 76) u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2002 u40 40),Z5605,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6528 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3773,Z7621,(R u15 Z309 15)⟩,⟨(R Z1283 u81 81),Z5105,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5779 u112 112),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3049 127),Z6727,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4749 u76 76),Z7813,(R (R Z509 u76 76) u106 106)⟩,⟨(R u20 Z1412 20),(R Z5332 u86 86),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2511 49),Z6019,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3198,Z6880,Z3198,Z3198⟩⟩,⟨⟨(R Z720 u94 94),(R Z4898 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1631 u24 24),(R Z5447 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2695 u84 84),(R Z6250 u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3321,(R Z7029 u44 44),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z159,Z3635,Z7387,Z159⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5019 u76 76),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2083,Z5652,Z2083,Z2083⟩,⟨Z2912,(R Z6612 u44 44),Z2912,Z2912⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3842,Z7658,(R (R Z377 u24 24) u40 40)⟩,⟨Z1317,Z5135,Z1317,Z1317⟩,⟨Z2340,Z5836,Z2340,Z2340⟩,⟨(R Z3097 u44 44),Z6764,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z577,(R Z4789 u86 86),(R Z7848 u44 44),Z577⟩,⟨Z1470,(R Z5353 u86 86),Z1470,Z1470⟩,⟨(R u49 Z2542 49),Z6056,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3227 u94 94),Z6917,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4919 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u33 33),(R Z5503 u112 112),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2739 113),Z6319,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3418,Z7067,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,(R Z7120 u94 94),(R u1 Z12 1)⟩,⟨(R u15 Z765 15),(R (R Z4959 u76 76) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1852,Z5540,Z1852,Z1852⟩,⟨(R (R Z2802 u86 86) u102 102),Z6440,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,Z7458,(R u65 Z233 65)⟩,⟨(R u88 Z1156 88),(R Z5050 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u34 Z2144 34),Z5706,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2977,(R Z6679 u44 44),Z2977,Z2977⟩⟩,⟨⟨Z429,Z3881,(R Z7709 u94 94),Z429⟩,⟨Z1376,(R (R Z5174 u106 106) u112 112),Z1376,Z1376⟩,⟨(R u38 Z2362 38),(R Z5871 u112 112),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3121,(R Z6818 u94 94),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z658 79),Z4827,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,(R (R Z5390 u86 86) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2610 49),Z6100,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3255 127),(R Z6971 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3557,Z7161,(R u34 (R u1 Z44 1) 34)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R Z4978 u76 76),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨Z1923,(R Z5581 u112 112),Z1923,Z1923⟩,⟨(R u127 Z2846 127),(R Z6500 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z275,Z3741,(R Z7585 u94 94),Z275⟩,⟨Z1236,(R (R Z5084 u86 86) u112 112),Z1236,Z1236⟩,⟨Z2224,Z5746,Z2224,Z2224⟩,⟨Z3009,Z6711,Z3009,Z3009⟩⟩,⟨⟨Z475,(R Z4733 u76 76),(R Z7788 u44 44),Z475⟩,⟨Z1400,(R Z5317 u86 86),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5985 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3165 127),Z6855,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z695,(R Z4861 u106 106),Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5413 u86 86) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2662 20),Z6155,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨(R u63 Z3274 63),Z7006,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3603,Z7324,(R u65 Z118 65)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z5001 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u104 Z2009 104),Z5629,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2891 104),Z6572,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3813,(R Z7626 u44 44),(R u79 Z328 79)⟩,⟨Z1288,Z5113,Z1288,Z1288⟩,⟨Z2300,(R Z5785 u112 112),Z2300,Z2300⟩,⟨(R u127 Z3057 127),Z6732,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4755,(R Z7833 u44 44),(R u15 Z519 15)⟩,⟨Z1424,(R Z5338 u86 86),Z1424,Z1424⟩,⟨(R u49 Z2518 49),Z6025,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3202,Z6885,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z726 15),Z4902,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1655 u94 94),(R Z5457 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2699 u84 84),Z6272,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3326,Z7033,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3642,Z7392,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1075 u81 81),(R (R Z5032 u76 76) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2093,(R Z5659 u112 112),Z2093,Z2093⟩,⟨(R u49 Z2930 49),Z6618,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u104 Z383 104),Z3854,Z7665,(R u104 Z383 104)⟩,⟨Z1324,Z5140,Z1324,Z1324⟩,⟨Z2344,(R Z5844 u106 106),Z2344,Z2344⟩,⟨Z3105,Z6777,Z3105,Z3105⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4795 u86 86) u112 112),Z7852,(R Z588 u44 44)⟩,⟨Z1491,(R Z5360 u86 86),Z1491,Z1491⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6068,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨(R u63 Z3233 63),(R Z6927 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4939 u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1799,Z5510,Z1799,Z1799⟩,⟨Z2750,Z6344,Z2750,Z2750⟩,⟨Z3434,Z7078,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3527,(R Z7125 u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z786 79),(R Z4965 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1863 104),Z5549,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2806,Z6444,Z2806,Z2806⟩⟩,⟨⟨Z244,Z3703,(R Z7480 u44 44),Z244⟩,⟨(R u88 Z1162 88),(R Z5054 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u34 Z2154 34),Z5714,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z2986,(R Z6684 u44 44),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z441 65),Z3886,(R Z7721 u94 94),(R u65 Z441 65)⟩,⟨Z1387,(R Z5179 u112 112),Z1387,Z1387⟩,⟨(R u38 Z2366 38),(R Z5934 u44 44),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3127 63),Z6827,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z671,Z4836,Z671,Z671⟩,⟨Z1514,(R (R Z5397 u86 86) u106 106),Z1514,Z1514⟩,⟨(R u113 Z2624 113),Z6112,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3259 127),Z6978,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,(R Z7165 u44 44),(R u65 Z66 65)⟩,⟨Z961,(R (R Z4984 u76 76) u106 106),Z961,Z961⟩,⟨(R u38 Z1932 38),Z5585,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2852 127),(R (R Z6514 u44 44) u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3760,Z7602,(R (R Z296 u86 86) u102 102)⟩,⟨Z1259,Z5088,Z1259,Z1259⟩,⟨Z2237,Z5750,Z2237,Z2237⟩,⟨(R Z3016 u106 106),Z6716,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z483,(R Z4739 u76 76),Z7794,Z483⟩,⟨Z1404,(R (R Z5323 u86 86) u112 112),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5999,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3182,Z6862,Z3182,Z3182⟩⟩,⟨⟨Z704,Z4867,Z704,Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5417 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u20 Z2667 20),Z6163,(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨(R u127 Z3295 127),Z7013,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3615,(R Z7338 u44 44),(R u65 Z129 65)⟩,⟨Z1044,(R Z5006 u76 76),Z1044,Z1044⟩,⟨(R u104 Z2063 104),(R Z5636 u106 106),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u88 Z2898 88),(R Z6584 u44 44),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3826,Z7632,(R u79 Z340 79)⟩,⟨Z1295,(R Z5120 u106 106),Z1295,Z1295⟩,⟨Z2326,(R Z5821 u106 106),Z2326,Z2326⟩,⟨Z3068,Z6739,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z551 79),(R Z4764 u112 112),Z7840,(R u79 Z551 79)⟩,⟨(R Z1442 u84 84),(R Z5342 u86 86),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2527 113),Z6031,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3211,(R Z6890 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z731 15),(R Z4910 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5481 u106 106),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u49 Z2707 49),Z6282,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3393,Z7053,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3651,Z7414,(R (R Z192 u76 76) u84 84)⟩,⟨Z1096,(R (R Z5036 u76 76) u106 106),Z1096,Z1096⟩,⟨(R Z2107 u33 33),(R Z5668 u112 112),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2943 113),Z6624,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3862,Z7677,(R u104 Z392 104)⟩,⟨(R u82 Z1334 82),Z5146,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2349,(R (R Z5848 u106 106) u112 112),Z2349,Z2349⟩,⟨Z3109,Z6787,Z3109,Z3109⟩⟩,⟨⟨Z618,Z4799,Z618,Z618⟩,⟨(R Z1495 u94 94),(R (R Z5366 u86 86) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6080,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u63 Z3238 63),Z6934,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4944 u76 76) u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1814,Z5521,Z1814,Z1814⟩,⟨(R u38 Z2763 38),(R Z6406 u94 94),(R u38 Z2763 38),(R u38 Z2763 38)⟩,⟨Z3452,(R Z7096 u94 94),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3534,Z7143,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4969 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1886,Z5564,Z1886,Z1886⟩,⟨(R u63 Z2815 63),Z6464,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u38 Z256 38),Z3718,Z7486,(R u38 Z256 38)⟩,⟨(R u88 Z1218 88),(R Z5074 u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2189,Z5730,Z2189,Z2189⟩,⟨Z2990,Z6692,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z450 65),(R Z4097 u76 76),(R (R Z7726 u44 44) u94 94),(R u65 Z450 65)⟩,⟨Z1392,(R Z5188 u112 112),Z1392,Z1392⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z5960,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3140 63),(R (R Z6834 u44 44) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z685,(R Z4842 u106 106),Z685,Z685⟩,⟨Z1518,(R (R Z5401 u86 86) u106 106),Z1518,Z1518⟩,⟨(R u113 Z2635 113),(R Z6128 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3266 63),(R Z6983 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3578,Z7169,(R u1 Z89 1)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z4989 u76 76),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z5598,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R Z2880 u40 40),(R Z6520 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z300,Z3764,Z7609,Z300⟩,⟨Z1265,(R Z5098 u112 112),Z1265,Z1265⟩,⟨Z2276,(R Z5771 u106 106),Z2276,Z2276⟩,⟨(R u63 Z3025 63),Z6722,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z502,(R Z4745 u76 76),(R Z7809 u44 44),Z502⟩,⟨(R u20 Z1408 20),(R Z5327 u86 86),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2477 u44 44),(R Z6011 u44 44),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3194,(R Z6876 u44 44),Z3194,Z3194⟩⟩,⟨⟨Z712,(R Z4887 u106 106),Z712,Z712⟩,⟨(R Z1627 u24 24),Z5430,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2684,Z6242,Z2684,Z2684⟩,⟨Z3317,Z7023,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3619,(R Z7350 u94 94),(R u20 Z149 20)⟩,⟨Z1049,(R Z5011 u76 76),Z1049,Z1049⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z5648 u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u104 Z2902 104),Z6596,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z353,Z3830,(R Z7640 u94 94),Z353⟩,⟨Z1304,Z5128,Z1304,Z1304⟩,⟨Z2330,(R Z5832 u112 112),Z2330,Z2330⟩,⟨Z3093,Z6744,Z3093,Z3093⟩⟩,⟨⟨(R Z562 u76 76),(R Z4785 u86 86),(R Z7844 u44 44),(R Z562 u76 76)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5349 u86 86),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u113 Z2534 113),Z6043,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3220,Z6897,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z739 15),(R Z4915 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1773,(R (R Z5490 u106 106) u112 112),Z1773,Z1773⟩,⟨(R u113 Z2731 113),Z6290,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3399,(R Z7063 u44 44),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3665,(R Z7423 u94 94),(R u1 Z206 1)⟩,⟨(R Z1100 u24 24),(R (R Z5040 u76 76) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2122,Z5684,Z2122,Z2122⟩,⟨(R u113 Z2953 113),(R Z6656 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 Z397 104),Z3868,(R Z7681 u44 44),(R u104 Z397 104)⟩,⟨Z1362,Z5155,Z1362,Z1362⟩,⟨Z2354,(R Z5852 u106 106),Z2354,Z2354⟩,⟨Z3113,Z6791,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z633 15),Z4815,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1502,(R Z5370 u86 86),Z1502,Z1502⟩,⟨Z2594,Z6087,Z2594,Z2594⟩,⟨(R u63 Z3247 63),Z6959,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4948 u76 76) u86 86) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u34 Z1821 34),Z5530,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u38 Z2769 38),Z6419,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3458,Z7105,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3508,Z7114,(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R Z4953 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z1849 104),Z5537,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2790,Z6435,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z226 65),Z3680,(R (R Z7439 u44 44) u94 94),(R u65 Z226 65)⟩,⟨(R Z1151 u24 24),(R Z5046 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2135,(R Z5703 u112 112),Z2135,Z2135⟩,⟨Z2966,Z6668,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z414 1),Z3878,(R Z7702 u94 94),(R u1 Z414 1)⟩,⟨Z1370,Z5171,Z1370,Z1370⟩,⟨(R u38 Z2359 38),Z5868,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3118,Z6815,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z648 79),Z4823,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1507,(R Z5379 u86 86),Z1507,Z1507⟩,⟨(R u49 Z2606 49),Z6096,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3252 127),Z6968,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3542,(R Z7158 u44 44),(R u34 (R u1 Z39 1) 34)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R Z4975 u76 76) u112 112),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1919 u102 102),(R Z5571 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),Z6484,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u38 Z263 38),Z3735,(R Z7579 u94 94),(R u38 Z263 38)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5080 u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2218,(R Z5737 u106 106),Z2218,Z2218⟩,⟨Z3002,Z6704,Z3002,Z3002⟩⟩,⟨⟨Z470,(R Z4396 u106 106),(R Z7731 u94 94),Z470⟩,⟨Z1397,(R Z5313 u86 86),Z1397,Z1397⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z5980,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3162 127),(R Z6851 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z692,(R Z4855 u112 112),Z692,Z692⟩,⟨Z1523,(R Z5409 u86 86),Z1523,Z1523⟩,⟨(R u20 Z2654 20),(R Z6150 u44 44),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨(R u63 Z3271 63),(R Z6990 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,Z7304,(R u65 Z115 65)⟩,⟨(R u20 Z990 20),(R (R Z4998 u76 76) u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u104 Z2004 104),Z5606,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6530 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z315 15),Z3774,(R Z7623 u44 44),(R u15 Z315 15)⟩,⟨(R Z1285 u81 81),(R Z5108 u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R (R Z2293 u76 76) u112 112),Z5781,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3050 127),Z6728,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4750 u76 76),Z7815,(R (R Z511 u76 76) u106 106)⟩,⟨Z1413,(R (R Z5333 u86 86) u106 106),Z1413,Z1413⟩,⟨(R u49 Z2513 49),Z6020,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨Z3199,Z6881,Z3199,Z3199⟩⟩,⟨⟨(R Z721 u94 94),(R Z4899 u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u88 Z1649 88),(R Z5450 u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2696 u84 84),(R Z6252 u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3323,(R Z7030 u44 44),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3637,(R Z7389 u44 44),(R u20 Z160 20)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5020 u76 76),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2084,Z5653,Z2084,Z2084⟩,⟨(R u49 Z2917 49),Z6615,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3847,(R Z7662 u44 44),(R (R Z378 u24 24) u40 40)⟩,⟨Z1318,Z5136,Z1318,Z1318⟩,⟨Z2341,(R (R Z5839 u106 106) u112 112),Z2341,Z2341⟩,⟨Z3099,(R Z6768 u94 94),Z3099,Z3099⟩⟩,⟨⟨Z579,(R (R Z4792 u86 86) u106 106),Z7849,Z579⟩,⟨Z1471,(R Z5355 u86 86),Z1471,Z1471⟩,⟨(R u49 Z2543 49),(R Z6059 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3228 u94 94),Z6919,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4920 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1791 u33 33),(R Z5504 u112 112),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2743 113),(R Z6330 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3420,(R Z7071 u94 94),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3522,(R Z7122 u94 94),(R (R u1 Z18 1) u33 33)⟩,⟨(R u15 Z766 15),(R (R Z4962 u76 76) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1853,Z5541,Z1853,Z1853⟩,⟨(R (R Z2803 u86 86) u102 102),Z6441,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3697,Z7459,(R u65 Z237 65)⟩,⟨(R u88 Z1158 88),(R (R Z5051 u76 76) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u34 Z2145 34),Z5707,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z2978,(R Z6680 u44 44),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z434 65),Z3882,(R Z7710 u94 94),(R u65 Z434 65)⟩,⟨Z1377,(R Z5175 u106 106),Z1377,Z1377⟩,⟨(R u38 Z2363 38),Z5872,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3122,Z6821,Z3122,Z3122⟩⟩,⟨⟨(R u79 Z659 79),(R Z4831 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1511,(R (R Z5393 u86 86) u112 112),Z1511,Z1511⟩,⟨(R u113 Z2621 113),Z6106,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3256 127),Z6974,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3559,Z7162,(R u65 Z62 65)⟩,⟨Z917,(R Z4980 u76 76),Z917,Z917⟩,⟨(R u38 (R u34 Z1929 34) 38),(R Z5582 u112 112),(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u127 Z2847 127),(R Z6503 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z284,Z3756,(R Z7586 u94 94),Z284⟩,⟨Z1238,(R Z5085 u86 86),Z1238,Z1238⟩,⟨Z2229,(R Z5747 u112 112),Z2229,Z2229⟩,⟨(R Z3012 u106 106),Z6712,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z478,(R (R Z4735 u76 76) u86 86),(R Z7789 u44 44),Z478⟩,⟨Z1401,(R Z5319 u86 86),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5986 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3166 127),(R Z6858 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z696,Z4862,Z696,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5414 u86 86) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2664,Z6156,Z2664,Z2664⟩,⟨(R u127 Z3291 127),Z7008,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3604,Z7326,(R u65 Z126 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z5002 u76 76),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R u104 Z2010 104),Z5630,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2892 88),Z6579,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3814,Z7628,(R u79 Z331 79)⟩,⟨Z1291,Z5114,Z1291,Z1291⟩,⟨Z2317,Z5787,Z2317,Z2317⟩,⟨(R u127 Z3061 127),Z6733,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4757,(R Z7835 u44 44),(R u15 Z524 15)⟩,⟨Z1427,(R Z5339 u86 86),Z1427,Z1427⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6026,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3203,Z6886,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4905 u76 76) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5466 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,(R Z6276 u44 44),Z2700,Z2700⟩,⟨Z3327,Z7034,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3644,Z7395,(R Z189 u76 76)⟩,⟨Z1084,(R Z5033 u76 76),Z1084,Z1084⟩,⟨Z2102,Z5660,Z2102,Z2102⟩,⟨(R u49 Z2932 49),Z6619,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 Z386 104),Z3858,(R Z7673 u44 44),(R u104 Z386 104)⟩,⟨(R u82 Z1328 82),(R Z5141 u106 106),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2345,(R Z5845 u106 106),Z2345,Z2345⟩,⟨Z3106,(R Z6782 u94 94),Z3106,Z3106⟩⟩,⟨⟨(R Z589 u44 44),(R Z4796 u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1492,(R Z5361 u86 86),Z1492,Z1492⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6071,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u63 Z3234 63),Z6929,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4940 u76 76) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,(R Z5517 u112 112),Z1808,Z1808⟩,⟨Z2753,Z6348,Z2753,Z2753⟩,⟨Z3436,Z7079,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7126 u94 94),(R u65 Z23 65)⟩,⟨(R u79 Z787 79),(R Z4966 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1868 u98 98),Z5550,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u63 Z2808 63),Z6448,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z247,Z3706,(R Z7481 u44 44),Z247⟩,⟨Z1181,(R Z5055 u76 76),Z1181,Z1181⟩,⟨Z2155,Z5715,Z2155,Z2155⟩,⟨Z2987,(R Z6686 u44 44),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z446 65),(R Z4049 u76 76),(R Z7722 u94 94),(R u65 Z446 65)⟩,⟨Z1388,(R Z5183 u112 112),Z1388,Z1388⟩,⟨Z2367,Z5955,Z2367,Z2367⟩,⟨(R u63 Z3128 63),(R Z6830 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z676,Z4838,Z676,Z676⟩,⟨Z1515,(R (R Z5398 u86 86) u106 106),Z1515,Z1515⟩,⟨(R u113 Z2632 113),Z6120,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3263 127),Z6979,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3572,(R Z7166 u44 44),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z4986 u76 76),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u38 Z1934 38),Z5586,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2855,(R (R Z6515 u44 44) u94 94),Z2855,Z2855⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3761,Z7603,(R (R Z297 u86 86) u102 102)⟩,⟨Z1260,Z5090,Z1260,Z1260⟩,⟨Z2238,Z5751,Z2238,Z2238⟩,⟨(R Z3017 u106 106),Z6718,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z484,(R Z4740 u76 76),Z7795,Z484⟩,⟨(R u20 Z1405 20),(R Z5324 u86 86),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6000,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3184,Z6872,Z3184,Z3184⟩⟩,⟨⟨Z706,(R Z4879 u112 112),Z706,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5424 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2668,Z6164,Z2668,Z2668⟩,⟨(R u127 Z3297 127),Z7014,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3616,Z7341,(R u65 Z130 65)⟩,⟨Z1045,(R (R Z5008 u76 76) u112 112),Z1045,Z1045⟩,⟨(R u104 Z2066 104),(R Z5643 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 Z2899 104),Z6587,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3827,(R Z7637 u94 94),(R u79 Z343 79)⟩,⟨Z1298,(R Z5123 u112 112),Z1298,Z1298⟩,⟨Z2327,(R Z5822 u106 106),Z2327,Z2327⟩,⟨Z3071,Z6740,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z555 79),Z4765,Z7841,(R u79 Z555 79)⟩,⟨(R Z1443 u76 76),(R (R Z5345 u86 86) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u113 Z2528 113),Z6032,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3214,Z6893,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z732 15),(R Z4911 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5486,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 Z2713 49),Z6286,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3394,Z7055,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3654,Z7420,(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5037 u76 76) u106 106),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R Z2108 u33 33),Z5670,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2946 113),Z6627,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3863,(R Z7678 u44 44),(R u88 Z393 88)⟩,⟨(R Z1337 u94 94),Z5147,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u38 Z2350 38),(R (R Z5849 u106 106) u112 112),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3110,(R Z6788 u44 44),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z621 15),(R Z4806 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),(R Z5367 u86 86),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2572 113),(R Z6082 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3239 63),(R Z6941 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1815,Z5522,Z1815,Z1815⟩,⟨(R u38 Z2765 38),(R Z6407 u94 94),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3454,Z7099,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3536,Z7148,(R (R u65 Z34 65) u81 81)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4971 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1897 u33 33),(R Z5567 u106 106),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2823 63),Z6472,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z259,Z3719,Z7487,Z259⟩,⟨(R u88 Z1228 88),(R Z5075 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2212 u44 44),Z5731,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2991,Z6695,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z452 65),(R Z4161 u106 106),(R Z7727 u94 94),(R u65 Z452 65)⟩,⟨Z1393,(R Z5189 u112 112),Z1393,Z1393⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z5967,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3151 127),(R Z6835 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z688,Z4846,Z688,Z688⟩,⟨Z1519,(R (R Z5402 u86 86) u106 106),Z1519,Z1519⟩,⟨(R u113 Z2636 113),Z6135,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3267 63),(R Z6984 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,Z7170,(R u1 Z91 1)⟩,⟨(R Z969 u81 81),(R Z4990 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R u38 Z1948 38) u40 40),Z5600,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R Z2881 u24 24),(R Z6524 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z302 15),Z3765,Z7610,(R u15 Z302 15)⟩,⟨Z1267,Z5101,Z1267,Z1267⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5772 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3036 63),Z6723,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4746 u76 76),(R Z7810 u44 44),(R Z506 u76 76)⟩,⟨(R u20 Z1409 20),(R Z5328 u86 86),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2478 u40 40),(R Z6012 u44 44),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3195,(R Z6877 u44 44),Z3195,Z3195⟩⟩,⟨⟨Z715,(R Z4888 u106 106),Z715,Z715⟩,⟨(R Z1628 u24 24),(R Z5436 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2687,Z6244,Z2687,Z2687⟩,⟨Z3318,Z7026,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z150,Z3620,(R Z7351 u94 94),Z150⟩,⟨Z1063,(R (R Z5014 u76 76) u106 106),Z1063,Z1063⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5649 u112 112),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u88 Z2903 88),Z6600,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z374 u24 24),Z3831,(R Z7641 u94 94),(R Z374 u24 24)⟩,⟨Z1307,Z5130,Z1307,Z1307⟩,⟨Z2331,(R Z5833 u112 112),Z2331,Z2331⟩,⟨(R Z3094 u44 44),Z6745,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z567,(R Z4786 u86 86),(R Z7845 u44 44),Z567⟩,⟨Z1447,(R Z5350 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2537 113),Z6051,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3224,Z6898,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z741 15),(R Z4916 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1786 u33 33),(R Z5491 u106 106),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2732 113),Z6292,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3410,Z7064,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3666,Z7428,(R u1 Z207 1)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R Z5041 u76 76) u106 106),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2130 u106 106),(R (R Z5689 u106 106) u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2955 113),Z6659,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3873,Z7683,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1363,Z5156,Z1363,Z1363⟩,⟨Z2355,(R Z5853 u112 112),Z2355,Z2355⟩,⟨Z3114,Z6792,Z3114,Z3114⟩⟩,⟨⟨(R u15 Z634 15),Z4816,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,(R Z5371 u86 86),Z1503,Z1503⟩,⟨(R u49 Z2595 49),Z6088,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3248 127),(R Z6960 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z758,(R (R Z4949 u76 76) u86 86),Z758,Z758⟩,⟨(R u34 Z1822 34),Z5532,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u38 Z2772 38),Z6428,(R u38 Z2772 38),(R u38 Z2772 38)⟩,⟨Z3460,Z7106,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,Z7116,(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R Z4956 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1850 104),(R Z5538 u112 112),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2800 u102 102),Z6436,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3682,(R Z7441 u94 94),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R (R Z5047 u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u34 Z2141 34),(R Z5704 u112 112),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2971,Z6672,Z2971,Z2971⟩⟩,⟨⟨(R u1 Z415 1),Z3879,(R Z7703 u94 94),(R u1 Z415 1)⟩,⟨Z1371,(R Z5172 u106 106),Z1371,Z1371⟩,⟨Z2360,(R Z5869 u112 112),Z2360,Z2360⟩,⟨Z3119,Z6816,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z656 79),Z4824,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1508,(R Z5380 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2607 49),Z6098,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3253 127),Z6969,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,Z7159,(R u1 Z40 1)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R Z4976 u76 76),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1920 u102 102),Z5575,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),Z6492,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u38 Z266 38),Z3737,(R (R Z7583 u44 44) u94 94),(R u38 Z266 38)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5081 u86 86) u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2219,Z5740,Z2219,Z2219⟩,⟨Z3004,Z6708,Z3004,Z3004⟩⟩,⟨⟨Z471,(R Z4633 u112 112),(R Z7732 u94 94),Z471⟩,⟨Z1398,(R Z5314 u86 86),Z1398,Z1398⟩,⟨Z2401,Z5982,Z2401,Z2401⟩,⟨(R u127 Z3163 127),Z6852,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z693,Z4857,Z693,Z693⟩,⟨Z1525,(R Z5411 u86 86),Z1525,Z1525⟩,⟨(R u20 Z2656 20),(R Z6151 u44 44),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨(R u63 Z3272 63),(R Z6991 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,Z7305,(R u65 Z116 65)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u24 24),(R Z4999 u76 76),(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨(R u104 Z2006 104),Z5615,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2886,(R Z6532 u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z318 15),Z3794,(R Z7624 u44 44),(R u15 Z318 15)⟩,⟨(R Z1286 u81 81),(R Z5111 u112 112),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5783 u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3051 127),Z6729,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z512,(R Z4752 u86 86),Z7816,Z512⟩,⟨(R u20 Z1414 20),(R (R Z5336 u86 86) u112 112),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u49 Z2515 49),Z6023,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3200,Z6882,Z3200,Z3200⟩⟩,⟨⟨(R Z722 u94 94),(R Z4900 u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u88 Z1650 88),Z5451,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2697 u84 84),Z6260,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3324,Z7031,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3639,(R Z7390 u44 44),(R u20 Z161 20)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5029 u76 76) u106 106),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2089,Z5655,Z2089,Z2089⟩,⟨(R u49 Z2920 49),Z6616,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3848,Z7663,(R (R Z379 u24 24) u40 40)⟩,⟨(R u82 Z1322 82),Z5137,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2342,(R Z5840 u106 106),Z2342,Z2342⟩,⟨Z3100,(R Z6774 u44 44),Z3100,Z3100⟩⟩,⟨⟨Z586,(R Z4793 u86 86),Z7850,Z586⟩,⟨Z1473,(R (R Z5356 u86 86) u106 106),Z1473,Z1473⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6060 u94 94),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R Z3229 u94 94),Z6920,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4937 u76 76) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1796,Z5506,Z1796,Z1796⟩,⟨(R u113 Z2744 113),Z6336,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3432,Z7074,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R (R Z7123 u44 44) u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z767 15),(R Z4963 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z1861 104),(R Z5544 u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6442,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3699,Z7460,(R u65 Z238 65)⟩,⟨(R u88 Z1159 88),(R (R Z5052 u76 76) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2146,(R Z5710 u106 106),Z2146,Z2146⟩,⟨Z2981,(R Z6682 u44 44),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z437 65),Z3883,(R Z7711 u94 94),(R u65 Z437 65)⟩,⟨Z1381,(R Z5176 u106 106),Z1381,Z1381⟩,⟨Z2364,Z5890,Z2364,Z2364⟩,⟨Z3123,(R Z6824 u44 44),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z660 79),(R Z4834 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1512,(R Z5394 u86 86),Z1512,Z1512⟩,⟨(R u113 Z2622 113),Z6108,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3257 127),Z6976,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3560,(R Z7163 u44 44),(R u65 Z63 65)⟩,⟨(R u20 Z922 20),(R Z4981 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u38 (R u34 Z1930 34) 38),(R Z5583 u112 112),(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u127 Z2849 127),(R Z6504 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3758,(R Z7587 u94 94),(R Z294 u86 86)⟩,⟨Z1254,(R Z5086 u86 86),Z1254,Z1254⟩,⟨Z2235,(R Z5748 u112 112),Z2235,Z2235⟩,⟨(R Z3014 u106 106),Z6713,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z481,(R Z4737 u76 76),(R Z7790 u44 44),Z481⟩,⟨(R u20 Z1402 20),(R (R Z5320 u86 86) u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5988 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3175,Z6860,Z3175,Z3175⟩⟩,⟨⟨Z697,(R Z4864 u112 112),Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5415 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u20 Z2665 20),Z6160,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨(R u127 Z3292 127),(R Z7011 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,Z7330,(R u65 Z127 65)⟩,⟨Z1023,(R Z5004 u76 76),Z1023,Z1023⟩,⟨Z2029,(R (R Z5634 u106 106) u112 112),Z2029,Z2029⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6580,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3820,Z7629,(R u79 Z334 79)⟩,⟨Z1292,Z5115,Z1292,Z1292⟩,⟨Z2318,Z5788,Z2318,Z2318⟩,⟨(R u127 Z3062 127),Z6735,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4758,(R Z7836 u44 44),(R u15 Z531 15)⟩,⟨Z1433,(R Z5340 u86 86),Z1433,Z1433⟩,⟨(R u113 Z2525 113),Z6027,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3208,Z6888,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z728 15),(R Z4906 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5469 u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2701 49),Z6279,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3355,Z7035,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3647,Z7397,(R Z190 u84 84)⟩,⟨Z1085,(R Z5034 u76 76),Z1085,Z1085⟩,⟨(R Z2104 u33 33),Z5661,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2935,Z6620,Z2935,Z2935⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3860,Z7674,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u82 Z1329 82),(R Z5144 u112 112),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2347,(R Z5846 u106 106),Z2347,Z2347⟩,⟨Z3107,Z6784,Z3107,Z3107⟩⟩,⟨⟨(R Z590 u44 44),(R Z4797 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1493,(R Z5363 u86 86),Z1493,Z1493⟩,⟨(R u113 Z2568 113),Z6072,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3235 63),Z6930,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4941 u76 76) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1812,Z5518,Z1812,Z1812⟩,⟨(R u38 Z2756 38),Z6404,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3437,Z7080,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R Z7127 u94 94),(R u65 Z24 65)⟩,⟨(R u79 Z792 79),(R Z4967 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1871,(R Z5559 u106 106),Z1871,Z1871⟩,⟨(R u63 Z2811 63),(R Z6452 u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z249,Z3710,(R Z7482 u44 44),Z249⟩,⟨(R u88 Z1216 88),(R Z5056 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u34 Z2156 34),Z5716,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z2988,(R Z6688 u44 44),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4057 u76 76) u86 86),(R (R Z7724 u44 44) u94 94),(R u65 Z447 65)⟩,⟨Z1389,Z5186,Z1389,Z1389⟩,⟨(R u38 Z2368 38),Z5956,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3136 63),(R Z6831 u94 94),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z677,Z4839,Z677,Z677⟩,⟨Z1516,(R (R (R Z5399 u86 86) u106 106) u112 112),Z1516,Z1516⟩,⟨(R u113 Z2633 113),Z6124,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3264,Z6980,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3575,Z7167,(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z965 u81 81) u84 84),(R (R Z4987 u76 76) u112 112),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z5594 u112 112),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨Z2859,(R (R Z6516 u44 44) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3762,(R Z7607 u44 44),(R (R Z298 u86 86) u102 102)⟩,⟨Z1262,Z5091,Z1262,Z1262⟩,⟨Z2240,Z5752,Z2240,Z2240⟩,⟨Z3018,Z6719,Z3018,Z3018⟩⟩,⟨⟨Z485,(R Z4741 u76 76),Z7805,Z485⟩,⟨Z1406,(R Z5325 u86 86),Z1406,Z1406⟩,⟨(R (R Z2475 u40 40) u44 44),Z6007,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3188,Z6873,Z3188,Z3188⟩⟩,⟨⟨Z708,(R (R Z4885 u106 106) u112 112),Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5427 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2678,Z6168,Z2678,Z2678⟩,⟨(R u127 Z3299 127),Z7015,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z141,Z3617,(R Z7344 u94 94),Z141⟩,⟨Z1046,(R Z5009 u76 76),Z1046,Z1046⟩,⟨(R u104 Z2075 104),Z5644,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u88 Z2900 88),Z6588,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3828,(R (R Z7638 u44 44) u94 94),(R u79 Z346 79)⟩,⟨Z1300,Z5125,Z1300,Z1300⟩,⟨Z2328,(R Z5824 u112 112),Z2328,Z2328⟩,⟨Z3086,Z6742,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z556 79),Z4766,Z7842,(R u79 Z556 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5346 u86 86),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2530 113),Z6038,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3215,Z6895,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z735 15),(R Z4913 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R Z5488 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6287,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3395,(R Z7057 u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z194,Z3656,Z7421,Z194⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R (R Z5038 u76 76) u106 106) u112 112),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨(R Z2109 u33 33),Z5671,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u113 Z2947 113),Z6628,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 Z394 104),Z3864,(R Z7679 u44 44),(R u104 Z394 104)⟩,⟨Z1341,(R Z5150 u106 106),Z1341,Z1341⟩,⟨Z2351,(R Z5850 u106 106),Z2351,Z2351⟩,⟨Z3111,Z6789,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z622 15),Z4813,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R Z5368 u86 86),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6083 u44 44),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨(R u63 Z3241 63),Z6943,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4946 u76 76) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R Z5525 u106 106),Z1817,Z1817⟩,⟨(R u38 Z2767 38),(R Z6408 u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3455,(R Z7102 u44 44),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3538,Z7149,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4972 u76 76) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R (R Z5568 u106 106) u112 112),Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R Z6474 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u38 Z260 38),Z3722,Z7488,(R u38 Z260 38)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5076 u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2214 u44 44),(R (R Z5734 u106 106) u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2992,Z6696,Z2992,Z2992⟩⟩,⟨⟨Z459,(R Z4173 u112 112),(R Z7728 u94 94),Z459⟩,⟨Z1394,Z5190,Z1394,Z1394⟩,⟨(R (R Z2397 u106 106) u112 112),Z5968,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3152 127),(R Z6836 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z689,Z4848,Z689,Z689⟩,⟨Z1520,(R (R Z5404 u86 86) u112 112),Z1520,Z1520⟩,⟨Z2645,Z6136,Z2645,Z2645⟩,⟨(R u63 Z3268 63),(R (R Z6987 u44 44) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,Z7171,(R u1 Z92 1)⟩,⟨(R u20 Z978 20),(R Z4991 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1977,(R Z5601 u106 106),Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6525 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3769,Z7611,(R u15 Z305 15)⟩,⟨Z1268,Z5103,Z1268,Z1268⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5774,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3037 63),Z6725,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4747 u76 76) u112 112),(R Z7811 u44 44),(R (R Z507 u76 76) u106 106)⟩,⟨Z1410,(R Z5329 u86 86),Z1410,Z1410⟩,⟨(R (R Z2479 u40 40) u44 44),Z6015,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3196,Z6878,Z3196,Z3196⟩⟩,⟨⟨(R Z718 u94 94),(R Z4890 u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1629,(R Z5439 u112 112),Z1629,Z1629⟩,⟨Z2690,Z6246,Z2690,Z2690⟩,⟨Z3319,(R Z7027 u44 44),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3632,(R Z7352 u94 94),(R u20 Z153 20)⟩,⟨Z1064,(R Z5015 u76 76),Z1064,Z1064⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z5650,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6607,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3832,(R Z7642 u94 94),(R Z375 u40 40)⟩,⟨(R Z1310 u18 18),(R Z5131 u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2338,(R Z5834 u112 112),Z2338,Z2338⟩,⟨(R Z3095 u44 44),Z6746,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z568,(R Z4787 u86 86),(R Z7846 u44 44),Z568⟩,⟨Z1452,(R Z5351 u86 86),Z1452,Z1452⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6052,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R Z3225 u94 94),Z6899,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4917 u76 76) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1787 u33 33),(R Z5492 u106 106),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2733 113),(R Z6307 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3412,Z7065,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3668,(R Z7429 u44 44),(R u1 Z213 1)⟩,⟨Z1129,(R Z5042 u76 76),Z1129,Z1129⟩,⟨(R Z2131 u106 106),(R Z5690 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2956 113),Z6660,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3874,Z7685,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1364,(R Z5165 u106 106),Z1364,Z1364⟩,⟨(R u38 Z2356 38),(R Z5863 u112 112),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3115,(R Z6807 u94 94),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z645 79),Z4818,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,(R Z5372 u86 86),Z1504,Z1504⟩,⟨(R u49 Z2596 49),Z6091,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3249 127),Z6962,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4950 u76 76) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1828,Z5534,Z1828,Z1828⟩,⟨(R u38 Z2773 38),(R Z6430 u44 44),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3463,(R Z7107 u94 94),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3517,Z7117,(R u1 Z6 1)⟩,⟨(R u15 Z764 15),(R Z4958 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1851 104),Z5539,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2801 u86 86),Z6438,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,(R Z7443 u94 94),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R Z5048 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2142,Z5705,Z2142,Z2142⟩,⟨Z2972,(R Z6675 u44 44),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z426 1),Z3880,(R Z7708 u94 94),(R u1 Z426 1)⟩,⟨Z1375,(R Z5173 u106 106),Z1375,Z1375⟩,⟨Z2361,(R Z5870 u112 112),Z2361,Z2361⟩,⟨Z3120,Z6817,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z657 79),Z4825,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1509,(R Z5381 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2608 49),Z6099,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3254 127),Z6970,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3553,Z7160,(R u34 (R u1 Z42 1) 34)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R Z4977 u76 76),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R Z1922 u102 102),Z5579,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2841 127),(R Z6499 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u38 Z267 38),Z3739,(R Z7584 u94 94),(R u38 Z267 38)⟩,⟨Z1235,(R Z5082 u86 86),Z1235,Z1235⟩,⟨Z2223,Z5744,Z2223,Z2223⟩,⟨Z3006,Z6710,Z3006,Z3006⟩⟩,⟨⟨Z472,(R Z4661 u106 106),Z7773,Z472⟩,⟨(R u20 Z1399 20),(R Z5316 u86 86),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5984,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3164 127),Z6854,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z694,Z4858,Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5412 u86 86) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u20 Z2657 20),(R Z6152 u44 44),(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨(R u63 Z3273 63),(R Z7004 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3598,(R Z7321 u94 94),(R u65 Z117 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z5000 u76 76),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R u104 Z2007 104),(R Z5628 u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2888 104),Z6571,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3810,(R Z7625 u44 44),(R u15 Z320 15)⟩,⟨(R Z1287 u81 81),Z5112,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2295,(R Z5784 u112 112),Z2295,Z2295⟩,⟨(R u127 Z3056 127),Z6730,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4754,Z7817,(R u15 Z518 15)⟩,⟨Z1421,(R Z5337 u86 86),Z1421,Z1421⟩,⟨(R u49 Z2517 49),Z6024,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3201,Z6883,Z3201,Z3201⟩⟩,⟨⟨(R Z723 u94 94),Z4901,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u88 Z1652 88),Z5456,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R Z2698 u84 84),Z6264,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3325,Z7032,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z163,Z3641,(R Z7391 u44 44),Z163⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5030 u76 76),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2090,(R Z5656 u106 106),Z2090,Z2090⟩,⟨(R u49 Z2921 49),Z6617,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3849,Z7664,(R u88 Z382 88)⟩,⟨(R u82 Z1323 82),Z5138,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2343,(R (R Z5843 u106 106) u112 112),Z2343,Z2343⟩,⟨Z3101,Z6775,Z3101,Z3101⟩⟩,⟨⟨(R Z587 u44 44),(R Z4794 u86 86),Z7851,(R Z587 u44 44)⟩,⟨Z1490,(R (R Z5359 u86 86) u112 112),Z1490,Z1490⟩,⟨(R u49 Z2546 49),Z6067,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3232 63),(R Z6921 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4938 u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1797,Z5507,Z1797,Z1797⟩,⟨(R u113 Z2745 113),Z6343,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3433,(R Z7077 u44 44),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R Z7124 u94 94),(R u65 Z20 65)⟩,⟨(R u15 Z768 15),(R Z4964 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z1862 104),(R Z5547 u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6443,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3701,Z7467,(R u65 Z239 65)⟩,⟨(R u88 Z1161 88),(R (R Z5053 u76 76) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u34 Z2153 34),(R Z5713 u112 112),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2984,(R Z6683 u44 44),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z440 65),Z3885,(R Z7720 u94 94),(R u65 Z440 65)⟩,⟨Z1382,(R Z5177 u106 106),Z1382,Z1382⟩,⟨(R u38 Z2365 38),Z5918,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3124,Z6826,Z3124,Z3124⟩⟩,⟨⟨Z669,Z4835,Z669,Z669⟩,⟨Z1513,(R Z5395 u86 86),Z1513,Z1513⟩,⟨(R u113 Z2623 113),Z6110,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3258 127),(R Z6977 u44 44),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3561,(R Z7164 u44 44),(R u82 (R u65 Z64 65) 82)⟩,⟨Z960,(R Z4983 u76 76),Z960,Z960⟩,⟨(R u38 (R u34 Z1931 34) 38),Z5584,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R u127 Z2850 127),(R Z6512 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3759,(R Z7600 u44 44),(R Z295 u102 102)⟩,⟨Z1257,(R Z5087 u86 86),Z1257,Z1257⟩,⟨Z2236,(R Z5749 u112 112),Z2236,Z2236⟩,⟨(R Z3015 u106 106),Z6715,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z482,(R Z4738 u76 76),Z7791,Z482⟩,⟨(R u20 Z1403 20),(R Z5321 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5996,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3177,Z6861,Z3177,Z3177⟩⟩,⟨⟨Z702,Z4866,Z702,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5416 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u20 Z2666 20),Z6162,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨(R u127 Z3294 127),Z7012,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R Z7332 u94 94),(R u65 Z128 65)⟩,⟨Z1025,(R (R Z5005 u76 76) u106 106),Z1025,Z1025⟩,⟨(R u104 Z2062 104),(R Z5635 u106 106),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u104 Z2897 104),(R Z6583 u44 44),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z335 79),Z3823,Z7630,(R u79 Z335 79)⟩,⟨Z1294,Z5116,Z1294,Z1294⟩,⟨Z2319,(R (R Z5819 u106 106) u112 112),Z2319,Z2319⟩,⟨(R u127 Z3063 127),(R Z6737 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4761 u106 106),Z7839,(R u79 Z550 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5341 u86 86),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2526 113),Z6028,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3209,Z6889,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z730 15),(R Z4908 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5471,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z6280,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3392,Z7036,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3649,(R Z7412 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨Z1086,(R Z5035 u76 76),Z1086,Z1086⟩,⟨(R Z2105 u33 33),Z5662,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2940 113),Z6623,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3861,Z7676,(R u88 Z391 88)⟩,⟨Z1330,Z5145,Z1330,Z1330⟩,⟨Z2348,(R (R Z5847 u106 106) u112 112),Z2348,Z2348⟩,⟨Z3108,Z6785,Z3108,Z3108⟩⟩,⟨⟨(R Z591 u44 44),(R Z4798 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1494 u94 94),(R Z5365 u86 86),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2569 113),Z6079,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3237 63),Z6933,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4942 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1813,Z5519,Z1813,Z1813⟩,⟨(R u38 Z2761 38),(R Z6405 u94 94),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3439,Z7095,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3533,Z7142,(R u65 Z25 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4968 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u38 Z1873 38),(R Z5562 u112 112),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2814 63),Z6460,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z251 38),Z3716,Z7485,(R u38 Z251 38)⟩,⟨(R u88 Z1217 88),(R Z5073 u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2159 u44 44),(R Z5725 u106 106),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2989,Z6691,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4096 u76 76) u106 106),(R (R Z7725 u44 44) u94 94),(R u65 Z449 65)⟩,⟨Z1390,(R Z5187 u112 112),Z1390,Z1390⟩,⟨Z2384,Z5959,Z2384,Z2384⟩,⟨(R u63 Z3137 63),(R Z6833 u94 94),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z683,Z4841,Z683,Z683⟩,⟨Z1517,(R (R Z5400 u86 86) u106 106),Z1517,Z1517⟩,⟨(R u113 Z2634 113),(R Z6126 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨(R u63 Z3265 63),Z6981,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z88,Z3577,Z7168,Z88⟩,⟨(R (R Z966 u81 81) u84 84),(R Z4988 u76 76),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u38 (R u34 Z1942 34) 38),Z5595,(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨Z2860,(R Z6519 u94 94),Z2860,Z2860⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3763,Z7608,(R (R Z299 u86 86) u102 102)⟩,⟨Z1264,(R Z5095 u106 106),Z1264,Z1264⟩,⟨Z2241,(R (R Z5770 u106 106) u112 112),Z2241,Z2241⟩,⟨(R u63 Z3024 63),(R Z6720 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z491,(R (R Z4744 u76 76) u106 106),(R Z7808 u44 44),Z491⟩,⟨Z1407,(R Z5326 u86 86),Z1407,Z1407⟩,⟨(R (R Z2476 u40 40) u44 44),Z6008,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3190,(R Z6875 u44 44),Z3190,Z3190⟩⟩,⟨⟨Z710,(R Z4886 u106 106),Z710,Z710⟩,⟨Z1606,Z5429,Z1606,Z1606⟩,⟨Z2681,Z6234,Z2681,Z2681⟩,⟨(R Z3316 u112 112),(R Z7022 u44 44),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3618,(R (R Z7348 u44 44) u94 94),(R u20 Z147 20)⟩,⟨Z1048,(R Z5010 u76 76),Z1048,Z1048⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z5647 u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6595,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z349,Z3829,(R Z7639 u94 94),Z349⟩,⟨Z1301,Z5127,Z1301,Z1301⟩,⟨Z2329,(R Z5828 u112 112),Z2329,Z2329⟩,⟨(R Z3092 u44 44),(R Z6743 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4767,(R Z7843 u44 44),(R u79 Z557 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5348 u86 86) u112 112),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2531 113),Z6039,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3217,(R Z6896 u44 44),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4914 u76 76) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1770,(R Z5489 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2727 113),Z6288,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3397,Z7062,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3661,Z7422,(R u1 Z200 1)⟩,⟨(R (R Z1099 u18 18) u24 24),(R (R Z5039 u76 76) u106 106),(R (R Z1099 u18 18) u24 24),(R (R Z1099 u18 18) u24 24)⟩,⟨Z2121,(R Z5683 u112 112),Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R Z6655 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3866,(R Z7680 u44 44),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1343,(R Z5153 u112 112),Z1343,Z1343⟩,⟨Z2352,(R Z5851 u106 106),Z2352,Z2352⟩,⟨Z3112,Z6790,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z630 15),Z4814,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1501,(R (R Z5369 u86 86) u112 112),Z1501,Z1501⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6084 u44 44),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u63 Z3244 63),Z6945,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4947 u76 76) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1818,(R Z5528 u112 112),Z1818,Z1818⟩,⟨Z2768,Z6416,Z2768,Z2768⟩,⟨Z3456,Z7104,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3539,Z7150,(R u1 Z36 1)⟩,⟨(R u82 Z910 82),(R Z4973 u76 76),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1912,(R Z5569 u106 106),Z1912,Z1912⟩,⟨Z2829,(R Z6476 u44 44),Z2829,Z2829⟩⟩,⟨⟨Z261,Z3724,(R Z7567 u94 94),Z261⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5077 u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2215,(R Z5735 u106 106),Z2215,Z2215⟩,⟨Z2995,Z6700,Z2995,Z2995⟩⟩,⟨⟨Z460,(R (R Z4285 u86 86) u106 106),(R Z7729 u94 94),Z460⟩,⟨Z1395,Z5191,Z1395,Z1395⟩,⟨(R (R Z2398 u102 102) u112 112),Z5970,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3153 127),(R Z6837 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z690,Z4849,Z690,Z690⟩,⟨Z1521,(R Z5405 u86 86),Z1521,Z1521⟩,⟨Z2647,Z6139,Z2647,Z2647⟩,⟨(R u63 Z3269 63),(R Z6988 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z7172,(R u1 Z100 1)⟩,⟨(R u20 Z979 20),(R Z4992 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R Z2001 u40 40),(R Z5604 u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6527 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3771,Z7620,(R u15 Z308 15)⟩,⟨(R Z1282 u81 81),Z5104,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5775 u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3045 127),(R Z6726 u44 44),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4748 u76 76),Z7812,(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1411 20),(R Z5330 u86 86),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2509 49),Z6016,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3197,Z6879,Z3197,Z3197⟩⟩,⟨⟨Z719,(R Z4894 u112 112),Z719,Z719⟩,⟨(R Z1630 u24 24),Z5440,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2694,Z6248,Z2694,Z2694⟩,⟨Z3320,(R Z7028 u44 44),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3633,Z7375,(R u20 Z158 20)⟩,⟨Z1065,(R (R Z5017 u76 76) u112 112),Z1065,Z1065⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z5651,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6611 u44 44),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3837,(R Z7655 u44 44),(R (R Z376 u24 24) u40 40)⟩,⟨(R u82 Z1316 82),(R Z5134 u112 112),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2339,Z5835,Z2339,Z2339⟩,⟨(R Z3096 u44 44),Z6747,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z576,(R Z4788 u86 86),(R Z7847 u44 44),Z576⟩,⟨Z1454,(R Z5352 u86 86),Z1454,Z1454⟩,⟨Z2541,Z6055,Z2541,Z2541⟩,⟨(R Z3226 u94 94),Z6900,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4918 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u33 33),(R Z5493 u106 106),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u113 Z2738 113),(R Z6308 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3417,Z7066,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3670,Z7432,(R u65 Z221 65)⟩,⟨Z1148,(R Z5044 u76 76),Z1148,Z1148⟩,⟨(R Z2133 u106 106),(R Z5698 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2958 113),Z6664,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z3875,Z7686,Z406⟩,⟨Z1366,(R Z5168 u112 112),Z1366,Z1366⟩,⟨(R u38 Z2357 38),(R Z5864 u112 112),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3116,Z6810,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z646 79),(R Z4819 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1505,(R Z5377 u86 86),Z1505,Z1505⟩,⟨(R u49 Z2597 49),Z6092,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3250 127),(R Z6966 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4951 u76 76) u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u34 Z1834 34),(R Z5535 u106 106),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2775,(R Z6431 u44 44),Z2775,Z2775⟩,⟨Z3465,Z7110,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35220 ok35220)
