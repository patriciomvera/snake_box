import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s23501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087473688) (lf 57349) (lf 57349)) (node (lf 417827) (lf 16912449632) (lf 417827) (lf 417827)) (node (lf 8191327264458147414166) (lf 1044916484390191124) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16846250203)) (node (node (lf 10403029131) (lf 878304193596047406) (lf 10403029131) (lf 10403029131)) (node (lf 16308986035) (lf 14967046152) (lf 16308986035) (lf 16308986035)) (node (lf 1925351) (lf 118761349333028) (lf 1925351) (lf 1925351)) (lf 3195139)) (node (node (lf 86321931657363) (lf 12482723856) (lf 86321931657363) (lf 86321931657363)) (node (lf 12953559227) (lf 1004413780731969604) (lf 12953559227) (lf 12953559227)) (node (lf 15906726091) (lf 134148203970616) (lf 15906726091) (lf 15906726091)) (lf 3277107)) (node (node (lf 8043618171440365453450) (lf 85769423847452) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328513094792527882) (lf 107758314094600) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16980549875) (lf 3342691))) (node (node (node (lf 1204359) (lf 878301993364799516) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 981890277923520576) (lf 11745419399) (lf 11745419399)) (node (lf 67626072629275) (lf 891794096254402580) (lf 67626072629275) (lf 67626072629275)) (lf 139105067245805)) (node (node (lf 1140973579) (lf 107214598307894) (lf 1140973579) (lf 1140973579)) (node (lf 30239992635415) (lf 1004393986301149204) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852564549) (lf 1098997067475222566) (lf 7852564549) (lf 7852564549)) (lf 3195149)) (node (node (lf 5838921751) (lf 85772107743256) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 1062972121162809418) (lf 1564859) (lf 1564859)) (node (lf 1957999) (lf 972886384317087812) (lf 1957999) (lf 1957999)) (lf 3440961)) (node (node (lf 88521223348365) (lf 11677859886) (lf 88521223348365) (lf 88521223348365)) (node (lf 43435743043599) (lf 7231790286609372577804) (lf 43435743043599) (lf 43435743043599)) (lf 16712130775) (lf 3506545))) (node (node (node (lf 4630683653) (lf 12483584058) (lf 4630683653) (lf 4630683653)) (node (lf 837765199679471754) (lf 119853210615892) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 68725987057749) (lf 93462246801444) (lf 68725987057749) (lf 68725987057749)) (lf 974959)) (node (node (lf 1224996691971784712) (lf 13087146062) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1405158271937331224) (lf 122608834625572) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6912794663) (lf 846774590507515954) (lf 6912794663) (lf 6912794663)) (lf 3391773)) (node (node (lf 31338296188949) (lf 819738701508034584) (lf 31338296188949) (lf 31338296188949)) (node (lf 1630403) (lf 882782497342062600) (lf 1630403) (lf 1630403)) (node (lf 1657395039200723052) (lf 1098986069003305028) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3293515)) (node (node (lf 516119) (lf 12483035194) (lf 516119) (lf 516119)) (node (lf 1089990970954113218) (lf 972880883000770572) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 13872528070710259515496) (lf 3506557))) (node (node (node (lf 13356032135) (lf 14631329882) (lf 13356032135) (lf 13356032135)) (node (lf 11745419407) (lf 14965792804) (lf 11745419407) (lf 11745419407)) (node (lf 12987084341976450695200) (lf 118759872757796) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658067577)) (node (node (lf 14161207443) (lf 136352529055840) (lf 14161207443) (lf 14161207443)) (node (lf 103916399583387) (lf 1099000915765919782) (lf 103916399583387) (lf 103916399583387)) (node (lf 16712016103) (lf 945863679390810168) (lf 16712016103) (lf 16712016103)) (lf 3211559)) (node (node (lf 1269787) (lf 10469769244) (lf 1269787) (lf 1269787)) (node (lf 1035945575395639430) (lf 118758396182536) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846315731) (lf 118761349414994) (lf 16846315731) (lf 16846315731)) (lf 3473755)) (node (node (lf 4362346525) (lf 16643981390) (lf 4362346525) (lf 4362346525)) (node (lf 12544200348022960848916) (lf 891794094777729044) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 8389615731) (lf 107212852920336)))) (node (node (node (node (lf 90119) (lf 107212584943640) (lf 90119) (lf 90119)) (node (lf 160531180961796) (lf 837765195719196718) (lf 160531180961796) (lf 160531180961796)) (node (lf 16711885015) (lf 972880883537641492) (lf 16711885015) (lf 16711885015)) (lf 2072701)) (node (node (lf 11476885643) (lf 981891932828155950) (lf 11476885643) (lf 11476885643)) (node (lf 16443138197) (lf 1004384090159480844) (lf 16443138197) (lf 16443138197)) (node (lf 1925315) (lf 127557845188644) (lf 1925315) (lf 1925315)) (lf 3260675)) (node (node (lf 10537345173) (lf 14362001424) (lf 10537345173) (lf 10537345173)) (node (lf 16980091067) (lf 1044957722250641476) (lf 16980091067) (lf 16980091067)) (node (lf 16846250155) (lf 7748515319844572790844) (lf 16846250155) (lf 16846250155)) (lf 3506487)) (node (node (lf 51129505521677) (lf 9150566931048665137180) (lf 51129505521677) (lf 51129505521677)) (node (lf 15772246155) (lf 118760543928328) (lf 15772246155) (lf 15772246155)) (lf 1135043461982863588) (lf 3309929))) (node (node (node (lf 1597579) (lf 963877533110681628) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 963875879816708160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 138003407855771) (lf 945837291782946836) (lf 138003407855771) (lf 138003407855771)) (lf 139104664527037)) (node (node (lf 3154239499) (lf 107214866595898) (lf 3154239499) (lf 3154239499)) (node (lf 93696104730989123407757334) (lf 1004410478975811604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443580645) (lf 846770192461004842) (lf 16443580645) (lf 16443580645)) (lf 3375377)) (node (node (lf 14429659287) (lf 100065759117336) (lf 14429659287) (lf 14429659287)) (node (lf 96718788228421268288241696) (lf 1062972121699680338) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584210991) (lf 9002902928456405270596) (lf 7584210991) (lf 7584210991)) (lf 3178821)) (node (node (lf 6936696433977169445004) (lf 105565330604086) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 50033618231379) (lf 882782497342259212) (lf 50033618231379) (lf 50033618231379)) (lf 16577781975) (lf 3252619))) (node (node (node (lf 107762072780933) (lf 12886237248) (lf 107762072780933) (lf 107762072780933)) (node (lf 8633913991695749628042) (lf 136347495694420) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12839366271999406669852) (lf 118759201587236) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 2105583)) (node (node (lf 1812111379) (lf 119859854393428) (lf 1812111379) (lf 1812111379)) (node (lf 33539064487979) (lf 14966030372) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 8707746006181656166450) (lf 16040911047) (lf 16040911047)) (lf 3359007)) (node (node (lf 10330320810210796666888) (lf 1116976278525296664) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1459221260487139394) (lf 81370034634760) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7852679251) (lf 972888583474593862) (lf 7852679251) (lf 7852679251)) (lf 3490127)) (node (node (lf 1319055) (lf 12885540928) (lf 1319055) (lf 1319055)) (node (lf 8929206034056095482002) (lf 882782498953134092) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 136905775554777) (lf 3408255))) (node (node (node (lf 1188959098322862084) (lf 1597536) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8781505959233624260750) (lf 122609640030271) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 876645) (lf 1098981670956531748) (lf 876645) (lf 876645)) (lf 8658034801)) (node (node (lf 7748434236364146507923) (lf 702645106632753168) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109979) (lf 122606955757610) (lf 138001260109979) (lf 138001260109979)) (node (lf 1908965) (lf 1062957271447273528) (lf 1908965) (lf 1908965)) (lf 3326247)) (node (node (lf 3959644179) (lf 7084369465202851627036) (lf 3959644179) (lf 3959644179)) (node (lf 1908935) (lf 111055640920072) (lf 1908935) (lf 1908935)) (node (lf 2007157) (lf 9003056058540317540434) (lf 2007157) (lf 2007157)) (lf 3318163)) (node (node (lf 6509830169) (lf 786516) (lf 6509830169) (lf 6509830169)) (node (lf 65426781003847) (lf 1044916484390027284) (lf 65426781003847) (lf 65426781003847)) (lf 8255332443) (lf 107214061027344)))) (node (node (node (node (lf 155659) (lf 107212585041944) (lf 155659) (lf 155659)) (node (lf 1315106069256880132) (lf 864791191529979958) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 136354006220952) (lf 7453367392674450538516) (lf 136354006220952) (lf 136354006220952)) (lf 68727329366109)) (node (node (lf 15944059559947) (lf 107214061568046) (lf 15944059559947) (lf 15944059559947)) (node (lf 134153036513428) (lf 1004410478438940684) (lf 134153036513428) (lf 134153036513428)) (node (lf 1876069) (lf 134148203970596) (lf 1876069) (lf 1876069)) (lf 3326211)) (node (node (lf 1237015) (lf 16643981328) (lf 1237015) (lf 1237015)) (node (lf 139101174472861) (lf 1004413780866187334) (lf 139101174472861) (lf 139101174472861)) (node (lf 68727060930667) (lf 9002893916859104002108) (lf 68727060930667) (lf 68727060930667)) (lf 3309881)) (node (node (lf 51131384569869) (lf 1134992876326617116) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663117) (lf 1098993765584617480) (lf 1663117) (lf 1663117)) (lf 8121147479) (lf 3244397))) (node (node (node (lf 872488965) (lf 1135014318951071772) (lf 872488965) (lf 872488965)) (node (lf 32438747488267) (lf 117653516222542) (lf 32438747488267) (lf 32438747488267)) (node (lf 1126021967331803290) (lf 1062968269248233492) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 1153060609606910140)) (node (node (lf 5301985295) (lf 107214866743354) (lf 5301985295) (lf 5301985295)) (node (lf 855784546461073558) (lf 122610043224084) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16443547845) (lf 7305793452179133595690) (lf 16443547845) (lf 16443547845)) (lf 3522833)) (node (node (lf 14429642887) (lf 10201235480) (lf 14429642887) (lf 14429642887)) (node (lf 17248559293) (lf 127558315868264) (lf 17248559293) (lf 17248559293)) (node (lf 7449731119) (lf 8560235113882099269700) (lf 7449731119) (lf 7449731119)) (lf 3293509)) (node (node (lf 846763051944411276) (lf 12214599734) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 63228026216531) (lf 7231889365801174908940) (lf 63228026216531) (lf 63228026216531)) (lf 2039929) (lf 3506553))) (node (node (node (lf 2617319431) (lf 639043) (lf 2617319431) (lf 2617319431)) (node (lf 11142112669538808283150) (lf 1117012562409160794) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 778331) (lf 108856349229092) (lf 778331) (lf 778331)) (lf 2056431)) (node (node (lf 3422773267) (lf 981902379597906006) (lf 3422773267) (lf 3422773267)) (node (lf 32439015923739) (lf 1004400584578973734) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076870068535266164902) (lf 1098976173398655026) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522847)) (node (node (lf 119307280507029) (lf 95667980976156) (lf 119307280507029) (lf 119307280507029)) (node (lf 11953940565910645915652) (lf 107756703219720) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255332403) (lf 1062968272603676742) (lf 8255332403) (lf 8255332403)) (lf 3391829)) (node (node (lf 1564827) (lf 12885688384) (lf 1564827) (lf 1564827)) (node (lf 64327135158341) (lf 972886380558991372) (lf 64327135158341) (lf 64327135158341)) (lf 136905641238745) (lf 3539327))) (node (node (node (lf 1812045835) (lf 1597552) (lf 1812045835) (lf 1812045835)) (node (lf 32439284424723) (lf 14965571592) (lf 32439284424723) (lf 32439284424723)) (node (lf 942187) (lf 107758314094628) (lf 942187) (lf 942187)) (lf 8657969217)) (node (node (lf 15944596496389) (lf 83569326358544) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227824150619963546) (lf 1004413779524010034) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315742795) (lf 118761349333048) (lf 7315742795) (lf 7315742795)) (lf 3309867)) (node (node (lf 10537361547) (lf 864776895999770652) (lf 10537361547) (lf 10537361547)) (node (lf 15638143173) (lf 882808885621522440) (lf 15638143173) (lf 15638143173)) (node (lf 68727597867109) (lf 1062977069904658536) (lf 68727597867109) (lf 68727597867109)) (lf 3473761)) (node (node (lf 10805813401) (lf 14362083414) (lf 10805813401) (lf 10805813401)) (node (lf 12618104422856248672278) (lf 972868788909555732) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8255135803) (lf 13086916624)))) (node (node (node (node (lf 1204357) (lf 10940022812) (lf 1204357) (lf 1204357)) (node (lf 10846928735012479320070) (lf 1116992771199991862) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51133398278171) (lf 8560172037099036901396) (lf 51133398278171) (lf 51133398278171)) (lf 114852675792889672658419804)) (node (node (lf 1206980094170578948) (lf 107214598160438) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1499191) (lf 122610043158540) (lf 1499191) (lf 1499191)) (node (lf 7047258149) (lf 846767993437749286) (lf 7047258149) (lf 7047258149)) (lf 3227913)) (node (node (lf 5838675991) (lf 105559559241744) (lf 5838675991) (lf 5838675991)) (node (lf 516155) (lf 1099000917913403462) (lf 516155) (lf 516155)) (node (lf 1639378441399517284) (lf 1098997068951617596) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3277117)) (node (node (lf 85837127663780156267462668) (lf 11677630510) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613965) (lf 134154915053576) (lf 1613965) (lf 1613965)) (lf 7986798647) (lf 3375473))) (node (node (node (lf 1409392645) (lf 13087653934) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 117654187327566) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 53332555816989) (lf 9003074038853966594068) (lf 53332555816989) (lf 53332555816989)) (lf 1056887)) (node (node (lf 9346855575561) (lf 13086916686) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558553) (lf 122606955348004) (lf 35737953558553) (lf 35737953558553)) (node (lf 7047274567) (lf 8707746001783609655338) (lf 7047274567) (lf 7047274567)) (lf 3375385)) (node (node (lf 13745439023113) (lf 10201464856) (lf 13745439023113) (lf 13745439023113)) (node (lf 581699) (lf 666609712007053320) (lf 581699) (lf 581699)) (node (lf 62129856946281) (lf 1044953873959944260) (lf 62129856946281) (lf 62129856946281)) (lf 3293511)) (node (node (lf 270351) (lf 105565599039546) (lf 270351) (lf 270351)) (node (lf 102158438020456222141603906) (lf 945832893065134092) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 70926621122665) (lf 3244411))) (node (node (node (lf 11208351879) (lf 688195) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943849737030778894) (lf 138546787516512) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1827031) (lf 129749620293668) (lf 1827031) (lf 1827031)) (lf 2023615)) (node (node (lf 10403094675) (lf 119859854442586) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 1004413778718703654) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1621357445551800420) (lf 1062952873400696888) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3260709)) (node (node (lf 972865490711134356) (lf 10469621788) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 47834057990151) (lf 127550328438792) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443662547) (lf 9002956974950468698186) (lf 16443662547) (lf 16443662547)) (lf 3490135)) (node (node (lf 8191210140627507527822) (lf 688206) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51132995510293) (lf 1098997065730392076) (lf 51132995510293) (lf 51132995510293)) (lf 1121531563521933528) (lf 107214866432035))) (node (node (node (lf 2885902347) (lf 16912769148) (lf 2885902347) (lf 2885902347)) (node (lf 11289920815357025861650) (lf 122608700391432) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1925349) (lf 118760543928356) (lf 1925349) (lf 1925349)) (lf 17249018049)) (node (node (lf 10182981046451145187346) (lf 864776894657298448) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 68723839311931) (lf 122609640030264) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181262891) (lf 127557845188664) (lf 7181262891) (lf 7181262891)) (lf 3506479)) (node (node (lf 14698111123) (lf 963856087936253980) (lf 14698111123) (lf 14698111123)) (node (lf 58829979639883) (lf 891820483057057800) (lf 58829979639883) (lf 58829979639883)) (lf 13724918087124272316500) (lf 3162467)) (node (node (lf 1335331) (lf 14630649946) (lf 1335331) (lf 1335331)) (node (lf 119311441748119) (lf 891794094777892884) (lf 119311441748119) (lf 119311441748119)) (lf 16980599003) (lf 138551552344080))))) (node (node (node (node (node (lf 90117) (lf 878301993096364056) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 16643981424) (lf 1368227) (lf 1368227)) (node (lf 9076798002144061571222) (lf 1098959680723943444) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16846250171)) (node (node (lf 11476770955) (lf 107214061289518) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 14966030344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1990887) (lf 115454895603748) (lf 1990887) (lf 1990887)) (lf 3219847)) (node (node (lf 10268876947) (lf 12885426192) (lf 10268876947) (lf 10268876947)) (node (lf 106115557187741) (lf 1004418178778546244) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906726059) (lf 1062977062656868408) (lf 15906726059) (lf 15906726059)) (lf 3326259)) (node (node (lf 1286173) (lf 1116978477548601372) (lf 1286173) (lf 1286173)) (node (lf 12175328519691862294538) (lf 1044942872669356040) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16980582645) (lf 3178857))) (node (node (node (lf 1335431) (lf 878304192388087836) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 105559559405632) (lf 15503581351) (lf 15503581351)) (node (lf 104575551798932480008470554) (lf 972888580119150612) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 139105067180221)) (node (node (lf 1140973575) (lf 107214598438966) (lf 1140973575) (lf 1140973575)) (node (lf 65424633258023) (lf 1004396185324437524) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852564517) (lf 7231925411090868355114) (lf 7852564517) (lf 7852564517)) (lf 3244301)) (node (node (lf 10268893331) (lf 7084252369413516525592) (lf 10268893331) (lf 10268893331)) (node (lf 1564855) (lf 1099000918181838922) (lf 1564855) (lf 1564855)) (node (lf 7584211051) (lf 891820484533469252) (lf 7584211051) (lf 7584211051)) (lf 3506497)) (node (node (lf 103914654638229) (lf 136351119769646) (lf 103914654638229) (lf 103914654638229)) (node (lf 12322920488879339945998) (lf 972858892767887372) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 16712130743) (lf 3539313))) (node (node (node (lf 4630814725) (lf 12482797626) (lf 4630814725) (lf 4630814725)) (node (lf 1053944579064422562) (lf 119854284357716) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53332555767837) (lf 118758664650788) (lf 53332555767837) (lf 53332555767837)) (lf 115457138689183988937637950)) (node (node (lf 1224996691971768328) (lf 138551552344142) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1405189058732695606) (lf 122609103093796) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16040927463) (lf 882803388063350834) (lf 16040927463) (lf 16040927463)) (lf 3473693)) (node (node (lf 31337759285257) (lf 819738702581776408) (lf 31337759285257) (lf 31337759285257)) (node (lf 1663171) (lf 118756651139080) (lf 1663171) (lf 1663171)) (node (lf 1657395039200723048) (lf 8707908145663846449220) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3342667)) (node (node (lf 86441664369572614215221262) (lf 12483166266) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 981902380672499858) (lf 8560136003903971360780) (lf 981902380672499858) (lf 981902380672499858)) (lf 13872528070710259515448) (lf 3539325))) (node (node (node (lf 891803995751956615) (lf 786467) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 16040452263) (lf 122608700391487) (lf 16040452263) (lf 16040452263)) (node (lf 12987084341976450695200) (lf 103360267517988) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658067569)) (node (node (lf 12013756563) (lf 138551552344160) (lf 12013756563) (lf 12013756563)) (node (lf 138001394393259) (lf 1004410480452206634) (lf 138001394393259) (lf 138001394393259)) (node (lf 1908967) (lf 118760409694264) (lf 1908967) (lf 1908967)) (lf 3227943)) (node (node (lf 1946378259) (lf 10469900316) (lf 1946378259) (lf 1946378259)) (node (lf 1630405) (lf 882798990016725000) (lf 1630405) (lf 1630405)) (node (lf 16846315699) (lf 1098997070428012626) (lf 16846315699) (lf 16846315699)) (lf 3490139)) (node (node (lf 6509830173) (lf 16912449614) (lf 6509830173) (lf 6509830173)) (node (lf 12544308438262509879316) (lf 945837291111481364) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 8389615723) (lf 1335312)))) (node (node (node (node (lf 155655) (lf 963859940656201752) (lf 155655) (lf 155655)) (node (lf 160535408844834) (lf 1116988373153349678) (lf 160535408844834) (lf 160535408844834)) (node (lf 14564384921) (lf 846758099980615700) (lf 14564384921) (lf 14564384921)) (lf 68727732084845)) (node (node (lf 13624500363) (lf 107214061436974) (lf 13624500363) (lf 13624500363)) (node (lf 16443220117) (lf 122604942032908) (lf 16443220117) (lf 16443220117)) (node (lf 1990851) (lf 129756868476964) (lf 1990851) (lf 1990851)) (lf 3285391)) (node (node (lf 10268876933) (lf 14630469648) (lf 10268876933) (lf 10268876933)) (node (lf 139100906021021) (lf 1062957271447273535) (lf 139100906021021) (lf 139100906021021)) (node (lf 15772246187) (lf 972885284268572732) (lf 15772246187) (lf 15772246187)) (lf 3178809)) (node (node (lf 33537050976269) (lf 9298140883638609985564) (lf 33537050976269) (lf 33537050976269)) (node (lf 1053962173196812426) (lf 118760812396552) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2023543) (lf 3506539))) (node (node (node (lf 1335443) (lf 981891931620196380) (lf 1335443) (lf 1335443)) (node (lf 1908903) (lf 105560633245760) (lf 1908903) (lf 1908903)) (node (lf 1126021967331868874) (lf 9002956945263654748180) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 1153060609606975724)) (node (node (lf 5301723147) (lf 107214866645050) (lf 5301723147) (lf 5301723147)) (node (lf 100617327796375) (lf 1004411578487455764) (lf 100617327796375) (lf 100617327796375)) (node (lf 15638241477) (lf 882798990016839722) (lf 15638241477) (lf 15638241477)) (lf 3440913)) (node (node (lf 12282159251) (lf 102264782405656) (lf 12282159251) (lf 12282159251)) (node (lf 11806492703664705601568) (lf 1098993765584617535) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449960527) (lf 972888583340376132) (lf 7449960527) (lf 7449960527)) (lf 3195205)) (node (node (lf 720662262378037388) (lf 12214452278) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 63227757764691) (lf 891789696731217932) (lf 63227757764691) (lf 63227757764691)) (lf 16577781943) (lf 3375481))) (node (node (node (lf 1105927) (lf 12885450816) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 138546787385428) (lf 1433647) (lf 1433647)) (node (lf 12839492372788973043740) (lf 97862709297188) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2105567)) (node (node (lf 3422724115) (lf 6443139107) (lf 3422724115) (lf 3422724115)) (node (lf 67624059232307) (lf 127558314950692) (lf 67624059232307) (lf 67624059232307)) (node (lf 16040911015) (lf 972886383109128242) (lf 16040911015) (lf 16040911015)) (lf 3440927)) (node (node (lf 10330428900450345598996) (lf 1116976278525345816) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1459212463387459588) (lf 93461307228168) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7852679219) (lf 945864779573641286) (lf 7852679219) (lf 7852679219)) (lf 3539279)) (node (node (lf 1826977) (lf 12885590080) (lf 1826977) (lf 1826977)) (node (lf 51132995625029) (lf 8560172032700990390284) (lf 51132995625029) (lf 51132995625029)) (lf 136905775456473) (lf 3441023))) (node (node (node (lf 1188963496369373188) (lf 917539) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1581231) (lf 14967046207) (lf 1581231) (lf 1581231)) (node (lf 942181) (lf 891820483057057828) (lf 942181) (lf 942181)) (lf 8658034785)) (node (node (lf 1220629) (lf 10200743952) (lf 1220629) (lf 1220629)) (node (lf 7010609527555859234970) (lf 1062972119015325738) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2040041) (lf 1098986069003108408) (lf 2040041) (lf 2040041)) (lf 3162411)) (node (node (lf 3959644171) (lf 819740899725983772) (lf 3959644171) (lf 3959644171)) (node (lf 15638143175) (lf 14495973384) (lf 15638143175) (lf 15638143175)) (node (lf 68727597867123) (lf 127557845188700) (lf 68727597867123) (lf 68727597867123)) (lf 3375457)) (node (node (lf 4362346513) (lf 917588) (lf 4362346513) (lf 4362346513)) (node (lf 47834326425623) (lf 1062930883167944724) (lf 47834326425623) (lf 47834326425623)) (lf 8255332411) (lf 107214597963792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116999920173121560) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1116992771199762486) (lf 1368103) (lf 1368103)) (node (lf 1794139) (lf 7748515297854340235284) (lf 1794139) (lf 1794139)) (lf 68727329366077)) (node (node (lf 15944059559941) (lf 1135014320159031342) (lf 15944059559941) (lf 15944059559941)) (node (lf 16376021140) (lf 1004411577950584844) (lf 16376021140) (lf 16376021140)) (node (lf 7315726437) (lf 1062977062656868388) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 1677910035) (lf 16912449552) (lf 1677910035) (lf 1677910035)) (node (lf 16980091037) (lf 1004418178912763974) (lf 16980091037) (lf 16980091037)) (node (lf 68727060930661) (lf 8560199080687033729084) (lf 68727060930661) (lf 68727060930661)) (lf 3359035)) (node (node (lf 85837127537679366701088780) (lf 9298275991627431346204) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15906463941) (lf 14496268296) (lf 15906463941) (lf 15906463941)) (lf 8121147447) (lf 3260781))) (node (node (node (lf 1409359877) (lf 11677319203) (lf 1409359877) (lf 1409359877)) (node (lf 58827831894059) (lf 119852807913550) (lf 58827831894059) (lf 58827831894059)) (node (lf 9224371956382669815962) (lf 1044916484390486036) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1139548161054703804)) (node (node (lf 11745222795) (lf 107214866874426) (lf 11745222795) (lf 11745222795)) (node (lf 1107989974220161190) (lf 122605479362580) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1099008067021611204) (lf 7453367404769078444074) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3277077)) (node (node (lf 14429905047) (lf 117657945423896) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151776) (lf 129757339123820) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040943791) (lf 8707809066472044118084) (lf 16040943791) (lf 16040943791)) (lf 3342661)) (node (node (lf 846764701413179532) (lf 12214730806) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 50033618214931) (lf 6936777489418304241676) (lf 50033618214931) (lf 50033618214931)) (lf 66528440393833) (lf 3539321))) (node (node (node (lf 4764803079) (lf 1597518) (lf 4764803079) (lf 4764803079)) (node (lf 11142328850567594852390) (lf 1135026961187078234) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 778327) (lf 14495973412) (lf 778327) (lf 778327)) (lf 2056415)) (node (node (lf 5570256915) (lf 117660831187030) (lf 5570256915) (lf 5570256915)) (node (lf 67623924949035) (lf 122606687027238) (lf 67623924949035) (lf 67623924949035)) (node (lf 1908841) (lf 882808885621522488) (lf 1908841) (lf 1908841)) (lf 3178789)) (node (node (lf 119307817394325) (lf 100066027552796) (lf 119307817394325) (lf 119307817394325)) (node (lf 1613957) (lf 108856349065224) (lf 1613957) (lf 1613957)) (node (lf 7718199347) (lf 1062958370959097926) (lf 7718199347) (lf 7718199347)) (lf 3424597)) (node (node (lf 1826971) (lf 12885819456) (lf 1826971) (lf 1826971)) (node (lf 46734814781461) (lf 118756651794444) (lf 46734814781461) (lf 46734814781461)) (lf 141303956185305) (lf 1335363))) (node (node (node (lf 2885787659) (lf 16644333688) (lf 2885787659) (lf 2885787659)) (node (lf 63225878470707) (lf 122606686879752) (lf 63225878470707) (lf 63225878470707)) (node (lf 876579) (lf 1044942872669356068) (lf 876579) (lf 876579)) (lf 8657838145)) (node (node (lf 46731190542357) (lf 1116976278524854288) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227823600260169882) (lf 122607492628530) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315742763) (lf 115454895603768) (lf 7315742763) (lf 7315742763)) (lf 3326251)) (node (node (lf 12550643867) (lf 8043645193033766928412) (lf 12550643867) (lf 12550643867)) (node (lf 1908953) (lf 909830483788398600) (lf 1908953) (lf 1908953)) (node (lf 68727597867093) (lf 1099008065946943596) (lf 68727597867093) (lf 68727597867093)) (lf 3490145)) (node (node (lf 12953329821) (lf 14362214486) (lf 12953329821) (lf 12953329821)) (node (lf 12618104422856248573974) (lf 7231889370199221420052) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 114248065300118170422165562) (lf 117660831105040)))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1335429) (lf 1335429)) (node (lf 10847144907794593103878) (lf 864793389479493690) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 67626206978123) (lf 8707745989688981749780) (lf 67626206978123) (lf 67626206978123)) (lf 114852675792889672658288700)) (node (node (lf 10537246859) (lf 107214598209590) (lf 10537246859) (lf 10537246859)) (node (lf 31339772796967) (lf 122604942491660) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852630117) (lf 846767995585265702) (lf 7852630117) (lf 7852630117)) (lf 3293449)) (node (node (lf 3691175955) (lf 1116998268757737488) (lf 3691175955) (lf 3691175955)) (node (lf 516151) (lf 1004418179181199434) (lf 516151) (lf 516151)) (node (lf 16980484331) (lf 1044938474623041596) (lf 16980484331) (lf 16980484331)) (lf 3350935)) (node (node (lf 85837127663781805736230924) (lf 117659421818926) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1941645) (lf 134148203970568) (lf 1941645) (lf 1941645)) (lf 7986667575) (lf 3441009))) (node (node (node (lf 2483134469) (lf 12215148598) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649227) (lf 119853210615886) (lf 102816082649227) (lf 102816082649227)) (node (lf 68725718605909) (lf 91263223513124) (lf 68725718605909) (lf 68725718605909)) (lf 1056879)) (node (node (lf 18143082815497) (lf 117660831105102) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524816023607) (lf 122607492284452) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047274535) (lf 9002893906963499352106) (lf 7047274535) (lf 7047274535)) (lf 3424537)) (node (node (lf 31337759301653) (lf 136349643374616) (lf 31337759301653) (lf 31337759301653)) (node (lf 614467) (lf 76968229961736) (lf 614467) (lf 614467)) (node (lf 70926084186217) (lf 1062968272469459012) (lf 70926084186217) (lf 70926084186217)) (lf 3342663)) (node (node (lf 221207) (lf 12482936890) (lf 221207) (lf 221207)) (node (lf 102158438002440724053245970) (lf 118756651499532) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 70926621122617) (lf 3375485))) (node (node (node (lf 13355835527) (lf 1597524) (lf 13355835527) (lf 13355835527)) (node (lf 11745452199) (lf 1135043453861691488) (lf 11745452199) (lf 11745452199)) (node (lf 70925010313249) (lf 134148203675684) (lf 70925010313249) (lf 70925010313249)) (lf 1958079)) (node (node (lf 12013707411) (lf 119859854573658) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124557991190806554) (lf 1004418176765280294) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1621361843598311524) (lf 1098981670956531768) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3309861)) (node (node (lf 118757524684948) (lf 10469670940) (lf 118757524684948) (lf 118757524684948)) (node (lf 12027736546106338197510) (lf 129749620129800) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443662515) (lf 1044953874362597450) (lf 16443662515) (lf 16443662515)) (lf 3539287)) (node (node (lf 1318945) (lf 14630469710) (lf 1318945) (lf 1318945)) (node (lf 64327672045589) (lf 81367618846740) (lf 64327672045589) (lf 64327672045589)) (lf 1153058410315186392) (lf 13086916643))) (node (node (node (lf 5033385995) (lf 16912449603) (lf 5033385995) (lf 5033385995)) (node (lf 12550856883) (lf 122608834625544) (lf 12550856883) (lf 12550856883)) (node (lf 1990885) (lf 108857825738788) (lf 1990885) (lf 1990885)) (lf 141304157634752)) (node (node (lf 10182981044251920580612) (lf 85768349646864) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723570860061) (lf 1004410481660166204) (lf 68723570860061) (lf 68723570860061)) (node (lf 109412288176133265261412394) (lf 129756868476984) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3522863)) (node (node (lf 12550627467) (lf 963856087936303132) (lf 12550627467) (lf 12550627467)) (node (lf 50033081278475) (lf 909834881834975240) (lf 50033081278475) (lf 50033081278475)) (lf 13724936101522781798484) (lf 3195235)) (node (node (lf 303139) (lf 138553095848026) (lf 303139) (lf 303139)) (node (lf 135804116164807) (lf 945837291111645204) (lf 135804116164807) (lf 135804116164807)) (lf 16980598971) (lf 10200834072))))) (node (node (node (node (node (lf 155653) (lf 878304192119652376) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 16912449648) (lf 1400995) (lf 1400995)) (node (lf 9076798002144061472918) (lf 7231970434992514236436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16846119099)) (node (node (lf 13624254603) (lf 107214061338670) (lf 13624254603) (lf 13624254603)) (node (lf 12685041813) (lf 129757338238984) (lf 12685041813) (lf 12685041813)) (node (lf 1892547) (lf 1098993765584617508) (lf 1892547) (lf 1892547)) (lf 3227907)) (node (node (lf 10537312403) (lf 638992) (lf 10537312403) (lf 10537312403)) (node (lf 139101174472891) (lf 122610043617348) (lf 139101174472891) (lf 139101174472891)) (node (lf 16040943787) (lf 1099008059235991608) (lf 16040943787) (lf 16040943787)) (lf 3359031)) (node (node (lf 33537051025429) (lf 1134992876326518812) (lf 33537051025429) (lf 33537051025429)) (node (lf 15772377291) (lf 1062957271447273480) (lf 15772377291) (lf 15772377291)) (lf 16712114405) (lf 3211625))) (node (node (node (lf 1204363) (lf 107212853329948) (lf 1204363) (lf 1204363)) (node (lf 12282290311) (lf 105560633147456) (lf 12282290311) (lf 12282290311)) (node (lf 104576584825608357357961242) (lf 9002920916466635718676) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141304224719085)) (node (node (lf 3154255887) (lf 1116999922186387510) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855654) (lf 1004400583371014164) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6778560549) (lf 7748434245155675324458) (lf 6778560549) (lf 6778560549)) (lf 3293453)) (node (node (lf 10268893319) (lf 702645111196188696) (lf 10268893319) (lf 10268893319)) (node (lf 1564847) (lf 122610043732050) (lf 1564847) (lf 1564847)) (node (lf 7584211047) (lf 8560181070686570725444) (lf 7584211047) (lf 7584211047)) (lf 3522881)) (node (node (lf 103914654638221) (lf 138550143057966) (lf 103914654638221) (lf 103914654638221)) (node (lf 12322920488879339913230) (lf 9002677717688710758412) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16577880279) (lf 3277173))) (node (node (node (lf 10000375941) (lf 13087752250) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 1117012562409111636) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 68725987057693) (lf 1062942977795899428) (lf 68725987057693) (lf 68725987057693)) (lf 2105595)) (node (node (lf 1204243) (lf 117660831105108) (lf 1204243) (lf 1204243)) (node (lf 1405189058732695576) (lf 122609640030244) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 16577798375) (lf 945853783786061874) (lf 16577798375) (lf 16577798375)) (lf 3490077)) (node (node (lf 31338296188937) (lf 864774697781821464) (lf 31338296188937) (lf 31338296188937)) (node (lf 1728707) (lf 81366276538376) (lf 1728707) (lf 1728707)) (node (lf 1657395039200706664) (lf 9003056050843736145988) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3359055)) (node (node (lf 1319067) (lf 136351925076026) (lf 1319067) (lf 1319067)) (node (lf 1089988771729391762) (lf 7305793435686459179020) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 13872528070710259417144) (lf 3359103))) (node (node (node (lf 13745036271623) (lf 1335392) (lf 13745036271623) (lf 13745036271623)) (node (lf 96218744414351) (lf 122608834625599) (lf 96218744414351) (lf 96218744414351)) (node (lf 1585337444088922144) (lf 1044938474622779428) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 8658067553)) (node (node (lf 14161240211) (lf 136352529055856) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393243) (lf 1004413778987139114) (lf 138001394393243) (lf 138001394393243)) (node (lf 16712016101) (lf 107758314094648) (lf 16712016101) (lf 16712016101)) (lf 3260711)) (node (node (lf 3959660571) (lf 136349911810076) (lf 3959660571) (lf 3959660571)) (node (lf 14564253893) (lf 882803388063301640) (lf 14564253893) (lf 14564253893)) (node (lf 16309182643) (lf 1044950569250947154) (lf 16309182643) (lf 16309182643)) (lf 3539291)) (node (node (lf 2214797329) (lf 14362001492) (lf 2214797329) (lf 2214797329)) (node (lf 12544308438262509764628) (lf 118757188206612) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8389615707) (lf 548880)))) (node (node (node (node (lf 286727) (lf 963877532842246168) (lf 286727) (lf 286727)) (node (lf 1315106069256880132) (lf 864791189650931766) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 136903762043033) (lf 8707709960891962720276) (lf 136903762043033) (lf 136903762043033)) (lf 68727732019293)) (node (node (lf 7453250302387237781643) (lf 95665028186147) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12617924756) (lf 1004393985764278284) (lf 12617924756) (lf 12617924756)) (node (lf 1990819) (lf 134154915053604) (lf 1990819) (lf 1990819)) (lf 3293443)) (node (node (lf 10537312389) (lf 786448) (lf 10537312389) (lf 10537312389)) (node (lf 12953559197) (lf 1062972120760156228) (lf 12953559197) (lf 12953559197)) (node (lf 9224444023324234301610) (lf 8560172059089269456956) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3211577)) (node (node (lf 51129237020685) (lf 85769423945756) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663173) (lf 118761349333000) (lf 1663173) (lf 1663173)) (lf 8121147507) (lf 3178861))) (node (node (node (lf 1597587) (lf 107212853477404) (lf 1597587) (lf 1597587)) (node (lf 1900710) (lf 1116998268757999680) (lf 1900710) (lf 1900710)) (node (lf 999919527894007962) (lf 118757188665364) (lf 999919527894007962) (lf 999919527894007962)) (lf 9445872513900345131196)) (node (node (lf 3154239495) (lf 963877535123947578) (lf 3154239495) (lf 3154239495)) (node (lf 135801968418983) (lf 1004413777510744084) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443613413) (lf 1044928579018096682) (lf 16443613413) (lf 16443613413)) (lf 3457297)) (node (node (lf 14429642899) (lf 105563317338136) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705568800) (lf 1099000918718709842) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449927759) (lf 972892981386952772) (lf 7449927759) (lf 7449927759)) (lf 3227973)) (node (node (lf 846764701413228692) (lf 12214501430) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 47834460741651) (lf 1098955282677268492) (lf 47834460741651) (lf 47834460741651)) (lf 16577650871) (lf 3424633))) (node (node (node (lf 1006706695) (lf 13087801408) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 136347495825492) (lf 25841409253391) (lf 25841409253391)) (node (lf 1826911) (lf 103358120001572) (lf 1826911) (lf 1826911)) (lf 2105535)) (node (node (lf 5570207763) (lf 13087014996) (lf 5570207763) (lf 5570207763)) (node (lf 33539064422427) (lf 129757338239012) (lf 33539064422427) (lf 33539064422427)) (node (lf 16577781927) (lf 945853784457363506) (lf 16577781927) (lf 16577781927)) (lf 3473695)) (node (node (lf 10330428900450345598984) (lf 1116976278525444120) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1459221259480481796) (lf 3758391304) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986896947) (lf 9002956972751445442630) (lf 7986896947) (lf 7986896947)) (lf 3162451)) (node (node (lf 1269911) (lf 117660629778496) (lf 1269911) (lf 1269911)) (node (lf 64327672045651) (lf 8707745985290935238668) (lf 64327672045651) (lf 64327672045651)) (lf 141303956283625) (lf 3473791))) (node (node (node (lf 1188963496839159812) (lf 1335408) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1573038) (lf 122604941836296) (lf 1573038) (lf 1573038)) (node (lf 876647) (lf 945863679390810148) (lf 876647) (lf 876647)) (lf 8658034753)) (node (node (lf 15944596496403) (lf 819738698689216528) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227824150620029098) (lf 1004410480989077554) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925227) (lf 1062958370958917688) (lf 1925227) (lf 1925227)) (lf 3244331)) (node (node (lf 6107389979) (lf 819740901605031964) (lf 6107389979) (lf 6107389979)) (node (lf 1777861) (lf 6174474248) (lf 1777861) (lf 1777861)) (node (lf 66528306159701) (lf 129756868477020) (lf 66528306159701) (lf 66528306159701)) (lf 3408225)) (node (node (lf 6509830161) (lf 16643981396) (lf 6509830161) (lf 6509830161)) (node (lf 12618104422856248672326) (lf 1098959680723779604) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 8255266907) (lf 107214866432016)))) (node (node (node (node (lf 1106053) (lf 1135014318682636312) (lf 1106053) (lf 1106053)) (node (lf 30239724199943) (lf 963870382258569270) (lf 30239724199943) (lf 30239724199943)) (node (lf 51133398278219) (lf 972885281584218132) (lf 51133398278219) (lf 51133398278219)) (lf 68727329235005)) (node (node (lf 9887580933094851559428) (lf 878304194132918326) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 134153036513428) (lf 1004413776973873164) (lf 134153036513428) (lf 134153036513428)) (node (lf 7852597349) (lf 1099005860212703268) (lf 7852597349) (lf 7852597349)) (lf 3178761)) (node (node (lf 1677910023) (lf 864791188308672528) (lf 1677910023) (lf 1677910023)) (node (lf 1135012671898730652) (lf 122610043633734) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 13429788193594314408036) (lf 972892980850081852) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506491)) (node (node (lf 85837127663781805736280084) (lf 100067235512366) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15906463885) (lf 127557845188616) (lf 15906463885) (lf 15906463885)) (lf 7986896983) (lf 3342701))) (node (node (node (lf 2483101701) (lf 11678277678) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380318601250) (lf 6443139150) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 53332555817045) (lf 1098959680724238356) (lf 53332555817045) (lf 53332555817045)) (lf 1153060609204256956)) (node (node (lf 11745222791) (lf 1135014320964337722) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220161174) (lf 1099000914557960212) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892455) (lf 972885283060613162) (lf 1892455) (lf 1892455)) (lf 3293461)) (node (node (lf 7896026202252887867526) (lf 119856968712216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1597507) (lf 134155385634932) (lf 1597507) (lf 1597507)) (node (lf 16040911023) (lf 9002956971651933814852) (lf 16040911023) (lf 16040911023)) (lf 3162439)) (node (node (lf 270363) (lf 136351656640566) (lf 270363) (lf 270363)) (node (lf 63227757748243) (lf 7231925394598193938444) (lf 63227757748243) (lf 63227757748243)) (lf 66528440393785) (lf 3187075))) (node (node (node (lf 4764917767) (lf 688163) (lf 4764917767) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 9298276025712291807322) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 778319) (lf 6174474276) (lf 778319) (lf 778319)) (lf 2023663)) (node (node (lf 5570453523) (lf 117660831318102) (lf 5570453523) (lf 5570453523)) (node (lf 67623924883483) (lf 1004410480183771174) (lf 67623924883483) (lf 67623924883483)) (node (lf 66528037642343) (lf 945859281344233528) (lf 66528037642343) (lf 66528037642343)) (lf 3195173)) (node (node (lf 87971199107220) (lf 102265050841116) (lf 87971199107220) (lf 87971199107220)) (node (lf 1630279) (lf 14495809544) (lf 1630279) (lf 1630279)) (node (lf 16577896691) (lf 1098987168514932806) (lf 16577896691) (lf 16577896691)) (lf 3408215)) (node (node (lf 1237135) (lf 136352327729216) (lf 1237135) (lf 1237135)) (node (lf 64327135158293) (lf 1044953870201847820) (lf 64327135158293) (lf 64327135158293)) (lf 1153058410315284712) (lf 107214061027363))) (node (node (node (lf 5033271307) (lf 16644595832) (lf 5033271307) (lf 5033271307)) (node (lf 63225878437907) (lf 122607492284424) (lf 63225878437907) (lf 63225878437907)) (node (lf 106994141370981130044981282) (lf 1062957271447273508) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249050873)) (node (node (lf 46730922074117) (lf 10469212176) (lf 46730922074117) (lf 46730922074117)) (node (lf 1548349) (lf 122608700391480) (lf 1548349) (lf 1548349)) (node (lf 7449960523) (lf 1098993765584617528) (lf 7449960523) (lf 7449960523)) (lf 3359023)) (node (node (lf 14698127515) (lf 864776896805077020) (lf 14698127515) (lf 14698127515)) (node (lf 127557845958852) (lf 103360267517960) (lf 127557845958852) (lf 127557845958852)) (node (lf 66528306045013) (lf 1099005860212703324) (lf 66528306045013) (lf 66528306045013)) (lf 3514795)) (node (node (lf 12953329817) (lf 138552827412566) (lf 12953329817) (lf 12953329817)) (node (lf 119311441748167) (lf 7231925398996240449556) (lf 119311441748167) (lf 119311441748167)) (lf 16980599027) (lf 13087014928)))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 1597573) (lf 1597573)) (node (lf 10847144912192639614982) (lf 105558754050112) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51133398212635) (lf 9002893894868871446548) (lf 51133398212635) (lf 51133398212635)) (lf 114852675792889672121417788)) (node (node (lf 10537246853) (lf 963877534855512118) (lf 10537246853) (lf 10537246853)) (node (lf 31339772796951) (lf 1044957718492545036) (lf 31339772796951) (lf 31339772796951)) (node (lf 7315693637) (lf 972885282792177702) (lf 7315693637) (lf 7315693637)) (lf 3326217)) (node (node (lf 5838659603) (lf 119852807913488) (lf 5838659603) (lf 5838659603)) (node (lf 516143) (lf 122610043666506) (lf 516143) (lf 516143)) (node (lf 16980484325) (lf 1062952873400959036) (lf 16980484325) (lf 16980484325)) (lf 3375425)) (node (node (lf 86322065875085) (lf 119858445107246) (lf 86322065875085) (lf 86322065875085)) (node (lf 129755929673868) (lf 666609713080860684) (lf 129755929673868) (lf 129755929673868)) (lf 16712130803) (lf 3457393))) (node (node (node (lf 4630618117) (lf 13087719478) (lf 4630618117) (lf 4630618117)) (node (lf 129205167055019) (lf 981902372551442516) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133398294557) (lf 846767993437601828) (lf 51133398294557) (lf 51133398294557)) (lf 1007735)) (node (node (lf 1224988445433233416) (lf 119859854393422) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136281) (lf 122608163455012) (lf 66524279136281) (lf 66524279136281)) (node (lf 7449927751) (lf 945849386410852394) (lf 7449927751) (lf 7449927751)) (lf 3490073)) (node (node (lf 31337759301641) (lf 138548666662936) (lf 31337759301641) (lf 31337759301641)) (node (lf 680003) (lf 76969572139016) (lf 680003) (lf 680003)) (node (lf 13577380161132323242088) (lf 1098997069488488516) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162443)) (node (node (lf 221199) (lf 117660227125306) (lf 221199) (lf 221199)) (node (lf 102158438020455122562727954) (lf 1098955282677432332) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 66528306077753) (lf 3391869))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (node (lf 11745452175) (lf 1135043453861691504) (lf 11745452175) (lf 11745452175)) (node (lf 1585337444088922204) (lf 882808885621522468) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 9445859000902036996286)) (node (node (lf 14161191059) (lf 1135026965952036954) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 122610043371558) (lf 103916399648939) (lf 103916399648939)) (node (lf 1621361844068098148) (lf 891820483057057848) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3326245)) (node (node (lf 118757994471574) (lf 117658213859356) (lf 118757994471574) (lf 118757994471574)) (node (lf 12027736550504384708614) (lf 134148203511816) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577880275) (lf 1098997069891141706) (lf 16577880275) (lf 16577880275)) (lf 3359067)) (node (node (lf 2214830105) (lf 786510) (lf 2214830105) (lf 2214830105)) (node (lf 64327135043605) (lf 846758097832935444) (lf 64327135043605) (lf 64327135043605)) (lf 1153058410180968664) (lf 117660831105059))) (node (node (node (lf 5033517067) (lf 16913031292) (lf 5033517067) (lf 5033517067)) (node (lf 12282388627) (lf 122609103093768) (lf 12282388627) (lf 12282388627)) (node (lf 1876163) (lf 1062958370958917668) (lf 1876163) (lf 1876163)) (lf 3162371)) (node (node (lf 10182981046450943836164) (lf 11677319184) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311901) (lf 1004418178241675324) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040960235) (lf 134154915053624) (lf 16040960235) (lf 16040960235)) (lf 3162419)) (node (node (lf 14698111115) (lf 981870486714220572) (lf 14698111115) (lf 14698111115)) (node (lf 58829174300683) (lf 945863679390810120) (lf 58829174300683) (lf 58829174300683)) (lf 13724936103172250566740) (lf 3228003)) (node (node (lf 319523) (lf 917600) (lf 319523) (lf 319523)) (node (lf 118211661586583) (lf 118757188370452) (lf 118211661586583) (lf 118211661586583)) (lf 16846315739) (lf 10939990040))))) (node (node (node (node (node (lf 286725) (lf 878307490654584856) (lf 286725) (lf 286725)) (node (lf 1466531) (lf 138555109113976) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 7453331363877431509012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9298289549712696230074)) (node (node (lf 11476787339) (lf 963877534318641198) (lf 11476787339) (lf 11476787339)) (node (lf 16443220147) (lf 134155384815624) (lf 16443220147) (lf 16443220147)) (node (lf 1990891) (lf 14496268324) (lf 1990891) (lf 1990891)) (lf 3252619)) (node (node (lf 86321931657349) (lf 688144) (lf 86321931657349) (lf 86321931657349)) (node (lf 12685107357) (lf 122608700588100) (lf 12685107357) (lf 12685107357)) (node (lf 16846250187) (lf 7305793462074738245692) (lf 16846250187) (lf 16846250187)) (lf 3424567)) (node (node (lf 33537051025421) (lf 981870487116922908) (lf 33537051025421) (lf 33537051025421)) (node (lf 14698504331) (lf 1098986069003108360) (lf 14698504331) (lf 14698504331)) (lf 16980549861) (lf 3260777))) (node (node (node (lf 1335435) (lf 107212853379100) (lf 1335435) (lf 1335435)) (node (lf 15503646887) (lf 1116998268757901376) (lf 15503646887) (lf 15503646887)) (node (lf 104576584825608357357895706) (lf 972892978165727252) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141304224653501)) (node (node (lf 5301739535) (lf 1135014320695902262) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 882786895388991508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15906709733) (lf 9002812842170206535722) (lf 15906709733) (lf 15906709733)) (lf 3326221)) (node (node (lf 12282175639) (lf 95667712540696) (lf 12282175639) (lf 12282175639)) (node (lf 1581121) (lf 122609640112210) (lf 1581121) (lf 1581121)) (node (lf 7584211023) (lf 8707755023276515573828) (lf 7584211023) (lf 7584211023)) (lf 3547567)) (node (node (lf 103914386137229) (lf 102266795671606) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728595) (lf 76969572335628) (lf 1728595) (lf 1728595)) (lf 16577880247) (lf 3309941))) (node (node (node (lf 13221666949) (lf 12885426211) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578863022218) (lf 1135026961187029076) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 68725718556701) (lf 846774590507466788) (lf 68725718556701) (lf 68725718556701)) (lf 2105591)) (node (node (lf 1543675923) (lf 119852807913507) (lf 1543675923) (lf 1543675923)) (node (lf 1531963) (lf 14967046180) (lf 1531963) (lf 1531963)) (node (lf 15638257831) (lf 972885283597484082) (lf 15638257831) (lf 15638257831)) (lf 3522845)) (node (node (lf 84626873552489231146975240) (lf 864774698855563288) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1613893) (lf 882786895388639240) (lf 1613893) (lf 1613893)) (node (lf 1990771) (lf 9003074065242245660740) (lf 1990771) (lf 1990771)) (lf 3457359)) (node (node (lf 1319063) (lf 138550948364346) (lf 1319063) (lf 1319063)) (node (lf 1089990970752647314) (lf 972885281047347212) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 136905775554793) (lf 3383707))) (node (node (node (lf 13745036271621) (lf 786499) (lf 13745036271621) (lf 13745036271621)) (node (lf 131403384971431) (lf 122609103093823) (lf 131403384971431) (lf 131403384971431)) (node (lf 843877) (lf 1062952873400696868) (lf 843877) (lf 843877)) (lf 8658067521)) (node (node (lf 14161436819) (lf 138551552344176) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109995) (lf 1004418177033715754) (lf 138001260109995) (lf 138001260109995)) (node (lf 16712016101) (lf 1044942872669356088) (lf 16712016101) (lf 16712016101)) (lf 3309863)) (node (node (lf 6107144219) (lf 138548935098396) (lf 6107144219) (lf 6107144219)) (node (lf 1777863) (lf 107756703383560) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 1098993765584699474) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3277149)) (node (node (lf 4362346521) (lf 14630469716) (lf 4362346521) (lf 4362346521)) (node (lf 1761367) (lf 81370034765844) (lf 1761367) (lf 1761367)) (lf 8389615675) (lf 1597456)))) (node (node (node (node (lf 548871) (lf 981891931351760920) (lf 548871) (lf 548871)) (node (lf 1315106069256880132) (lf 864791190456238134) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16711884953) (lf 7305793440084505690132) (lf 16711884953) (lf 16711884953)) (lf 68727732019261)) (node (node (lf 1155085) (lf 95665028358190) (lf 1155085) (lf 1155085)) (node (lf 16376103090) (lf 122604942196748) (lf 16376103090) (lf 16376103090)) (node (lf 8929278100447367282850) (lf 127550328897572) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3318163)) (node (node (lf 702645114753925252) (lf 917520) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16980123837) (lf 1099000917779185732) (lf 16980123837) (lf 16980123837)) (node (lf 1941613) (lf 8707746011679214305340) (lf 1941613) (lf 1941613)) (lf 3277113)) (node (node (lf 51131384569877) (lf 1116978477548699676) (lf 51131384569877) (lf 51131384569877)) (node (lf 1941707) (lf 115454895603720) (lf 1941707) (lf 1941707)) (lf 8121147495) (lf 3195245))) (node (node (node (lf 7158066364012550996100) (lf 107212853608476) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 1116998268758130752) (lf 1400875) (lf 1400875)) (node (lf 1126021967331868826) (lf 1044953870738718740) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 1153060609606975676)) (node (node (lf 5301723143) (lf 981891933633462330) (lf 5301723143) (lf 5301723143)) (node (lf 135801968320663) (lf 1004418175557320724) (lf 135801968320663) (lf 135801968320663)) (node (lf 15906676933) (lf 7231970447087142141994) (lf 15906676933) (lf 15906676933)) (lf 3490065)) (node (node (lf 12282159239) (lf 10201186328) (lf 12282159239) (lf 12282159239)) (node (lf 12953559201) (lf 14967046236) (lf 12953559201) (lf 12953559201)) (node (lf 7449927727) (lf 945863680062013508) (lf 7449927727) (lf 7449927727)) (lf 3260741)) (node (node (lf 846764701413228684) (lf 117659958689846) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 63228026200147) (lf 6936723446222775697420) (lf 63228026200147) (lf 63228026200147)) (lf 9150697582724241866934) (lf 3449251))) (node (node (node (lf 1543577607) (lf 1335374) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 1135043453861691476) (lf 61026049810471) (lf 61026049810471)) (node (lf 794719) (lf 107756703383588) (lf 794719) (lf 794719)) (lf 2056439)) (node (node (lf 5570224147) (lf 138551552344148) (lf 5570224147) (lf 5570224147)) (node (lf 67624059232299) (lf 134155384815652) (lf 67624059232299) (lf 67624059232299)) (node (lf 15503777959) (lf 1062968271261499442) (lf 15503777959) (lf 15503777959)) (lf 3490079)) (node (node (lf 10330428900450345582600) (lf 1116976278525575192) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 11953940565910645915652) (lf 103358119837704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255332435) (lf 118760544108614) (lf 8255332435) (lf 8255332435)) (lf 3375445)) (node (node (lf 1269903) (lf 119859653066816) (lf 1269903) (lf 1269903)) (node (lf 51132995624981) (lf 9002893890470824935436) (lf 51132995624981) (lf 51132995624981)) (lf 141303956283609) (lf 3506559))) (node (node (node (lf 1138699) (lf 917571) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 122605478772744) (lf 1466419) (lf 1466419)) (node (lf 942183) (lf 118760409694244) (lf 942183) (lf 942183)) (lf 8657969249)) (node (node (lf 46730922074131) (lf 864774695634010128) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224227824150620029082) (lf 1004411580500721714) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8255283307) (lf 118760812396600) (lf 8255283307) (lf 8255283307)) (lf 3260715)) (node (node (lf 10537361555) (lf 837755298235498524) (lf 10537361555) (lf 10537361555)) (node (lf 1908933) (lf 129749620293640) (lf 1908933) (lf 1908933)) (node (lf 68727329415253) (lf 134154915053660) (lf 68727329415253) (lf 68727329415253)) (lf 3440993)) (node (node (lf 6510092321) (lf 16912449620) (lf 6510092321) (lf 6510092321)) (node (lf 12617996332616565440534) (lf 7231871355800711905300) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 8255266875) (lf 13086867472)))) (node (node (node (node (lf 1138821) (lf 10469269532) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 1116992771199860790) (lf 56628540203047) (lf 56628540203047)) (node (lf 67626206978131) (lf 882786896999645204) (lf 67626206978131) (lf 67626206978131)) (lf 68726792364093)) (node (node (lf 1206973497100812292) (lf 878307492667850806) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16376103060) (lf 1004418175020449804) (lf 16376103060) (lf 16376103060)) (node (lf 7047258181) (lf 1099008059235991588) (lf 7047258181) (lf 7047258181)) (lf 3211529)) (node (node (lf 3691192343) (lf 1116992771199516688) (lf 3691192343) (lf 3691192343)) (node (lf 532543) (lf 122608834805830) (lf 532543) (lf 532543)) (node (lf 1639371844329750628) (lf 118759873019964) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3522875)) (node (node (lf 85837127663781805736280076) (lf 102266258800686) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1941701) (lf 129756868476936) (lf 1941701) (lf 1941701)) (lf 7986896951) (lf 3285391))) (node (node (node (lf 4630585349) (lf 11677491246) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 136347495596110) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 68725987057755) (lf 9003056024455457079316) (lf 68725987057755) (lf 68725987057755)) (lf 1056891)) (node (node (lf 95667109314694) (lf 1116999922857476160) (lf 95667109314694) (lf 95667109314694)) (node (lf 1107989974220062870) (lf 122606686879780) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7986815079) (lf 8560172049193664806954) (lf 7986815079) (lf 7986815079)) (lf 3326229)) (node (node (lf 1253401) (lf 10201333784) (lf 1253401) (lf 1253401)) (node (lf 565315) (lf 134155384815708) (lf 565315) (lf 565315)) (node (lf 131407344877742) (lf 118760409890884) (lf 131407344877742) (lf 131407344877742)) (lf 3227975)) (node (node (lf 270359) (lf 138550679928886) (lf 270359) (lf 270359)) (node (lf 63228026183699) (lf 882782497342423052) (lf 63228026183699) (lf 63228026183699)) (lf 66528440295481) (lf 3219847))) (node (node (node (lf 4765048839) (lf 1335380) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 136347495825504) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1827035) (lf 127550328602660) (lf 1827035) (lf 1827035)) (lf 2023647)) (node (node (lf 10134659219) (lf 1135024766928781398) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 1004411579695415334) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642341) (lf 103360267518008) (lf 66528037642341) (lf 66528037642341)) (lf 3227941)) (node (node (lf 972865490711134356) (lf 105563585773596) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 56630687948871) (lf 6174310408) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846332147) (lf 945866978596896842) (lf 16846332147) (lf 16846332147)) (lf 3424599)) (node (node (lf 1826967) (lf 138551351017536) (lf 1826967) (lf 1826967)) (node (lf 64327672045637) (lf 1062968268711362572) (lf 64327672045637) (lf 64327672045637)) (lf 1153058410315284696) (lf 107214597963811))) (node (node (node (lf 2885804043) (lf 16912449571) (lf 2885804043) (lf 2885804043)) (node (lf 11289920813158002606098) (lf 107756703440904) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1892581) (lf 1098986069003108388) (lf 1892581) (lf 1892581)) (lf 17249050817)) (node (node (lf 10182728842672787832836) (lf 819740897712504848) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35738222026781) (lf 122608834625592) (lf 35738222026781) (lf 35738222026781)) (node (lf 8255266891) (lf 14496268344) (lf 8255266891) (lf 8255266891)) (lf 3457327)) (node (node (lf 12550627475) (lf 85767544750108) (lf 12550627475) (lf 12550627475)) (node (lf 1663051) (lf 1062952873400696840) (lf 1663051) (lf 1663051)) (node (lf 13724936103172250681428) (lf 9003074085033454960744) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3539297)) (node (node (lf 105563922071704) (lf 14630518874) (lf 105563922071704) (lf 105563922071704)) (node (lf 135804250415315) (lf 882786895388934164) (lf 135804250415315) (lf 135804250415315)) (lf 16980599019) (lf 13087146000)))) (node (node (node (node (lf 1138823) (lf 878297595318222876) (lf 1138823) (lf 1138823)) (node (lf 12282355879) (lf 105559559356480) (lf 12282355879) (lf 12282355879)) (node (lf 67626072694811) (lf 972886381095862292) (lf 67626072694811) (lf 67626072694811)) (lf 114852675792886373586534460)) (node (node (lf 85771370446980) (lf 981891933365026870) (lf 85771370446980) (lf 85771370446980)) (node (lf 31339772698647) (lf 122605478903828) (lf 31339772698647) (lf 31339772698647)) (node (lf 7315693605) (lf 972886382303821862) (lf 7315693605) (lf 7315693605)) (lf 3178765)) (node (node (lf 5838659591) (lf 136347495596048) (lf 5838659591) (lf 5838659591)) (node (lf 1581247) (lf 122609103241290) (lf 1581247) (lf 1581247)) (node (lf 138554371817700) (lf 8707908141265799938108) (lf 138554371817700) (lf 138554371817700)) (lf 3408193)) (node (node (lf 103914386186389) (lf 11677728814) (lf 103914386186389) (lf 103914386186389)) (node (lf 61028197556295) (lf 6936642381429482881036) (lf 61028197556295) (lf 61028197556295)) (lf 16712130791) (lf 3482023))) (node (node (node (lf 2483200005) (lf 12482723875) (lf 2483200005) (lf 2483200005)) (node (lf 129204361715851) (lf 117654187327572) (lf 129204361715851) (lf 129204361715851)) (node (lf 68725718605853) (lf 118758396182564) (lf 68725718605853) (lf 68725718605853)) (lf 1007727)) (node (node (lf 1224996691971784716) (lf 13087014990) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524816023577) (lf 122608700391460) (lf 66524816023577) (lf 66524816023577)) (node (lf 7986798631) (lf 1098971775352143914) (lf 7986798631) (lf 7986798631)) (lf 3522841)) (node (node (lf 18143619751945) (lf 819738700702728216) (lf 18143619751945) (lf 18143619751945)) (node (lf 1614019) (lf 846753699786227720) (lf 1614019) (lf 1614019)) (node (lf 1657386792662171752) (lf 1044942872669552708) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3244363)) (node (node (lf 188431) (lf 119859250413626) (lf 188431) (lf 188431)) (node (lf 133605361377491) (lf 7231970430594467725324) (lf 133605361377491) (lf 133605361377491)) (lf 70926621024313) (lf 3416479))) (node (node (node (lf 13355901063) (lf 14631067738) (lf 13355901063) (lf 13355901063)) (node (lf 16040452267) (lf 122605479125012) (lf 16040452267) (lf 16040452267)) (node (lf 1585320401457348640) (lf 945859281344233508) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 2105473)) (node (node (lf 12013723795) (lf 13087146080) (lf 12013723795) (lf 12013723795)) (node (lf 138001394393267) (lf 122606687322150) (lf 138001394393267) (lf 138001394393267)) (node (lf 16712016103) (lf 909834881834975288) (lf 16712016103) (lf 16712016103)) (lf 3162407)) (node (node (lf 118757994471572) (lf 119857237147676) (lf 118757994471572) (lf 118757994471572)) (node (lf 15503909063) (lf 882796790993436680) (lf 15503909063) (lf 15503909063)) (node (lf 16577880243) (lf 1098989367538188362) (lf 16577880243) (lf 16577880243)) (lf 3391835)) (node (node (lf 2214830097) (lf 917582) (lf 2214830097) (lf 2214830097)) (node (lf 12544308438262509879364) (lf 882786895388770324) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2056315) (lf 119859854393379))) (node (node (node (lf 9597722763) (lf 878301994572759086) (lf 9597722763) (lf 9597722763)) (node (lf 16308953267) (lf 122609640030216) (lf 16308953267) (lf 16308953267)) (node (lf 1876131) (lf 118760812396580) (lf 1876131) (lf 1876131)) (lf 3187075)) (node (node (lf 10182981046451145187332) (lf 12214255632) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1423205656265465914) (lf 1004411581708681284) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16846266603) (lf 129749620588600) (lf 16846266603) (lf 16846266603)) (lf 3227955)) (node (node (lf 14698373275) (lf 85768350105628) (lf 14698373275) (lf 14698373275)) (node (lf 12175256455500754599946) (lf 118760409694216) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712114419) (lf 3309923)) (node (node (lf 352291) (lf 16643981408) (lf 352291) (lf 352291)) (node (lf 9076798002144061571270) (lf 81370034929684) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16846315707) (lf 10201096216))))))
set_option maxRecDepth 524288 in
private def p23501 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8141234265810e09921e4c34507910f0e1a283c2880f1164203440588b21012201c45908050ac619182b0856b0c8c15a4283840e0a0a124c20504910d861a08360878f0d141e343ff88b20ffa200c45908010cce18f83328867115c219442f88ae10ba216c457085910c622b84309cb70d0472d4e29881638a2709c3451c2537e61028df89b5711646d54db5864636d2730c14b1cbf1dbc35dc7af0d75328662783dd18b52fc65f88ca08eb31dd43ac47078f5e1c1a3d3c34f0e621e9a266c25d010e0912263c4cd098e175272ec06106e9396e03084cf06c1396605a80b3005d0d3e19b834e9caf0c8c2d1812705693956227867308c1394e339844301e638c46e68e489ca30bdc7254e4f9c9e0f541e88c149c9f309c1ee8d2c9c9b17e431743c5868a0f125f8cc9d07ba2fc2725c4431c7938a60948e289c93078417b8e4782ca0652722c3d51a5d390e33584531c760ea43ae875f0f8e1efc3b5875508c206dc1f84e418cd6110c7188e3f83c61ddc0ca86c78e4e1b1a71ec1ef1c4938ee0b685f10752109271cc5fb05d92f8e5f18c6d17be0f3c6384465889e119271bc323024e0ac271ac44f0cd611842e08e338ede1eb63d787ac9c63113c0f1844308c138be12d82429c5b30d46a083d31acd38ae323864f0c552e6e19b804101f62e6c1a743c58aca0f12711ce2312c938a622c85a906be1012713cab5165a0f4c58743c581ce0f12712c44f0ce611846db832a9c47275417b89c49c4301146d042ef86420bba70fc1c5039a055270ec3c7078204b420584048de713cc0398475046e1e0438d86f29c37072c0eb81549c33383c0f881cd0359385e06e83c69c2b11642084e1388ae11641e04e11899a132c32e4277840209da707c1f102a938361a280dd0789382e2fd82ee971b2e4c1e78b8c97c738245f183cb17cd38261ec83d31905381e33b83329c0b0d141e24e038972014c26d806b1c031e2434dc7690d35368e18f81f5061e0cca37acda30de937fe05282568d2712fc2a682a308ea0874349878085e30c841784dfd864217ec1784dfb82e606ba6fcc50b0116091a6fbc49709b537d629a8533091d0d2e19b834a9be707fc03982389be30d841ba4def892e0d3a6f6cd9f0d3d37ae32786450bb537a6331861a9bcf04a42014de5807a0d420abc1c5039a055a6f1c1ff00fa08e21a8c49d06a11cc63b487309bc307140e6815c8d6b1da435a4b9b8e661ade38d86b6971f2e3c5cd83d117011bb633b86308d5b07b4337844f0a520c7405282c70ed61dc43e3879f0d921bd43e286ad0f3a377c12b80bf018215042a1822f09760144039803109e6124c11c86f10dda1da43d4868d0efa1b8c0098475043a046c2cb81c30c8605842ef82f09bbf14a418e80a504a90ca6333832888c7113c33784629bbb127c27981ff00e6084411b8d9f0da5376e1a0845906c1351e03e82368dfb1ed437e415f82be128c24f8d4682bf31d424d8c7682b7056c0e3815e9bb3039c1e442a786360a9a6ebc6870e5536ce18b8db29bab00dc1a64dd38682016c1b04dd18f8e1bd26e6c76d0d831efc3604dcb83ea3726094815c9b8b17dc2fa848e9b7717e43184db78e461dce3ba87729b6707bc19641b3824e07d40ae41b1836207140d94cf988ea372c28c420f8932083a5b5c4c100ae0d723c8c20d0d2f01a4347c6d50d0f1edc34b45dd8d0e1b6c34787310bba33e42558ce3066e314c02184a919fa12446d983508d0f177467c84ab1b6e338a2eecb6b18a6374424885dd095e33ec10686d70d0e1e446e68cef1b7633f46e480d88bbb2dac6718c5303f637446e68cef067612446e2834c8bb3177432385d89ba300d46294dcd9b9a0e346714dcf9b7a1b5a6e6cdbb068e134c1c784b29b971e343da8778841707ec105421183f600ec1084dc98c2233da6e3c4f10a2d36de6db8c529b8b1cc434786db041d370e27985169b8314646dfc72d1b7b1ea43c84dbb892212c46298ce3066e010c6dd86db0d1e1cc41a64dbb98a612c46718db7808636da6dcc6db04191a2e34587a50af536de248820c9b6b16b409982b49b670f5c67b473d8e7a1ed43944db18e7a1ed43694daf894201041ee83509b5b128c1084dab8b5a04cc2014da983c6070c23086c90f8e1daa359c6d90f2e1aca6d3c0990e7a1ed434f45c78b8e173432e47b18d7a1dd43d84da18106027a36fc5cb0ba6197206cc4f10a31035e06c80d703b118d626d8da10dbd18ce31986450c691ba609381548d271a4c3744d978dce1ce63b487388dd7365c3754da58c86150c3e28da38f8e1e6239ac7b50e7919fe33f87349b431ed43c14d9f8f6a1baa6ccc6110a31001e2798d988007001c00184f3046d367609481d89b3713cc2788cb28f0b12e41ad46838d061e12380c68b0e0136663c685189b2f1ed43c64d958cc6150a370c7b70dc11d0634787409b2719a42e14d918f6a1b7a37fc6ff1b1f1ea43764d8d8ee2362e3cf86ac826304b4098802e9b1304bc095802e82470494091802e9b0f17e40ba842e9b0b02940604d838e261f1c3dd432b862e0caa132c20304ca09026c0c1c7039a06ba6bfc1f1024e05726bec1c9039e06ba6bdc3d7079633d2106c1fb04191936326864502e60bba02ec05900ba076259ccd7b167200c401a8b9c967335ec5a2803b167135ee0198039007e2cea6bcc1ef0651) (q (ReplayFast.packedGroup 6 0xaa62c982a89e3f063c0c88ba29e3b3c6c4fd843912cd3c6e21b844512bd3c660998406829b07a40a649af8b22170a072c117023226ba070c0e501c2076278bc93108862482750c66b03d23a8278ac43f07053c4e2f2843b1bd13c46190817303b13c3e0b982f0870b05d41c284309e1b07cc7034f0b843e09a2784c0831e0d3b6e76d834c9e0f140c1224ebd86163af273ac1ef1ce93c160b98e0a9d7f1df475f4f039b1a02fa765c66f03da3b2a761cec3017d3c060f68e9d9d3a03026a3c44f0232351c2324eff80a2087277ec509048d1f260f187c89b5b11046d64efb82560ac277cc3a31def1d1c3b84dad9bd236b47324ef582521012779ce671de336b430d4dd58cca3752777c345068610b2776c38702fa10c2775c6cb0e953ba6090859b0fa13b9e022809e9dcb09bc15a4ee382ce10923a0c3a5074612e43a083829dc305a416b4edf8472014476ec68d0de13b6e26d8ed98d061caa76bcdad1ccd3b56390832c829f078c079814f1c613b4e3ab876e832703cc0c94ed18ebe1db2767c6c50e453b3605380be9d3f3a7c1a74ecb8a4e029c3e74689822a044c13b87010d113a9e0b28ea69d9305bc0b8802e9d4f0bec7534ec782ea06ba726ce4d035a3b162ac8e0c9d87362c3664ec18e8a3afe3cc85409d7b05cc6fe4ebb83da11920a7ce5f029d3ae6323864f0c613ade35387949d6b169432e4eb38a620e8a2afc55f0cb93ac629882549bf707cc6fd4eaf89b63ab634186d48e831d043674eab8c060bc2746c2fd1d1914be0ef87c905f614ba754c6651ccd3a5617e8e949d4f179c16c4ea58a06090a6cec4591b393a8e0838101005d1a8634186a09cd339a42a04ea188ca397c0a6478f8d061e3a74fc6dd0e653a766c684649d3737443544e9983aa055274bc0b107493a560f084451c493a4e30284328b33166c09083f28a5f179c0b28319088a19940f1844f0ed61db438986c10f4a0b6416b8195032e187430d87c700e613cc2a580cb0a2e1e346cf86fd0ef208dc13b85990a5e1df2748c127056939fe1bb8e718a4e39c23e1c32b1cfe02fa363c6c70f853a066e887131d020952747c127056d3a36333832a9d1705d42184e898a4e0e8a743c49f1cc6373e6e785189d0b1e842a1463b82fe1814218454581e6065229fc5450c7614fa741c67106553a0631f82d89cff1abc3914e7d83de39ee339832b1cf31c8c73bc77308c939d6339832a9ce71dcc37c4e71814e0e8a737cd8b018139b60cb8dcd1ccd39ae2fc84308f471c943d14e699c5e1192721c1670bca0ea42124e3b9cce38be3b987a09c3b14c412b47cd8f9a150a6ffc5e5084937be0ea815c9bab399c30e8dad8f4a1db26d4ce651b1a03026ccc34d1af31cc43674d478d221daa3e8c1c30f011f3e05f85410f9b1ac43d147cb814e03023e4c665088a399a38bc7170eed1f1e30d849b0c391ab619086ac8de707fc37947c5868a38723dfc44f1b511ef62c88e428d2707f43494791806a1e42230c66b08c11ede24d8d988f6b114471d47af806e37ba3d4c2031c5d1e7e18e8dfe86530c5c1944351866e0d423c2c3371ba91dd627c8d468ed30ce43c24763807e36b2107c1fb041d08260fd8208865b0c5c1964255863a095211ac1ff046908e60ff8238846f07fc11b435d86720d72154c31b055108760fe821c843707f410d421983fa086212bc31d04ad094618e825087030cec1c042a586360a9212cc31d04b1094e18e825284f3080413c4727862e35e21a6c33706990d2619b834887770cf41dd435b86720d6a1dcc33d0771108e2288422884f114421343a388aa0e8a365c7270d951c9639387248e2f1c9c38b46fb8e4e1bea35fc7270d7d1ac639386b083871dd40e146c58eea1b123a4c7750e911c6e3ba87628d5f1dd435746bd8eea1af2009c71b00251b7638d86dc8d4f1c6c353469d8e361a72381c71b0e051a363b4868c8d4b1da4352479d8f3e1e723a3c79f0e8d1bde3cf86f68ea71ebc3a947578f5e1d5a3d2c7bf0f791d7e3df875e8ea31efc3a8477d8f8e1df2348c7c70d211d763e3875c8e8b1f1c3a247138f8e1c4a382c7c70e091e5e3cb87a48ecf1e5c3b347198f2e1c62387c7970e1d17ce3d485f28e7f1ea439f46a38f521a8a386c7b70e191de63da87788cfb1ed433e474d8f6a1d32321c7cd0c851ee63e886428f171f2432147818f9e190a3bfc7cb0c851df63e286428be71ee42f944fb8f1613ea23ac77d08e91dee3bd84748ef31de423a46d18f0211d2367c77f08e9070e36781c28d9b1b340e146cb8da2070a364c6cb03851a4636481c280271a44009468d8d1a004a344c68900251a1634280128d031a04009467d8cfa004a16dc31905b50b5e18c82d685b30c6416c442588a210921f6c45307d90fc622983f087df114c1f743f388a60fca1d2c45507490dfe19d837e87070cec1c143bd867a0ef2733c44f08c11176227845c88bf113c22f44cd840a133272ac1ef1ca938e61908e389c0f0c7c7034de788b2379a705c3211c15385e1a28e169ccb07b42314db38ce636ca6f1c4f91bc537662b28dd89b5f0cdc6d74e63893e08425b5c33916d509a61928268848308141204245840a0912121c205048510ae22b842a87170d0c1c542b386460aca15bc323056d0f061a283c085e70c8417942ed86420bb2175c32105d508a61018228848f) (ReplayFast.packedGroup 6 0x2cba225c44b072e2c1a225c44b153a2c9c2a4891d092a2c7c03a833b08ae0f441a787290ef2279c54e8b270676116423483791461247622c84bb09721cde56f8e5b162d105e56590210e6e105c5838497007a0d3439986dd041a2b22465c28915e511a61d9867d08d22c5c0298a8288d3116472d8adf00a22a0a225c1fb1591105e20b80750896247446583cb203a29e4018807501320f2c34f86a50e6a1b6c7d88469041a2afa465d0031606125c01e901d1195247603a9003082a10f45818497007a232e04c86a70e660d32225c08f073a105c03a9003089610545818497007a0d3c39986a70132060c0c8843f15fa18a480a48c78a06147a225c08f073a12b420b80752006231c5818497007a0d3c394872f0e6a1d9c1c184ed1196112c304851e918f023c0e581d308ae231c14581af15f606444be48c788ae023c20b81cb03a6125c01e834f0e521cd47d888cb118e25f2465c41709ea115c520808f073a143c0c48a430e8719bc734473f9c5e150220bd00316362c7c5808497007a0f2c1a787290e9a1cfc20b879305122bc220bcb1f20062c6c1e58b21007a125c1a78729067a116420b8743147e28d446583b1076602ac58e8367162212e41ac87790cfa14ac03984fb87461d2427d4743963e023c0e581d3086e10e43a18985118f0a2c0d74743811e072c0e98629035e256a39fc08f0a1e0e7239bcacb072e0db41b18b1d20060cec03a8b2f164a231c5998a81162a124c278803100a612e47d8873f0e861cdc1ae83ad2046004a39fc73f0d463c52463c07508b2115c20a8a411466231c51e891d148607b405385270cde2c5419d844d07d229ac5998465092613c43b587450efa153c3a0502383f62b1a80ec45720394086801808f0396074c5598aad03562abc80fc41508ae279c4af901d888627da803c4150f2514560f4851507d52cc62e087ad0efd2c26803806895972cc4565836d16112b2e7bd8aca8a2b19bc3328514a037015c260835a9b831d5c3644da79b4e0e0a1a8cdc106a1291e3088a46a0331a2c3975017811e072c0e9845701d606340d58415079e25f27eccfd90e65405622b8985148e10e4525501388ae4046045850b07150fae1f583e907420e7c3e840af803e027a055c0ab015e19f27ffc45908ae3ffa807c2b5056e09fc806c227091d3ac60588eb0a017078c804cffd1ccd401e3518698a00b19bc7328ffd9c5e150a342c6a30d092a7622c845720012a4e7fe8a931539400e2ac8e12a00303741e14fff868a3762549c497069a1ccc36e820d15152a365498e5b15193ff60218a8a9ff7199430f4ff9886e25f27fbc60502fe0bc27dec49d1f7915462a885e704f13fd622784410ae6118471985c29fe70c247054ff180ae086a6dcc6a51b710eee1dd800b06b93fbe2fc842a9fdb096c7834feb80ea025a7f4c33d01a601c433e4fe78976014410d4fe580ea3f827f1c4b900a60d6a7f0c4f107013f7e2fd862c9fbb12ec77f4fdb8972136a370c6e104193f6635b80fa9faf193c32385870c593c662d68f189fab00ec01a8b409fa7035413c8fd304191b8637086d49fa71bf43694fd19d1a3f3e348871c9f9b13cc6e7cdcf04193d2e7a580fc8f2703543c94fbf894a3efa3c9c55307791c0e3cb87928da309e438186d09f9719b42e187b30e4a0cb27e4c2fd138d11e623c8fc7890e16227e2c4f30a313f0e15d89b69f83050c5cd4fbf808608327dec34f1b7e145a7ddc2bd057e28327dcc0431ed53ede028806a9f6b3e243d74e9f9d3e083a7d9c21304591ede27987b69f6301d420a83829ee33dc43ca4f159b7a03642788f149f5f12e426c4fad81323adc06c4fab8de21a947ab4fa9857223fa7d3cdd7069d3e9601b834f1bae01a2367c7390d9d3e8e15e82bf13513df61218f7d04813e8638386c89f3f036c1414f9d823226bc3d8c7b102953e6e7a086f50f3d3e560218f9504193e66029806a9f2f00fc0a1868e9f2b1b543418f489f273e341064f9180a6050c0354f8f80e6025a7c6c6db0e621e127c5c50b011609227c4c7330dba083a7c3c7590f013e1601a820e9cef39dc3844eaf89323abc1074f8388aa02c40e148ed91da0aec4774f818d1a1b6a7bfc4cf00c208a27a8c03f02863d427bec481003e08a278ac0751e2a02627bdc0431ef312947bbc20d1eeb1b6c398834c9ee7010c2528f6a9ee31b741064ecf9d9e06527b7c0751edb1b6c35280989ed73a7c1064f6980fa13e41c14f6780ea02627b2c2fb13713d8e38486bd02953d8618989569ebf15642c44f5d81ce15941414f5b9b7a14627a9c2091ea6025a508ca2f057a28427acc6fb0f7126d64ea82b913690c8619083251d493d5e03980989eab13cc6f94f538d461b5a7a8c0fb0d66083a7a7c4b91e9b014c1ae4f4b8d6608327a4c4b91bed3d1e192831f04d90fd61fa8e0c9e8b152c2bc4f438ab2385a7a0c5290a813cfe18c85e70ef91f0e33881eb0f85157e2b1855e9e7b179c30e4f3b807e082279cc5910b813ace0588eb29df307b40538ef908c93cde01a84a30d1f01ac347820c9e6b014401b806b1bae0d2a799c1e902961aec3b784649e6305fc302842e9de719947794f2f82ca3cb62f382d69e57199421b8e669d9b07b47664f29823216441f84f2784de15a414a4f259b1200bc13e82b49e47149c2a046c38f3a1b0a790c2bd022e))) (q (ReplayFast.packedGroup 6 0x376c58b40cf8b66033406583c90312159406745b38d7e3d442d944dd89323d440058f968793116422b80c5019a0f240c442c5807e0832067c459019d0a76065827680db12e425d806d1309033e5778e5b15a101b625d84b90b66119c0368fff0d7e033c0c4829d06da28ea14ec0cd07a63f020c4c45915b6396c58940cf819e01b42698289082d033e25d84b90d7e134c067801309f6062401a85b8819f192c32b84d30baa11640758e1b082101b62f680cf00da00fc0c4406d831217b406784bb097216cc23384b508b2083436d869b00da396c53981430e7501b625d84b90b66119c10686d50d061b6438786db0d361ad436986fd0bda386c067846f089a299457780cb04f209dc14e86bf028603dc70a81650b621374162806d1f2e19c417b81e101463f3c195473b9bb6012c03546bf88b229ec72d8a728bdb12ec25c84d301d6062400984fb0b72010c01a8a3b06ca29ea2dcc467041a1b6c39885b9073228ea2dcc467069916ce22c8af71cb62b4a27dc4591519062622c818889eb020c12244739cb608b222dc69d0e75112e01a80510d1d1126021834c882f2a7c0098a891596105c24c80431eea083a20cc457010a0e2a20bc39915510ede590841516510ece009839b15260e5c54843a181aa154c368401380260e3c1d983a1153d0ece1d983a10026404c5658ab915920edc1c68abe876f13cc0398493066e00f41db8acf153a2b141e58de50e521ccc396874d0d4e36f414480990a322aec21f8792877710fc2228a4087733b646fb43b7866e0f5c3db8dbf1bc90ece56683a180262b2c1d983a1093200ec10686db0e620d341c68b0c87430e8401d8acb09320edc0c183b8876f0e8401d8acb09320edc1dccdb91ead0ede00983a1159613cc01d8499077214641db838d1eee2c1a1dcc03b09323dc21dbc457087e3c6c4fb43a18026404c1d98acb1546404c1c68ae915d600ec24c8ae307421b6c398834f07962a7457343a180760e821d9c38f00250e8e037835900ea01cc57243a1892608321bfc78f09b10d662818246831312ec25c80d1956e396c56040ab83de19cc1968db71ca9015633e83b70ef1004e0478acb08b2072c0e9844d082e004c5598aad14be06ac55a833b00ea12540558aa9007a0f5c1a787290e661cac6c887350d3a1a9c34180cf00aa0e0c23984f509ee03445558e5b154229bc02883b30cfa37dc035821d023616cc2de85b90d7e052a068cab515662aa41eb8495007a0d3c394873500ea023c0e581d3035601541c184f709ea11cc1bf80cf0cfe0cec1d0818901a20d740298a6e81a30f5c24a803d069e1ca41ac80d10cf90626559808f0396074c0d5901e81a3047406783d7092a00f41a7872b0d061cbc3b38a5f08b2113422b8aaf068a376455280d1031216446fb418987e21d6c3ab86cb0efe062422d844880ab033c1eb8495007a0d3c39787970e5219fc19d8a5f08b2113422b841508362abc1a28dd9154a08042a58f450b6616e43bc84f506f21e043ac83a307da0fc402a835a8747116451c843912f1033e22c84bb09722a8472d8aaa81570db455840138896105c00980ab153a0db459a86530c96115c59283cd082a0e5c3158a47166502ae1b68b1c8027112c20b8acb153a28d419b8497007a004c0558b1b16460f2c2a4834f0e52033c3bc81fb1585033e22c84bb09722b6472d8b10815700f45658497066e2a7422c844d00ea0ee45348b2d07460f5c3d780ab0e521ccc395867f1b221cd434e86a70d060e0c1c083b30836033c5898e5b15b612ec0288fdd04363cd426d84d90b2614a408b85b91461033e25c8053073e033a1dcc03d07963ec439e834e87472a7453f40138896105c48e8a3515962a74236801316362cb427a84f714fe00f424b83d7069e1cac34187330d3a1ca433f8a9d14d211341b38b1300a6033e1ae84db00d616cc2dc8f871e5102ae24b804d0775004e238844b082e247451a803d1596125c22683cb069e1ca4399867f0e9a1a9c1dc8a67164629f400983bd0022002c06780d3015614ac1d983a3077702e47d243a39dd60e8a1d9c03d031202ec04a40ab9fc628fa009ca67007a125c1e5834f0e561a0c3948d910cfe11b422c844d0bda10640098fe31622396c56c80511fba086c79a84db1f4a13642c98529022e16e405c80bb0fa1004e2f6803d092e0f2c1a787290e9a19fc3998473066e0eec1d98013015601cc27d43bb877628fe1b38b10802711641d98a3f00262c440288e5b15b113ee047852b073a143c27d46bf8d7e1ee21ddc47108da0eea51fc3b306b219f21dcc44b082e28d401e8acb092e0f2c1a783b9159e1ccc36e803d041d0ee620b844b146a0f2c01e8acb0772125c74f4a3d814e3c021dcc417089628d41e5803d1596125c1a787290e9a1cac341846d09b62b2c2dc85b308e229841dc8a70946b2b2c5808b0f146a16f457a4a3b88b212ec25c83eb95aa396c57f43b989ea113427b87810eb21dcc20a807508ae0ee41de800b023a034c1f98a3d08ca0fac51d4a3d831202ec5848094946b2c3c54e8b03079a105432586570baa28d248ec91d160928d622b8a449463107420d87d0923b105c2258acb092e00f448e834f0e661b741078ac6930b116456e8e5b162924761eb8b3488d311645708e5b1631112e20b844b00762b22225cb371596023c225839d06da) (q (ReplayFast.packedGroup 6 0x2b0e16e8242958319ac2324abf9cc2117a55ec27b1b692aee76b8ffa957304841f84ab793fe0af44d84aad9c7e399a107cdcd041d116e0298f4f08b601a2555c6490caa1752552c6650882399a551c3a907e1286615f82b914312a8613d8ff28d0f045c15346818d0e1a02215c431085605e47024a8f8cd607a45474a9f8cde119254cc11702952a4e337845c951f39dc7904a8d89723aba09ac0d702692a2e2c982bd0b8914f6337853d08c92a2630b86131a012a1e305877c8dc31b845424697806a3e1402986968f2b04cc15b40038f1a1e546cf86dd00060832542c4c11fe106d60848ee6833736c41c14199833206d40cd4a818376065253fc707054d29f60bf82f294f7164c51a4a799832153c61b4a758cd607a423240af802a02ba539c69b0de11ce6373873916d524a615d892894e3192432a858509ce1752019c03316a117ce0f385f294df07bc2f947279caa36dc39345f38ce639e439344758be611d2536c025013d29ae10f82b694d3087c7474a678d461b8a532c03700d2298e6eb878494c338cc2324a5f82e60bba3cdc7ad0f3514f63b8879d0a79291e1338536948b1eac2e14a418112091251fc8f512020bec48943a1867a0e8251dc5531fa528e60f48d468f8b384c3e2435d886a0d7251ac6611fe928c62948f9a930b125c7ca45b9898616e226cc1e309b110660f6841892f300f41a7494d861e3d8248ec31d1f0520360fa8154901707b471245b3887a390a230c44f08c111262528448825f04bc2d947b780863f523d9c2fb1e5d1ebe1868f0c8f270784746478f866e37923bfc3370f5d1dd60ff87748ec707ec3b147278ce61c9a3b3c6771b451d6e22b8d868e9b125c3c2473d80e61cee27982368d7f130c262865c854f164c15346b79cce3bdc1d2469d82ea10ba1dfc5fd077d17b60e681c703550efe0ba83bf085d16e627e84a7091d016e02d81d88b67089415b454f87ae0f7461945159a4e34a43088d2289f7079c0a544d98872399a234c80b101a123a20fc443185910660528f031cc90fa6053852707490f262ad8588877b020c12343b38bf609ec18482ef039a0ac21d8c1f306650df6293900486bb1ed4768845e841f078c0cb40cf85760ae44a6407b8cd626ba036c06d00f6400c0678a99164a134c0098b2f202e0e3458e40cf873201ee03680cf06aa134c1ba406d89a60ef41b6806d161a0ecc1b683bd157e12648018b0306fa033403d8a91041e00fc7a5420f831a2c1a03dc3bd06da01b41cd8b0c80db0ef41b68abf093207ec8018b03019e0ce4036807b06fa033401f820d0da6083c57183b115220e44580807d06b90ec61de836d00da033c19c8abf093201ec1be820f15c600fc8018b03041a1b4c06681fb00e60d7633e805314f1083e01f90031606083436d86b50da607ec8098b0109e21de42a98aed007e400c58180cd050e2bec07e818f160d01ee24c81fb20062c0c53184d300262a441c88b0114f200d4107805309e20ce4036844d08ae1b4c36d86d70cfe1de434d8dbd1fc60d741d5854f076a0ec47cc868d148201ec28a43bd877a0f241f4849709a600dc20c80131f262a2a20cc037019e125c1be8fa71f210fa624b84d314da29c4009803907d10ef61e4849709a60ef40218a8f00260fa61be8f6a877b0f2454580cf00da125c269801300720df41a7872b0d06136c26c86690e661a74394874d0cfe10640668569089a298453880531fc63e641ae8fa50a4e04e409f83e9135e029c3d587b30d961df420f854f077910661e49003152e134c0098039092e0df41a787330dba00e423443c9892e400c1e4841906fa01041a787330dba11a61068ac48833125c2698417153a2b14021820d1f1a29fa1e4c3c9019e125c234837d008203341a787290e661d3435b86dd01fa08345668395083111a624b845909a60ecc5668043041a3e5436d85b10d36104409b8f99150910665618ac90832401c1438aba88332b240c78abc8793033c1e484971f72106401b8a708833125c036834f0e661cac34e868309b616c470a81371f3229c21e4c0cf09a60df420b83c9006e010c53843c9892e0ce403683c9083219fc234877903f608041448aba88d301b41d5855306ba014c1448a7488331ca41a643c9892e13b42788419158608347c68a7c86fb0df480184fb0792033c2348b03079e2c1a234d003007e12641e9846916490df627d803f0792033c036845908ae16cc58783d516060f0c70980c5004a151c243838b16020df453c45b389f600fc1e480eb019e01b422c845707ba389c1e18e13018a00942a3848707162c8c543837d893207ec19c8053041a1b4c33f867d0ef20df47f144fb879213ec55f83dd159d13ee27d9003158911a657c80eb14fe386c23444fb87920f4c55f44699c2a050c2d88e0287930db41e443eb8e721b6a1e4c3c920062cbc1ed8b3487932cbc1e78b24831300cc7c840d1a0060f3c1b68b24819f033c22c80d0819f134c067841707922a740c443c9867a033c269801309f60f241cc83ea8793033c1e486bf006a3ed21f5c45907d50f26269841708b22a740c483c91cb611a457f83cb162d11a62698013073213ea1e4c4d3082e2a740c483c915aa0f2c56f43c995ae0d944c240cf88b2261406783c903120f4c1e78b171cb60d9456a43c988b2115c80183c31c2611a4010848307b6) (ReplayFast.packedGroup 6 0x5f40bc4ffb896216227f8c17f1d260f147f84ff582fe3fc630282ee891b07d4199447f88fe12342c44fd5895216227e3c343095a3f1a0bcc179005d3f4e33a85d69d2705fc7494fcf8bfa1804247402b803600ac0874b15802e2c522d2c4c50b4a123a7e3c501091d3f061258f7e9f7300840874fb58cfe3d3a03ccd9f00f208e40b4867c870713c41c14f0f881a3c3a769ca9f1da60fca07cc0b101f11b2606480c701961b227d8c3230b4619727d3c3130c65017602e82289dfb0b8c77e455d8ac2157432e4c6d879a31b2641c3d11905360e33085e71d4e360c30d4f9b8aae155432e4f958bca10ec30c4f93820a043472c4ef19de2117270ec0b11c3903fe33980fe8b3b167c2ce848e89f719e470a43d599e233f41e88ce2865b04642c8866d065a1c8435d87570f5a13ec79483d50b85139626f84e49f2319dc6f24f8d8cde3aea272c4e51b893e263348ebb0ede1dc43d6879d0b8219042a14db3857e36ca787c5a108093a8e1838f0e9ad3043404e81b0820f0f2c1eb8d688203041c08083251cb207640b88ea28bdb17b448b415782ae06aa79cc1eb06551e6e294879b1e711bd629485410dea095a07cc5311d6603e412b4f5988aa0c742988f5904ad1aae3d686aa9f0f00fc10686b301ed3e0e2568fc70a3d3e062ac83c09eef149c3d14f75814e1f0a7b8c55b05053dae23b84810a3d1e6e3cd85429ec313fc28f4e15861a0ec207fc1ef1c2903e63a486f880db01b4565400581fe001407c4f5383f601447c082089ea319bc8054973888610d44b947bd886a1ef2523c505148d324e2528c929cf3143c73c4c378bf630da4a3c669128d2b762d38adc8d0f0af43434e978a623a5a384c5ff0e113d2e2fc8e8a8f2b16b43ca43858c020e12782c30b1e09015619e80548da308043684689822e1a226f8c9251be138fe71f8a9e952700ec76b4a219a163dec6304971944625c421c8a208e7f19bc39f8a929c7719bc71d85409c2709ec71c4a478996291a6edce1306e6376a264c4c90a6d36e66dc89d08f473a0c3d18a169e8b0b244aa48139026274a79ac9cb12b60bdc4dd4b9187ae0f2c5c84c95894232525fdcbf718060f445fd4b9b819a0f4c5cd4e1b852e386c1474d77893235da649c49d092e324a797c499093e12946a14cf59e5e0f741e98cf49e5f33ac1ea8ce09e2b127c2498c8884cf099c5994ddb8c9219546ed4f0197ca050c6294eeb982a050c6714ed98246057248dc56512353b5e0398f529d3f00fc5a34e8d893e083273cc49d02bd343e5bb8d1f18ce343c73bc0371f121d32734c2bb0155398617b88b09283161c25946c78d8e2502721c9b5125938fe3378ffc841f078c1074e2f8cde4022713c3730459375e77b8eb2925326d4494893a986f0c241784b6b83ce0afc50a4941986e2daa452c0e10785204e6eb8962819f033c45282bf12811af635e88129c4b30a41e88c16942b19c419648b78b22285235ec8b7057e1af2152c5930549386e06d810e883f03cc20f419383ba064a70ace791b6536e66dc89609c27192432a8de58b0617526edc5830bad37663d18e829baf0bdc4e14db985ee270256acaf9201d29fe57c81330f2a2b548064a619c7229fc7054a178ce21502492c341067e0dd2363cc3703ce0784492461d8bce0594363861c8e2f1f2438b8ea6914b033c50b4813914a204a03dc66b14c201ea6d8c1cd03aa02340914da38ae611047794d8780ae08722a2c4470a89351e0f7846496331e9430c491b81ce0f1a48bc1091c1d2456075829291e709ec58c82ee91db23cc47682bf057a2452479c91b11e60ae448b4a2b838e0ada50ccead0415083e0b2820e916f1af415d8802914b22dc15c88a481bb037408749478cd619b4515494392860aec4a34a119432284264fc05300a2327a61bc1ef03c607a44914b95825e3c92011c023003e00541128d8900c52b4656c8ad096d725140ee8974942b164c50a4b35810201fc0ec4b338a0a0912597c08903b12ca67178a92964b102c77a47bb8b221eea590c1091c312c760908a5e963709ec7f98b19839a0ad258bc5bd17292c56012810e900f0af44034b138b7a35ba506c1171419297e21c81670f7d225e2828242900f19840ee80f30f6315cc3d84709860e1c223d5cad303761c12384c28114bd1c160798e408d7b201c15e8896854f0a9c38487050ee61af43d5846102960f6c2e14a818906121c29b432981e6079c17e844706521c8439186bb0d8a2a023d8c1170b261ec2520c2ed14820bba53fc17b04891b2653f86c8958b111c5624b1186ce101a586c1e914692c2627e851e95ff05cc183827b05dd2be6101820705652bde0ee8e670ede1db435d86c115032a040a547bb9e7e179c17d87bb0c351e2e22985b30bca1d7c3c54af585020bba578c96305fa2812577c6610ae6170a22fc44301e6117c72f814895d70ae44db4ae78442018a56ec21f15b92b961a2834110ba3c6441e4ae1808a043a56fc40f0bb52b7613f82b295b7192432a857f0ba92b661a2834107fd26d67d189b495af081c1a28565091d21d6026806890e721cc43a848e90d32194434848e95ab09fc15a4ad383d203cc7308e3095a304c42024acf85f2179c566c5730c3523e60f188f8841f083c22f4abf83d2045c55f4ac58c361b1e36381948be70afc2f946858d0a02623d8c7b10b85)))) (q (q (ReplayFast.packedGroup 6 0x231478c889b0b26109e3be852711710ebe7c6876b0eba07b42288609086a109c21283af11221f742c785930efa149c45d458f9f1a1dc43ce876b066a380c3be8541200a163c27884d719f122467c687770ed607b41a083451122380c3be858b080e044436580a72105380e293908291233e343b581ed0b261df429385291106415415d8db68773149c298889080ab07bc21a8a15142e3b3405383e91df2401406084b906f20dec249803100a6136c70183b90f06050c02a83e0a06305cc818508f909a1af4055508d8f5e2132845c66b09b1397e72f84609fe70c6418e8880904b1dbc383876b0fc2422c7f98691014e20927f9c16102da208c7f98aa104de1a1c410508b862e0c7482a881ea1030d041a2859121014226245847d091212141a083450b22164c2348f191005421e1a183450efa3cfc2f288811d26222282cc341068a16442c9905891a3114c22888d0a10b029c45f480f86860d144074e4785f6391a841c341068a226478c88baa0af0d041a2905695cb0cd43ee88ad11aa1ab4443483983c6399c3bb844f10720c7405287bf20160464572506186820d1408c811720c142062c99060910f0d041a2887f1e32221a829c341068a16442c99052a0ff0bac17681c50c8a0cca83ecdb310992c6658c876ca0f719cc33388e29cc3398441640d58aa6035283cc317063a415444550778ce2150a83ac527117d41ce3b984d89d9f3b3c79c50718a522302837c5e50cce186a834c1d30cb940ee19f834520d240ec1e783d91a5941a619f8343068a30546118c27185a10541e590689bc7168c15946ffa0aa221206ac0d5059209e437f8de2a03340641a4506d82e60baa835c3330d7941a6464904f1dde412446750678cca297a3a8c27b05660ac432787509ffb12743c24a6394c601aa6c3c64f0c8a175a429c341067e0dd4269848b08fa1224242887110d21f9c429866f1f1a149c7fe44c18982361a832c10902b5418e327862c90e71224245847d090a21ca830c8a71e32235a82fc31b063a21fa828c0a51e0707b405f445d8ee61172768c1ed1e06399a2d9c44503c619942d98ed11ccd412e8259051106141760f68e3a924b13ac492505b86860d140b3816510c23a4c422480f901e3a4c402505991423c6446950578fd63c643f948e5838a0cca470c66b08b9237e46f88e10cde239246fc6690cd6237a82ac26b1099414682888e2a0a7208478c8828a0a310e446e504f86860d147f74dd58bce3752826c5270e85412e825843f088a2362825c82d086e20aa824d049088e11144665049904e11044164ad98812168456c504784f60a3a1d6c67d023a0eb41f8440186820d14094840b080141160f680c12087362c3b88f8c9e7b0bec79e5041839a071c0d6503f9aca0f4c619503d9ac234dc1e88d6ea0770cfc1a28d611a6e0f4c6165039891611f4244848510d13bbe0ba8eee9d373b3474d8eb0a06f029c45c50359fe617ec144862ea0670be471e503185e2191470a502f83e204240d6502d84f62aca815c89b1e322312814c16f020a06b22b0c56107813c460f88f10a04f0be46d15025825210340ac4dd5888a078c6ea502389fa13fc32e414d822e0af40a645678c8a159a7e9cfd317c940862c284b281cf039c6d54f2f8caa19242ed4c939e5e324c63a849318e5407e64485bd1919325633c8c949fbf19dc7ef47a78f4e15ea201c5a108050f261e4828ca03b01041a64185991a31841458be48193061406480fca02f04a42d0840d08053bde77b8f8c958307b456043b987721d327d5cfab1ea90ed60fa86e8867b014c19e867f0cfa0ed47a7450b899e36d4114408b8116142c122500f8aba0f1a806c40f02b53e862d18e8e9d6b110c0554979822e3e84343419782ca0bec0cb448d8cf212324a7c3d712f1157e22c8eb48373157c14140c39422253a05ec0bd0372030a805c31b022e1b2a7e9cc8707b632322b8c5710a2618623a8c1cd05dd0f9673383e50ea21db275bc39b0c61109e7338ed1084d2c763358b1c95eb17fc57a4e438bf61bb26ddc1751e9636ec1ca81ae965f15a431740878482021c5974cf58b06176264ac5a30bb52fee2948b378cde3ff47c64b2799ea2fea58fc3a91e512c1e24c820a89cf1384273848e826b04d40ec4ae992363d0c14749299252390a565c49719292b266718cf107a62ff2559c5a305692a6e13e82b095073b240d44929864e24a2465c1e703d623c213bc5831fa5087625d829b09b61e0c6c886fd043a002c13b47379d6e3d5a066c1ff00e619f2062cac9018a3dec1cc8b06818b2a0c54d803b03f6116422b873711962cdc25180cd163e404c5748073041a1b4c36d8731071a2c1c19b834f0cfa0f4406283c3164d03364658b3709462a6c03a833b0e6e00ec0fd820d1ef61b4c583867d019a402a465c8cb0e6f116402880530e6d232e54d900d163e404c57480731ef62c1c8018b27067a2b2c06680d511962aca806ca9b067601d47bd8b07159603348064acb807607ec34686db1f0a0dbc565500d9536402e1b780129fff069c7734af3894e147a066c0cd01962bcc7ff8b269577199455d4ead89323e147568fdaa01311140f18ef29b6f3e346db8a149dc710ec3da4e0b887a3b8a3afc3051c1518e62d083fe8c6f18e431b83a907e210943aac75f0ea9401e19285350cb939b60f18e6c82f3) (q (ReplayFast.packedGroup 6 0xdfc20087f303da1d9c4268259113a0aec6db88d484b30c2401484890766384c10f82448383204420088d2836f1dac3ae8dd10ede1d5c1bf904f10e616441f881bf024206dc466882d11b22284705863f038107f62e083e307be12e424b80411b3107061bf83090766384c109822f04b2087c44541b790e619ac0db816d101e0dfc827876f0eae21cc2c883f10242227c3ef88c9038206fc1f684530ed61d143a98609066a236c45e85271d120d5c3be84f703fa0f8c0758e1f154107f62b6857508e906de439866b0ede1d5c2c883f103761dac3ae83450846109427b85e903fa0d240db85bd10a60dcc6b241b790e615d43b787570b220fc4090811d036e0fb41f387770e4a1eb40b683350b8a12e4368885308220dfc1a28767198a213413d8a1511450ee601b8a6286931dac3ae876f0eae21cc2c883f1037610942f4833f068a34bc1bf8609094240620fec76b0eba1dbc3ab88730b220fc40dd84250bd2108c27b866b07da1eb419a85c1097207f43ed83b9092e35e41a443b9867e0d1469741fd90e616443b787ad0cd61d5c1f685c109721dac3ae83f1037610942f4863f084613dc09081bf1ba21d4c1bf833507c60f7c0208497069a1ca43bc81fd03fe1f5c12c87d5043e0eca1bfc37f20710e7e7bd8c9086ff0ee4385839f20aa0ee4439885b10fa1104470876d0f4a1dbc3d684210cd605b457782bf06fe18fc2f2880f024e145c30f82fd0e7e245c417451790fa0dfc1cf905510b611043078e3c86ff21cc1cf905510fa216c22088e10ede1eb433584210b820c5c3b687a50ed61c1422a86190efa124c293852b0a5a0dfc28b439f90e619ac42d887d088223843b787ad0842122c23e858907721c2c2e08531062e1dac6e887730e0a05b43bd82130f8209ec1cf43a1860e0914175439f88aa0cfc1a08343068a35046aa8d671abe334424b84b9073e08041d084f70f011f0670e88808ef721cc33585c10e1b134c1164531877221cc42d887d088223843b787ad0a621c2c5774531877214c4385c341068a3c640b688730b161644456885304f63a44208453186820d141dc8f1905321084245847d0b120cfc29882c1026e10442f1cd3d1ef63232298c8730cd6216c43e844111c21dbc3d684210b821c1429883b905321dac3a28dd10ee61154245847d0b120d0c1a2870b0e1a364439a85e31d261dec843878101623acc74b85e51ed2130412c477b868a0c7459588890752221a2f1c16d10e60cd43ec8ff311661e0426b84d50bc617843bd43b982da2114439885b10fa1104470876f0f5a1dcc335870508aa0d0c1a28e93107a0c6c2c98aef057641541dc87810bca2182210c87310b615cc1a2834302da22d474988dd086a23843b587450ede1d5c3bb90810ada15d4335870508aa0cd41a087f911ce07b405383e90a4e3a241bc8421114e3c6413d88d707520d5c1f8811d0da23332210c31b084e1df446b84210802402c40a470590b621cc382857311851c1642d816d10e60d0c1a288c3115222fc3308e93089e110447088bd0ede1dac3b687730bca1d5c3d6875d0f4a3e5438290830b220ea41f881bb1bfd1c16330831b0b2617043c0853911811bfe18b831d0dfd163e2c9858e8be3091461b445d8b260aec2e142cf82e60c2c81742cb91b202ac15d8b1b113d09261a08345115a3c6444a41998c9e18ba0b6c16d033220720b6d03910b63bbc43982cb0cc2179c245847d02da1624163802d005212242b9844108ba0b3c82a82830492334465f82c91de1163e15e8b0c8a630ee4838888288bb179c0f79026859f21cc16586610bce0c641a083451e322344167858f119a22e422e87810a6222148199054859f0d041a28f1911a221cc16586610bce122c23e816d0b120c641a18573059e234c82c88d91dc60ea438d8d591a9a1e041cf88be859f0d041a28f1910ba21cc3de8860859705b443e4199891611f40b68589058e21cc0168029091205940cc88cf0f82238c33581e31cce1dac3b687770d821c943ee85f120aa09243828283059624540ca42cb867e0d1416782cb1946329c1e88ca48e0b06640b685f120aa224c43988e303c619ac46787c11cce1dac3bb87250fba374438282cf1d62230a382c5f1109a06640b68873119e1f0447181e30cd6399c3b686c102ca065438280eb076a20522f8c87302da066447181e30cd6233c3e08e670ed61ddc39287dd0bbe0d0c1a285f111ba10cc3b686c11ca6392440a80eb1c3d1f760f1866b089e420418c877d0fba224c82a82f706551f7629888c28f83110c47141998306412442d82fb10e619842f38165091611f40b685890ae6360c30d87c10d8a0cfc1a28d671a820f4c562819903be00f476b8c908f77114c3dd46818d0201aa0b6d04f02d9163e4398341068a163a2f7c767082105b6438816d10c10d763be85eb0bde33e20b6c8df063221cc1a0834508a217c40b6835d20b2233483a87810eb21c6c3ee88a11e32234c1d48f291c160fc4408882d0222245a3eec45111be41d443990590f021d643dc88cd084e234c3fa9085080220440f2900a884f0ea455c435d91be0d74213458f8b22164c81544278be2114418c88730fe21ef421a90570b260ebc3be876b11c10ebe29387ee86bb05b42f88451063221cc0f68f8d0ed60ebc2c8835d084d0ebe7c6876b08a221cc1a08345075e) (ReplayFast.packedGroup 6 0x3cc221814f15a62fe45fb8c0115ee045c08c9061006e0bd417d8ae508b50b3e0b684fb10390b2e01480fe854f12340fa828502a90a462cd8426805305b4014840f124900a6014880080ab2b640b6402980aa04dc0b6848b005a00740148283059619d42c182a71c2a0c3c0878290854f00a4153884c859700a416582cf109a05b40db8e15207221f43329049103a1f9c82d8838859f015415c81e7112a228445382f91cf50b2e0149055054f0ae441e402982da13ac09b85b1005a11f40148489067e00741a082990b460a9c42686790596147c70a82c3021e027c388870f0e621b643c38c93167208341a68c6b1fb631ca165c16d09d6168c7c8884c854f05b442984eb081201540f3884505960a9c16787f5105a398412c816501e641ec47190491d9d0b3e0f3816d1cf6394c17c825910610b2e0b688cd1cf6096417c88ce84a714a412942a783ce05b415388d304b239ec17c88d6854f079c0b682a70fea096483d88e305f23ce4391871b1dc63bbc46c42a79cf60be443e816d04b319d46f24251814e3a720fec6510c5d06de33c826c80ab0d0c1a28e93036e0ae40fe889f1132228c3f587d702da16c4338852711423aec3b7876b0ee21ddc3a987451b161e743928055113507f60db81fd02da09ec6f1821f205a07342d18b1b068a0d0c749825111ba2364153904b10560bf471e425182da168c58d827b1bc6087c81681cd02220d141a18e9306823c6446881e704b2238c153825110590a9e0148489074109660b685a3163641ec6a3816d04f6378c10f902d039a1ddc39280290912091417582f51ce9094e109825684a30c5c0b38fd083fb06dc0f382b902da07f412980a704a22262129c1b705721fac0db82b903ce07f40b6825184f6087c6f141fd82da07f42d1825316360942129c0a5014e220a128c7f903fa1fa43fb83af0cce05b40de834506863a4c05888bd210640b413d81cd1bc622e4109843b075237fc3b087650dee1c94129832b045e0bd417541fd90fe02943f541b7868a0d0c749816d20aa213433c81fd038206dc128904b104e0a9c12c87e7037a029484288930cca20e2153c16d0cf20ccc0e3902c84b3415442681fd02da19e40e081b7104e122c23e8489090a417c44d811710d20d141a18e9304b2237452f866f11cd0966833886084a30c0442641c186060ec20dbc16d068a0d0c74981370b6200b419f801d0682043c0e0903b036e03cc6148c1718420f4471685d1207e26145f341b7805a04dc00e810f03fa0d141a18e93109a0c0481d816d0cf20ccc0ed90551062207c415882d0fc22a94204876f0ed620a43ab8dd1075204641f886410b361e7c41082130ea105b643981b702da096415f825084b30d141a1816d1d260b2c0db903903d221cc335844f026e0dfc016833f003a0d0412c810f104e414c41581c108c21dbc3d685c31c9e104478c8821022e209212cc85b02da0dfc782826f0bf60d141a18e93036e40e40f4887304922bfc12c889f0e4610d43b9846084b30dfc81c81b710e61ebc83e424983d219ac2c98117054d05b616581b7207207a4439866b026e0dfc0b68341068a22ac41182cf209e22bc21a84610ede1aec3d6830b029603ac81d841106260f9c8208249080e164c323864f04b10c2e0db837f10e60afc84642cb90e640e433581b706fe05b416588ab1c62413c3b788af0eae0b3c56982bd163e0922167c1b702da045c08c824885970dfc2fd834506863a4c43990390cd606dc09b834104a20afc16787ab15a60444429841105ea101c32382ca859f21cc0db82bf2072232421c80aa859721cc81c866b036e04dc1bf8341068a38c43b787ad15a604444298411080e162c12ccb2f0b8509461bf81fd909a0c1433b90550bf600a42448333038a091417841b786fe413c0b688730052122419f834106860d140db885b04a21f6445888af0fda201419a82470cd610d40f684011aae352c6978cbd08c222b427c876f0ed616443ab875d07e206ec21285e903fa0f740848c2884a306dc1bf830b02e60944817881084a30dfc0db802909123af41229055064e17ec128825915fe423a12cc2cf06fd09461bf81b702e60c2c42d816d086a40bc40741b786fe413c0db81c11192209c21c88cc8383070421a844310550706416843d11b106de1bf904f10e606dc12882cb20f241643fa882d11b242140e0816703be114412c88a1084e04846e0425986fe05b412c88b0859719ac2308e3103da1f82128c8731192209c84588cc836f0dfc82788730ed637440db833506920b2c37f88c90fe2209c4669037163a226c18483b31c26084c10f822f04a22212165c34907ce06dc19a837f209e05b4439848b090a0ea44078767109a09642d782ca869306dc19a876f0f5a0d2443981c10cd60dfc245802d08fa00a42448485003a0d041a28356869307040db83350eee1c9420087f303da0dfc4398767109a235412c8a150576227219ac37f209e05b445588af100a0ea420088ac836f05b40db884483fb1eb43a98873066a07f20dbc76f0f5a0dfc439848b005a11f40148489090a00741a08345036e0704335834906af11a4844810f1e32200c1ab85c305761af482a8677060a41ac0e285f086af200c404856906fe0c242fd887300520cfc1a28b2705761af482a8677066618b40e28f07186d0d2643981b70382))) (q (ReplayFast.packedGroup 6 0x11a404a83a3060a39f44b844698a4e19bc7608e70882f013c34043719562105c55a83d706e22aa2036cfb300d90ede1db84690bd2134421d83131401134626885e988d20edc22b8441086a17a44fd8311139d17a638583b688d3115c4f3846913de0c4c1db4469886e27a21dbc45708d20edc2ca859793de10dc4f34595888210d44fd43b7876e116422b89f113ee0ea44f443b788d2072c0e981ad153a06bc57e84d107220e6c1db86171401134622b89f688d3072c0e981af0ca6192c75b437d878e15642fa862e86f7166c55c4343868623cc15a864509a10de633c84d115650cf628d851d0b390cee2c2857f091d0946252804307a21e9a0fcc5f90c5501f634f8f5680af19bc2a1402b814a1bfa003c86d10ca1f8c77b886d00ae1f8c427886503da10f42948e7107d2001c3a1843d00fa0de41bd833b014a07e40158e650dfe10641be876b0062014c24984b90eba146467c878d0bd201e419e8424805710f403e81ed0872106c20e802b1d9a362c3b88a9e80570cec0f6843d014a19bc227852900360bd418e8bfb153e0944249876b0062014c6e887130efa3eac015825680fb0dec0f680a50cde14a46ef8e9b0df237443b986af0f3213640608f410a8600c42498fac800f1f8c4368057109e39c4432843d0cde14a403e86f90f42377c7a085430926001a03ec7731f19001e7b48735000d015e3f1886d10ca10f429481ed0e86213c02b866f0f9211a43b84057887a14a4052866f109e1c34742843d014a14a40f6870d0df2095c6ef85110a2619bc22780570e961ac406080bf00a21f4c38a4057887a0294294870d0df2095c6ef85110a2619bc227831d03f239c41f4833b00fa015c39c87151d9a106435484370c1a1df43a085970b2a1b4239cc1ed0cde094238ac71500360bd421e831d03f200c47d58f570bce1a7c3c0807900551c3628881ed0ee61abc3a48f2b018202fc0188e7100ea369a385c2f51cf9016e02f805a835307c470f81a88e0b07cc33b831102ea39343ad46ff83da36a237ac001001603ea367c6cf06b51b4639c84c089cf365c54243af875e0a4200ec01d09cd1af600e8fce8b4b00742d24179803a05e2349c01d15051a2600e8ec889cb0074272459d803a1672339c01d1f25040600e81008c3f007476c461d803a36c22f8c01d15a9179600e8a7e8047007401145d1803a2e522dcc01d0b71170600e8f248b3f00746fa4575803a37122b6c01d1b11048e00e812282630074098402f803a00ba247c01d091d15162d09025081a0a2c2eb4531888a4012296c207040638da295c1d120d10ece33383b28a1714a483b44f780c2142a244c1ef1b6d11fe05a8ae688bf19cc6a344218942253a200c4a515950b1624c82c486af07bc465412b82562a6a1a4c0831df90b6600e824b087a3962150c2fb0c390a7e0f18aac849f077422f420184021a22126c1dd0a8900a63338ace8007127c001401b8052006c3d782d8828f0afc07f401b8036081c10280291c7210044248029040e0d24146401b90ca113c40c81e3040e08140148e39108205940a3843d063a080c00d8c3d188e093c126886d0cde0a8c41d84f7040e080c227843d063a212473a872303860444158401b9032051c013801b013e10f43f180a510ca113c0f18207040a00a471c884102ca08cc304824b10da09b433784f710760a8414f8e870de90a7e27b883b005219dc337843d0a5202942278207040a38e4420831d05460d5c14f8cc086af19bc227869103861e6438a854105ae143c2ef8630854310f4052831d040e080c5d78bb305423b0a0a3c147005210f43f1881910ca21b46ef85290cde1be46e887730f3213642a0885f0a1e17e4376414790ca051c1038205005238e421e884910321f8c2008165014a39d4740871c85b310f4138c24b04d9051e1038205005238e4420402b85ae122416c40298056081c42488790cce10840a3881903c21e4c38f87a5051a0a3c075856906ae217c01488410bce05945628856828f14ac420802b10f2108442486670fa610f41038203040a0a3414780eb02121ff423f81e71bc60cac41d87210572045c35d8cc1189a3264654814704e208c401a8f528a57081c102906c88432124103820508420bf417581731031145e288877889f3081c1018de288431084424402b840e0a3c015847e89ef081c10182b30562191c268c1c70665122e0f98ec6891308cc349448583ea381a21ec43d10c900ae27d8207091a00ac146447d82523c3a23ac66f0a4e1f34766443d90da10f40f78a9f0ee219bc42784698f3a080c29384518e1a150a21ec83504d62122151c2d305420a8c3e84427862640ba211c1ef1c75108617c88408803206417b884087bf07ac50a43d383d63dda1d9c2f91e710ebe3aa87b48743149c50b437f83de1e8a1abc43f20dd0d263d78767005500a60bf8028868b14cc13443438c9e191c18088e505dd0d061818ff6867f164c08b86bb0e0e1eb40a586870b860cd60758f2686170bbc17582cf8a1213d2165c5c90b9e19720b6c3d907a633ca0a7c59f09a1015621e84470886294a016c1e303c2077c48c4029840e081430282f2803b40e400e82cb10990076245847d09121214434885b10a605b4207880110e219bc193905510a605b42078055005200b419f801d06820d1427d810f164e17442c182cf1c62) (q (ReplayFast.packedGroup 6 0x221601d803f1741220e2c1863290a7214c49648819f163fd4808487f8796358a402c47b0a3d1ec669b8f7b190d1a4e6a283db1a7d0a860ee80f3088e0a8216bc51d05ad092615e82488cdb19843d8432d80361a4a080c1f10201079e0f3832c8bff127c7e2445d8cda11722f2c5ad0bc90bb62ff82ec8ac719a440245498cee152223fc66b1c610496092847e85d3158c174445388a63ba243ec1df1d9d1ec615e87b090f30c6c4bc407983fe01e2364c31b0d91108e29384228ae319a42b8487386362c722e0caf90b81216e42d89d4869701047ec834a90e3152c379481d9a6e34f41ed8c148adb0ad457c856c8563207410182b08fd31ca41a7478d879e1fa469a40cf819e1e32071c0e303b10bb614082ec87bb38b41ee8e450ab921a6070845690cb199458c8e6690c324dc4ff82bf13a1157e2af837e909b2134496485f85f6375242ecf731a15216e4b282fd140d0bde17b8fc890af03fc4ff485381fe24da427c6510c61213649e82f912552126082810d005d21160858103005d0e4e7a38392887710ec4fb484193d23c6c4f7483d96e2334c0a18c04885b05e4216483b8d1204d2174c2e901c60a0a41cc4ad0b1120d60588f589063035c087482f84f63a42416c3b70b1120ae0208b9c90530234344817b0629017e02f812906c10bce18a827b05e5209e06b8ae0904b11dc2418588904714241bf48218ac60a3a40fc1e511f520762d382b4902b045c7b18f20902313fc303480f8a1a123a404c4a70ba9171633485c4900b19ac3308a58894b12842528e79192d1f8e17985ff0fc5200e32a86490bad20062d685d08ffb17fc301801c81cf039c6da42e185c2021a2eac4590a3d131e26385d50b4608a23fbc5090fed18163028a7c8ff3147428d85a68fef0b8c12147f5877638123f9cbd50b7a2f6229ec6790a791fc62d3837e8fdf0cec2ea47ed8b4609623f5c67507451fa61ec855c87bb15741ee8e2c8b5313fc2ff848e8abf157c2d4848e8f1b283c3c68a2c87fb0ff40ec47e783d223ba3f1c603091d1f861dd80e11c091f7e0f881aa8fbb1f741ec83db19d51f7667283dd1a011f6e1eb8bfe8fb32924527844513051f5e4c98441131d1f561ee83db1a6d169e2d585a7091d1f4e35e843182f210c23e6c503091d1f066378be507b2321a170c2e103b11eae125843d064a189c28d851d0776123a3d3c6230c4e0dfa3c6c2bd128917a60e481d50bd205523c3c5330b3e1c24123477b8b7a34423b2c59d0ba91d860a8815303b11d4e3a98cfa8eb72fcc0a18caa8617020c18582408eab020404f4753828630c23a5c1cf039206b239cc64f0c8a175238ac40f0b5d18f61f38410884b18941db43ef950216e21f6c0db005d06ee3b7876b0eae1d741f683ef0c7a06ec212470d920623fc15d89108e1705e421746df811a00ba368cf6d0411030e508894301851afe24f84a3187114ae2818ac2833713c40cd40cd9f1e033434f4429885214aa358c6bd086119765d38c55031a2f6a0bbc17b02ee00ba1c5c42f0715195e6eb87c88ca7072474c464b9fee246a2f4c10302160b621a1c27b06020d0a1b8c44706e1176e16c82688b8f168420685d68abb15742e38c2b07ae304a2e3c3cb079a30722aece25186915262fd83050c5d14f62d185d489a3179c17d900888d3168420485da80b73c045aa40138026016a165c01305951166009902288af004c807444d80263c4209ac0130269108600986de810f004c04341b9802606e220ec013200d106e00988a48203004c080441580262cd21ddc0130ab90ede0098f9a80bb004c02e43a380263ec21cac0130d7d038600980e08727004c70843818026171a06bc01301ad0dfe009865c83b3004c0ec43718cc22b320abc1f102ad0d6e624829b187d0b5e00982030c42189428d8e11091d0946238846f070200241ad41d78a9209420e9c6d50d063eba0e5c0351d5d0316271848e8027004c06240d1806a3eda04ac025048d01b614d84c08027025403680d100260dcc5828f73158d004e00980d186de01b404a401380260f2c1e7865305ae192c0e58631012a0a2c55440138ca60b5c32581cb0c620254801801316060f641458aae8027025480180d106de0e640098a9681a3034404a41cb812a400c1b881d705ae0254314900306e22bf41db864b0396074c1ec8aaf066640d422b8db9086a110c4af4371872e0f3c1e5837105ae025431483b708ae2bec580841506fe0e6c548437f8322257a1b8c2d7012a18a41db865303a6404c1ca839305e22b8c57d8aa915220a240c88f4515d90256325865305ae18ac1c7809485af0edc16b83a320290b5e22b805505ae10d421d899085af115c02a898b0882261a04ac09507760b5c54e837f07b60dc21bfcab507b20dfa1ddc3cd07960dfe1cb8b0e85af2cb41eb81d7872e2c0a04ac50f076e194c32584570746405431782f5012a0eec4bf897712fa260420d841d0a4e0dfc4b8830512de0c644bb852712fe19bc22c897b03ae113432b85411d7e1e642cd871312d63b9416b43bb8a1e115c4f4843903c628cc8268a42812b194c32583b7074640543178b23012a27a21d1c3b708ae0e8c7fc897e8747115c1dd40958a1e115c04a843903c628cc521852707362a540c6801309a614f204ac2f50a1e0edc22b898112ee0e6c1cb8a951602108401e87330d4e) (ReplayFast.packedGroup 6 0x24fa363c28f04da0e5c0c8850f000e245411689fb0446096c325887f0d8e146c28e848f05da0f4a48ac297051e036c136839b071e001c6b48d7d149608b230ac91f0ac61ec430a897c83fb146c28e81fc86b318ec2fc8eed06b11f6650e8a25209a288a21bc7d9131e264c21b898891730da403148699ad21744097809b035d200622289e88be327fc42f89c48ac725844b18a0d12a110065748406873f22e43bd8f7b130d07f670381c70cee0c7c2a481fd0332158a1bec39f117506462008297051e036c18f837d06da0dcc1cd8e270322146c28e85490cee381c0fe8199038e158e2f881b8832309ac2878f6b04260a5c48a85631462247c43488010322185445d4869802a08a41a1886905f615cc4a1491f940226945068a0490d327044cb8a0d13850646400839f0c2a06445008913140a3b2c4f1439f90d216f41cf8d4087fb07340ea83fc88030e6c20048cf83fa2c22200c36d06fa143c0038297051e389c58a82131fda2844136864b04461b1c304851b0a3a123c1408a43125222e445d89691b72064407f84008d8f0a5c07586c71252233a400c8a912e216f44a146899492247c526838b146d08de0398f571bda08da1bec6890822001c3d78805052e09ac086837d01363c24818880111650df62088689052e3854323810506f9245649d89ff1222280c4d181e511310df61b3848b1b020df420346d180761b42467c8cf142623244c589470b26245451a866d126d1a261cd81b1020a35f46b4800704da0e3c5258e2686fb385c402867706f906be34481ae9247088c13444018802248a527c89b06fd292e12d82210dbd28c64a88963146223d23ecc7d9088a10e452a4a4392ca27844ff89111406077c82645018a022bca519cd7b19d528be6da8410945b149c4f04a2792ae25844b1848911e91dee3bd8d0c930f261c6344a178a0629847524a15942620544294a13935203fc4d8491593d2245449843d387a6241a04ac09506fd0f4e4ec89cb13d63cd41e94a1186e627ea506c5290e8622fe0f488be93f708b44f3c21f04d9262e4c589d5091227fa4c8c21f0f29262e52b80ff145d19663238658915322a462648f983da23e24c3c5bd18c916a62d482f0930b0f2c3db82090db61a6c03588ef91de2e3a4c1c22b12db397411441d798a633f467181d719e125a65d38bbd176e075c5dc45a7824e169c2f8494f84561e52453c8a702b923de30e815c8aef15dc755489f9ba6396c134417182e20232200ca8f12da25a424488f687f3253c2008c77092a31ca1fbc3f907ee227a1fdcd21150a3272070c0e107f516962d28ef4917b18fc71d432d83e60cb23ecc8bd14b51f5e3ec87d70886111c52d483b821a20ea4c0c6690a8125fe33585c292fb2174630497b806e01045a24979878a0eec14a49779c1a400424186b091af299c7ab46158322185446b497198ca3dcc686496f8a521e024b5c5630cca19bc52e442988520dfa1c5c1ed209907f632481fc81bf037c0dc41998c8e066206aca2101aa3dec1c544c98b263f2a214c3930a6d0ff6046813087f70ff432a83fb0fe90ff622c84c90fea10a41fe494f8802128c24c8d44928731a47bd8d108797250c1e5896a87770eec7064107820e253a43fc87f207925ae6368c76929f34c41e68d44928732446418c70924b35d469f83d11ac923be5c88b7d079a2e1a43fc87f07ae23ba43fc87f1a7923c632388f0922b3ccc07f8a0c91e3193c32a855e87970f5c1e58c8481ab32046218c7f01aa312232cc64f0caa19642af4423944e29245268423146d23be1e68d2c8c97192c7ae42e78602123204ac50905ce02540dc44338d7a10ca474c03700a2298a473cd8d15810efe1c283bf091d23964e889ff057626c2471c5750c59238618a82850c09237e4d689ed0576272a0d4c109035123762f482688caf26644f4895b13b2195c4f748db803229b220ac09d0136048a0a8c151082a3b9a46cc08b1d25235e5d68f7b179d235650982b9144d234e49e8aeb13ad234649082b912a5208641088ea919f275c07f8a00919b2a24682861519fd232e49b89d1057226c2410cfa912051f7641088b289cf139c80d47db8fba2fdc3ed8c029193240c07f890c918b13cc7de48c39206244415f88ea9183077c47848bf83da078c47448bd887e294245dcce51ef6315245ccc4d1ef6334a45acd191a160f4468a48b3851e3e7c14b48b199c63dec62948af816e035a456cb17173122ae7ba892e91533dcc66948a780be0dd2452c3310fee0dfa451c1c91bdd228611f8268913f10a40ec48978b4e0ada16cc23d05b1005600a8fb88703141428483808afb2c547734577839e09a2132c331065e1fdc7be889704ca0dfc15782e088d715f42358576913b16f469c489b84be2cca44cc5290e85225633c83b09127251c52b4891982a309c1e58c2c91170f3c6964805890e2012434cd3f1ee6323a3c6c3cf1a110b6616c83448abb25840b289c08aa732042a98c488717331c6968d2b01aa32d217ec9ef13960bf44ad41798cde198c52540e382f210ca06fc0df01c50a0e1418f5d090e0e2a1eec3dd0aba0f6c3c64693895a1164310851e885310a4434454f94f2153c3494885808622122a7ca790a9e0f646ba48898cea1d923f8c6750c5d0c8e19187f08dbf1a2436f418b97a6062c61648878a120b2a415c03d1055))))) (q (q (q (ReplayFast.packedGroup 6 0x23d440d88170d5a117e4a8895b0ae611741358956874b046c49088f503da2a7c3bb87250ed61d743a2876f0eae0e944a9845f12ae13044b383b312aa171c4ae847d06aa0fa44ac45c792b623d41bd8291074e257c74983771ce22562260c11b124223d40f68a9f0eee1c94337845f12ae3ce417a876b0eba0e944a9895b0ede1d5c33a85830b8e2574148895f0bf21fc222fc11b12421d9c47a81ed153e1dac3ae87770e4a0e944a98967098225542f3845e8983046c173892088bf046c4908679091a07d418d866f089e15144ae859b0efa149c4ac43a58236248472b85a3074a0eb40fa848d050a1ba21d2c11b1242395c1d287eb0bf617e44ad895512be246c21a87b5202e25721d6c9570236248447a8967076620bc4aa411b92c207a408d89670cca258c47a83ad153e13043bb826b043e1c944ab8f3907660bd422f43ad92c2046c09b85f512ae23441d680aa8beb09ac260c96103d2258c47a8a9f0ee21e746c5876b1ba21ddc2fa811b12ce199440d881712a214a42608bfa8beb25844b1811b12ce19942278a750ede1dac3b887770f5a1e743928b6b12ae17d44a9831b057a164c54585c304d61b7c7a089508beb25844b188f514ea1ddc3928b6b12ae1dc46c5876b1ba207a414c826b12a219f42948ddf0f3e02945fd80671fba235c05f40558ea223cc30182270c8a1ff402a445f8ea22552124c771037e39ba08dc961026e0e9440c811b12ae117c3bb872512c6289c5b588d112ca17d43f5411b91ea258430481e912c619bc7c6876b0ee237446c5879d023609ac4a8867d0a523d043cf8bfb1bbe124c7ee84f31eb61b8a08dc96111ea256c7c687710f3a362c3b58dd10eee19bc19381e9089e206c40b831b022e253413589510a523d0435680a517f6377c4aa869102360b4412445f58bea17dc00e87ec8cfb36144a8454384261e521d6c4a512b50e964b083a512ca13ac4b286490caa2b7c1d689208983046c7a043ad92c20eb42a18964875b25841d2c96311ea3e343b889591b163b340f688e70f9600c4053866b089e148440d881715823be43b580751ba21d141d2835500a60eb4490814712ae026434f8d910cfa044c26082bd0d923cca260c521098209ac350c79f12a10eb6560876f0eae01d401886551036205c592895d12b6164404c83ad0d3d150e4b185b111ea07a433785211f1a1d0c3b587710e8a362c3ce85430926256451e8ef907d23b3403380751fb61a8404c411b892607a4227831d014a1e7c6ef8f030182014425d84f3006201cc26d87831b2219f403c8eff02361b2a4b9c30112a925c6294895092d307a472f814a928b3bf4527423989e608e2415c8851055250e55b8936909f1924427468f806a1a3a39fc81d0a9e3f4c73b873e927f2c44208406980d238047ed45678c8e159a492c66b1249062e49f8f1f031524fe6048bc1031a345a492c66f1405247e7bd8b4e8b533dac46385a8922b258473e895690af215c4ea490595e2274a467cf6513ad171671985c4893713cc24d48c1878a0a4a450c8df0d11129645084430882259a1b5c06106d608b20afc4a502bd22be2c1851d10511e361ec878c914f335466d83d119a52286500844712c116a600d85a890e733940b68bfe90d33d1c3748e1f00b9210615d89c89053006c2ba87f08fdf27a473e89ca8fcf1964203449b893614646df8dae8a8f229c2a3822c8d27193c322869283af3c740eb46df8a722a1a1abc3570dbd1f4e1ab87d303ca24623ecc1dd11811f4e1ab86df12891f3633284648f8b26a405589b08f0f258450082fb13811cfe5cc83d717250ebe4e689a9139e0ebc4dc46df83da1f9a058c0a501622412367c07f016d1b1e48388f511fe244c488880711d51ac64df8873134d1a264e58a6f13d118667bd8c16879f0f3c670408d9bc2228c046442988b210a230ac3930451158e33086188a8f133c1ba4107820e24921e4c3c9052d13e624c8a1909b5114e27585d8821f2c54457810e87db06c46be81050dbd0e7e067874301850df60238e1a80ab13e402a400f840a003a0f3c2bf03cd0cfe1818dfa816702cc4504325860a3f7a176c20707d90ba610287cc8547007c414426986320a8a0fec2bd067d040619c86ce80ab168c3f7400f8f0e2cca006c31b08a500061cd83970002018c0fa8e07100a0ccc32286470cbe102c1b38373071e10ac3e28b2104d6143c1168213148628c400683cb00aa3dec0fe8d40801b21041be400180c6102c1b38373071e09b4092850f04d2146c28e819914d2001c1368101026e08b412d8223091e151c14b828f02160bb432587d307f20f4c4c28a4307960034000800f073e08246dc88130da60ba439f874303de25ca174c5230a4a1de2134cf6b100a19ec1368325045a27ec13082630b5e0dfc14b828f05d21d82080ce191b0204020fec8bb0b7a24920ebca0113ee10fc4b04191894e0312031c39b072e0644287800700c609ac14b828f01b607f440281d70c2a247c2b184470f61075e70a81f31bf6191c43488b280c709b41cd8397071e06442878007051e1b1c25384e306d208ac03182690a36123c56b828103ad09a646782970a1e001c4638f6104d2073c17886b115d2075e43f83d280c7233c14b828f01b6143c0038d691afa36042ed80630a06231c0d7889715ae18240ed887f0fb21a240eb82bf0576) (q (ReplayFast.packedGroup 6 0x43e7a3810e87ef3d1c1fb43bb9e8e0eea168cf4705a115567a3897881bf3d1c06f45059e8e1fd222ccf470ba9115e7a3869288433d1c3d3441b9e8e157a20acf4710590f267a3876085af3d1c16b42cb9e8e0b2a1decf4708b10ede7a38456826b3d1c09a43959e8e1082043cf47010d06e67a381b887033d1c20d437f9e8e0eda02ecf4700b90d267a38d9c859f3d1c1ca40d79e8e035a123cf4706fd07667a381d8812b3d1c3f040139e8e067442481a10025003e7a3800f012a1394041824111360b3c16584f5090208b412380550732260a123c4f50902020c12082cf11360c1c12281b7074509160578228836b2244564814317190566102824504460cea04ac00f010611e42728244801f3d1c102800f0702173400e83b704be13d2007cfd5095211e400780951e8e0ef457a8709038a073c41383c8812b3d1c7ea85550aae11e404183bd048a097c180867b06fd003e04181b51e8e003c23c83bd012a0f2418085890aaa020c33d8944812b020c0078479048a12a4272400f9e8e020c1028585012a07c420a844d0212003c0ac8887048d02561538e2102b6173c2e48f47012a141441140959e8e16142bf8083040a091419d859f083a02541a4828c8cb711140f187c91b9a065a1dcc05307710c7e1ec831e854f049c72b82a713ce3e8217bc02905ee233a2d1c1dd153111763438f2708b90f5e2c08587091d0b862758468855f2f741578c0505c230341cc838d173e301c0738c0a863f0f5c0cd42e1872e3014157cf7b17b9015600d85a300a907467a3825b065e1fdc198839303a2017417082af148e0c7a2dcc5b91555195e18e896e8cab407c62945478976151a235c46b1f7624c2235c8d512950b1616286d90f2e16f41ed861108d5194e2de819a8897127c22546498b2625fa31ac4971db503de06580f68ab315641fa462b8b7a3f6a311c34f0e561a0c39787970af211bc6fb45f7903a1f541ec8d6e80d3014c03445f583d238fa12bc52904ad17c645788828b4f123c2ba84590c610c8631483208923006c24843ff804e0ffa073c49f01cd07460e781d08a5b14b42d345bf888216fa2f5c3051c85178e1a3882a86af0d5c3e9453383c61f62266c503099902ce29980b28bbb07bc47c42d1821220ea151c017054509a61688268863f0c7c45241af803606ba2e9c2bd1029172e00d88e28b8f2e9c7bd8bb68b7f07a47544537863619842c986428493092475040c589d20312212c6230fb90c8619084250ab6097c50b44fd89fa14da252c029094a20044f745ab895a147a21fcdeb1e5e14320cdcbed03363dec60e419b97da0e346128c35072e30e41cc8ba50d7e039e03a8e63033613c4073843f1d0d074e02980350d1e08343c88ead03a6079436986691f3a3ed21e8c5bf0f9d0f361e68a331a010f361e68cf307a233921e6cd7b079a338211ac2c9046916564668cdb19ae184466c443b8b2a10ec50045478c6a3f7213ac5eb04ea3b82295c65b0c921954404450b800e1052272c25b045913062e985cb10111136084817303e2001c0d584150ca611320e8c1cd03a20b82257c77b19a50c5e18d8317135112460bb8dfc87ff123c2cf80b283770ea421a81bb1ca905460a8857c847723c41ff400b801601947c34025804a005c11d85da82a3054c0a8447d8eb2070c7f483f083a712640e98f8488ef1264029868e800b1acc002445f80e6363c3518dbd1eaa026417d8fc487d73f8c1f58f84886f39cc6ef44238aea203a1e3c64720c50eb6110826c842309b40d9c2610459062e31584e50e7218aa073c03b1ede0842001c0030bfd03867b98d36816f1474070838f016e12b425385d9031612bc23d850f0366151c0ad822d03ea087c3eb842310fe385c31d80e6836703841c780b7095a129c2ec818b095e018c13581b3043e08b20d9c3150c7610dc49488ba81cf0c5445940e1895a129c25785dd203e178c7bd889c816f09b425684a70bb211dc25781b300c60cc41978f470a3a062c1cd847b09220dd41168f7f1cb601846da80e71b5614ac07083c7016e104c58a8b390e7e24c402d8f7b041a1b4c39a83a51ed2195a1d2c75b16c506ce0d989830459062e2538477045a3d1c0c581f304d60e946bf8de100b90e96253818b095a17641d2418b894e08b425685d904da087c832818a874b0c3403143a1821a01221aec5f1140d062e49485dc823706c40c5802992c2258c01483a512ca046c49088f503da2a7c3b8879d0ed620641d68957144e245415d82f512a61304093835d0a163e2429f89510ad2143c5358fd70c8e16ac471435d8c12135426b85b712aa255c18b866f089e206c40b835d074225621aec53906b90eb60148609074a259447a81ed153e1dc43ce8d8b0ed63744337826b12a219f46ef80a517f63d0427980bf09ae146401887368053117c4a989670236248447a81ed153e1ddc392876b1ba219bc227802912ba16b43ca83ad042611f453486410d4100a61d289650b22117c4a98967074a259447a81ed153e1db43d2876b0cde113c4ad84a508fa255c48a802912aa0bd4260c8f51036205c3568751043e254223ec34304d625544b88f3e88bf259c1d2896511ea07b454f876f0f5a117c4ad82f511ea07b42b98da308ba179c4b9895688bf164c4b3876b0ede1eb4337844f08fa255479f852908bd11f64b3876f0f5a) (ReplayFast.packedGroup 6 0x3cc3b686c11c8e270c01480f3019e28140ee8343136619b450182e18cf20b82067c029088e033c20989d31f220c3c1678882882727f44f58eb51ca60ae44e18abd1365033e4fe8a03088e00a409b89eb01e611fc3b787770d761c946d989d30cee0c3c20989b30f2a033c13589f90bf210a43764413857a168a067c413026636d448d80ce888f16b44d985a1005227f415fca03057a045c4928ad313d507860148a05088e274c333890503c2270c18a85e71c8e1ecc19a861a837721bc435852f03750aee4d988f3138506ee18089c28047274c409890500462a844d982b9057624e4501817f8b061aca011c86d039a073c0bf817b13f20afc49c8de11c3e103c4228a0313d60aec0dd89b306aa008a15fc2bf0572280c81689b28b83160c31745a5865e09b22cfc26b1331165e3cf8edf04a9093e12781bf0dfd125608485ec88c30c8c6b543ef935e38cc23043ed892a18aa132c25b04c90a8e2f183ee81871cdc06142078086081a087c015021d006e00d83ec804f009c15143f78a761b7a04ac3f70129163618a82df0525157e6108ead1865140e135822884a7029412944fd8d5a3992129cbfb1f1a134c3b58dd104a608b2228c5290d521abc6e887a104ae084c228432b86563a0c44944cb8d3a0054385419183221edc5a8803117510fbe4428ba900722f7a185c4b90c690bb6235877884bb26c42e989fe8343039c63240d780363884041819d03420bb4017830b04ba035a0a7cf2f029d0cf62de8a8c859f121433b800704d613ac27183ef00c6146c374420384d6080c26584fc84071474187822b0cee121410185030a360cf416787648a07018c1bf82d6859f188416744e1838e07546c0855e899b13842f841b198a613347bd81b119c513361cb88b088d716342f0856b0cc2117452241b1871a0e640d843cf8e7218042fe801c82db21cc0b683ce833f067c0d181d880830e341ba403f808625ea019c041007e00ca21dc93911d6249c5fd8936835721240d5442792d611921e9c26d04560d12191c43b0b2e27a2190caf51d560312174c08300fe173a16ec8db1b42176a0e8c6450d3906660e8819917ed0b3e3128246840b102c38a41d19ef62f6a0d6c1f3035906661b68bfc832300f401b8043167504960f581e51259022608c8aa2804b0094044851b0b061474003888909c20c4c4144089804a160c7d34025804a1ebc1898d69011204bc2e0809b1b02279c15b40899d72167c0cc40258f5e24a200bc0251e0e0224136850304863c2426681250a3e2bcc25680b7067e005c0c8820503a208b2102ca4106661ce40fa80628323191419882ee802f3c1c00b826d0a06090c16e81910cf200020c8c33303ea386a092cf07011209b428182430cee0b3c3af40258a060e5c102826b04b6097c17480b70a3e08b427584e3032215d4190802500c6189c3d5832310fe11ac45840258a060ba405b851f040a096c116819106420da41c7826b072e143c0ad85a5004a37844bb887f084e0f4a012c2e904b608b41b48205024a056c12f802510890ba612d8e26859f0b742fd862f0bf612b42ad82e9059e156c16b822c80af2ca402b458793fa39f44e943a387461854116447580b21b3a11ac4f30469052e0a588fe88e3244447f814b1219108e36c84710d15081e01a8e9e836b2d0c5c58b55172e039c5c941b198a633dc67d8bbb01ce33ba061c3130b0e030a067c93f1b55030e78680c3051206c2061c39905120e44211809d0136023c820826d1e963ae42c182070ad22c842e8891b127e139445884d311da030c067846b08ea3e240da8948884709b4427855b040e0a243a5853508451cde31286290e6e0ec413647378c4218942cf8247095a160421e459f872e18a400d87f90b06167c256851b0cb210443d789291161167e3148b20887b092c21e859e8a6f04241898e18889f113c29b447d889e11f236fc44f0dbd09a622782688e5f113c3e84727889e21e2384c44f1b491bae227900a8d9b113c59846cb889e3cfa348c44f1d85195e22786cc8387113c0e14643889e1a422fbc44f0d9517ce22786428b87113c3dc456d889e1e0222ec44f0ef90f5649483d4863f0c4c14b429585da15b20c5c6750315063e40e85f7063e30b20a5c66b11d607a408b82bd031e052c3b78461052a244c22e802915a6241a22ec677062207cc6dd890b086a241a14ac5930dd5052e227818f0b260af408b866b03d21aec38387ad02961a1c2e180eb04de15a414a830f061a0c0413589130052240448788fd0f92179c3b98656831f0af408b81e912061c2448987270e5e1aec22e814b0052063c2f9472f92061c846d9445d857a045c35d87070f5a052c075831308b91c9e15e81170e4e39544b482f50ede03ac38387ad08b91c262c982bd03d21bae51a89068dd312a41bf848e8c7313cc11b445596120b2c7c1444f88aa113c4ee423b847618e423c46238942188a371c03d093a0d3212cc33d04b11b265b386bf9ef62d32359c40f08a506b60b9830303591a8e1cc83748a13142416546a1935a0ae4498469f932211aa349c49f1b9d19f6131826c87270e4c30a848f0b3e14322eace2b04b1173e29a826c8b9b3e1462045358a6a248a2e4c6eb1f89169e01680288aff3d1c2d344c19e8e13022afcf47106105467a3815084773d1c11d42659e8e0992214cf470851))) (q (ReplayFast.packedGroup 6 0x53c19d800702ba187c02f86a3011a08fc136414f881e1764023828b000e37ac08a84810c3e378417783630732053c3d4808c822b403414486b28113128c04441138226045434641c382ca070a20fc5930ad9104e6508198878b1e541e28efb1c0910162b98f1287e322f443243a98dc61e1459e43a79bb214fa194d04d13910b9e6ae8d6f17b2039c64642bf97a235246a780e718f10aee2c185d4856f19c44a389d48453098411442b5834e0542158c2b505622acc75c84788567131426184211ed509de2da85bb0b7a1c22126c0731dba1cf210dc457095a11520e5c47d0f41051e24c81cb08de15e2059cec5078a0a3a021c03706e6114a01bc0b304da0dcc1158369028e0dbc125803716fe2e5c5b08b551712010c24f86e0806f0dcc115836f006e30fc7bd8c9c806f08ac1b48373193e092c0d8814706de093401b8d9104362a142338c791f2e307a01bc6950da609dc02d8c6f006e01aa126c22b06d20dcc64f824b0362051c1b78289049a1b9c6c887310da609dc6378ffd191509de01a8fbf1d1a34ea126c219150a0a6c665423b8a52139a091c929036102ce12680b3000e13ac1b48373095208ea059c14706d20dcc059830f1c0e071c75c84048167134c2b480b309d609ac091424d86e606c427580b30ad2134c13b8123804610ec091824d13fe27c4334879a84ef008c27580b30ad2134c135835710c2230c71f8f891459093629485f4824723f44cf8f89134502ce1b7824d06e613ac6f084a90166042415987b081671d9c13b8581049a042c08183731146001c062822b04da02cc09188b9005d09de126828b0952093427583731bc2042413b82b38b123d7c2ab842f03ad09de12684eb04ee08ac0a3813716ea326c68e844b18c509de1b98de1021212a42c48af505ed09361b9815a83df07ac0f7890c84773d7c11d41e78f3236520b6c16d033107860198bde83bb253c208418186e606c200fc01f00b200540c083c882f3151c3cf400d93d2241c011800d02f200a4170859f0cde24c418e80a513ca216442a8f8d147205944dd83010d5905e6483800d13d2008c44a8303062219bc49881e50b6209ac1708999063a14a4052889917f63e3424989ef137627943b587710bce374422e8d8b0f3e166c2a380c0801b008c006844d0f5e05e448389ef137627a42f381ed04d626642949065054e26b418d840d0f9a27943b5859b08b90036014800d0ece27ba006c0230cf207d4246826b1332003417389ba801b14a4153866302ca179c2a289e903c626b448389e5014a00320e8c593057a25fa0ddca710879052e0a5891082eb14cc45f881e82af07d447b414789c613ac0038f830a360f5a099c5b7096e3aba094c10902ad047e0608d8b0cad046635089ca81ff26ac42089e08023004411c40cf960e3efc79d8c18815705942f3872e8113127c6bb405588121762012c40b0789008e08f8939019e27cc4fe80230b22009450289eb0b7e079c2b9858f0ede274c4d9875706863ca404489c3074e27e4268802903a23852012c9eb13fa008c2d8811f1272033c4f9886d03ce10444e98677061e009438285f900520afc3178631083e26cc2c082d70ff20a241594025823e24e401180cf13e6079c4e985b1082227f44fc87bd075210d44e18d611f021522011ca03004619e402a8a05004a270c18285fb0b81009602a8a051406009401480230cf2033c4f9811f127227f408c816502520c3c2c180ff13d618dc05541299406009401481650632015450280230cf2033c4f9811f127227f408c830f0b06243c07f87bf014e277a07fc439015718bc2fc89f880ab280c01280290046047c49c89fd0cca1f24222876b0eda1c4c36087a500aa059417d85e70f66134442f8ea7049a1f1c2a585790e06370a02ac0cf13e61f243b787570cca270c18083431366243c18d837b074e09ac06789f3023e24e408c89a1014a297c4fc88d91fed009627d8023823e24e44fe89d30046161c07f82f5004a0ae450289b305f201544e1402393fa00a4011844313d5008e4e980cf13e638f401180aa823f047c01481090252161c17a8e188253047c014830d023e00a42468a0313fa04244f580cf13e606b481789c302ea1ef44fc411f823e28144f58767019e27cc4fe818313a6161c0118eb4823f243c0ef8137019e27cc437886b13fa1f243b787710eae362c0998a03025206fc08e811f1e06030404980910d0104ce3e487770e4a1e4c4e9890f03761232094c0cf13e627ac4fe85b313f216442b983f109a20e9c79889c2819f27f409989eb025200a4221814703ba274c0678a031cd239444d98b1b1385033e0678939081a09da0eec133019e1d9c49c4147888604cc06789390b5a16844d98a031cd21d9c4e94133940a04a401480cf1272102c3e487770e4a1e4c6e589d28253033c49c81090252383a067c9fd03ba280c53a876b1ba2051c4e9890f03d2033c3d78a0503c227ac2c78a351366162c3208133056e2644109841283c327f40ee8a0314ea1dac6e882bd136626444d089df0a8638720eec4eb0b4227f423486450cea19e450289d30b0e03fc17a82f905720aea067c029019e28140ee89d303c226cc15c832913d507860678a05005207744e987930e3e1e9438e87130e461b144f58abd03c1104e3cf89a083bb27f44f58029019e281422281dd0b7e) (q (ReplayFast.packedGroup 6 0xf5a016c30f059e09643b38063040610d2013c50f117e2aec4f1401fa0863c0a003c02d100a009c0168007078202dc00f8411001a04d410d839707b904d601680b70436007c20884c10e72009c27d84e7002a00b4260802704d606da00fc02d000e009c05b821b081e000418681d70602204419881f5026e0c9c1c783970736005c1b983f9032222ec09a847f02aa040c135822d003e0d3430a41358216012205bc02d004e06ac2538501118e0e6c05b815b0216055a05bc397004e001c1e0802d026a06ac2758063061a02da0d5c135000e0f042ec8027005a001c1cb887f03560c348328062835717640eb8548826b00b47b58027006e12b42c48c95045a09ac1cb896c816f075c0254027804e09b2025c87f01c1009e01385b1005a001c4028f6b037613ac1e0804b04c2096c1d680b7113e155c10d838f072e0e6c0c8813503ae05c426f413582563dec64783cb0c463242095cc711a7e2a3469140b7804e012c1d6802d100a001c27583c11ed6155c10d829705ea0e5c05ac3dd0fdd012e013804b1c4e114a025c02d100a009c0dd8f6b095a115c2d582cb118e0ffc1a281cf039202d40168007072e0e6c0d58566804f00b433d8027100a3dac01b84ad087a231c22c85af03663c2a013c02d0cf620147b58017004e012c32785af025604d2025c4591c4e02da013c02d002e0e6c1c78f6b100a19ec003822b13ce0eb433e82610aae16bc00083bd048e009c30382e505be012c14941359ed6201411684a715e614ac22c83d311ba176c2d781cf00c60d4c17980d5813a0e82025c153098604d2016c02d0b020b5c21a402d8a3a146c06a852d005a1214025800700020e5c0ad900110fe237c0d840d5805a146c28e804b00c6146c28e802d0096001c2c083c108220e3c1cb839b002e046c14480d48097160c26684aa805b008c17a830f062600b412c80070a1e00a42d382b700961e8c74185270e46276c83989dc8097143c19489d0805b0c4c18782f509a600b4011851b0a3a0c3c13682b308ce2b74269831306120bd4287853f074e1e843b98a9f12ea287c50d8a29141e24640538121038500b6287802d0bba0e0a003c007009607141c78f6b100a10ac3228651079e018c000855503ed0716003804b1ed6201422b84970855012e28d838f1cd60d640e281cf1c0e173c1eb85f100c600046f040078a1e0e3c02586290a36147473583591fde0c3c2bf81cd039e09b400385350f56148433e8e271bc20d5c1cf81b080970e6c1c7804b092a0e14745851f0b560f3c20880b6809720141c7804b09fe0312025c38f0c760c54197826b1ed620141cb8587095a02dc713836708560f3c208813710d23834085842d0096162c1e588ef020e3dec23b8f371a51162e287838b0045161e402838f0b0d13fe27f842a8b0f3d84215457f89d612aa070c0e1190d0a8650089c1126e198c1504575801a272a0fbcde1016e10ca0dbc1b70745068e31286270cea00020a9c153065e068c0fb43db87b6339a1a6c29905821c4438787310db20d341068c708acf075c3d84557872e37c22a4c54513d9151e3f98bba8a8b33dc5898d6a8a87250c826892f13c20af44d5438b920e27a41c589d888fb068462e43358b4211f208bca750ede1eb4383866b057a045c3438649066a3cca28cc5570c06119a103c15b00be0dd20f0c6530331053e18e80a50bed00fe01f820703c1001e003814e82af001c0ab43d7800e0f5a265c007099506ae00381aa879f001c1e74321800e0c821c9c0070725096600382588317001c0c544e7800e16e226fc0071091004e0038012818b001c06244c5800e15fa0bbc00702ed130e00388448957001c44444a9800e1f9a1fec00707f910c6003843081c7001c071442d800e10b2168c00705a1128e0038658877f001c1df449b800e1f8a219c0070865106e003841a8677001c19d401d800e007224cc0070d79125e0038fc6891f001c339447f800e187223ec00715a111ce00385d088df001c2ba4131800e04c2017c007005d119e003848e831b30c45eb818d1ad91156181864d0381070e18c81c28853247c5b88429072e2dda214c91f16e20e345b98455167e2dd40738b4e807b1e3c394803d092e0cdc0ff88c50936135421444558732247c5b8444d866e35e43714249849229d2225c4990926319a223cc571ef6339a0fcc58303f110ee2208998881b10346e54435806e08b21bec37d052d10a629c82ec8843110c35b42ed8a220bb21edcf7318ad06861b68c6080eb00ec15781a11a1a346c1ec8074870725d447d898d03d60e9a0d0c1a1072e347a0d0c3991a362f0c1c681a11a2500ee1ed803b072e0e0c68643db87060e64686438981e626621c1cf7b18c901d67b98c6480772f0c0758c651a3e00ec1c68f7b1a1900ee73186d71b7a1b6c35286d30e6a127c01d8d1301ce01d42788feb1ece3f946e385190706077c0b38527032a1b0c6ca40d7808a035a1c3c6cb0ed50dc64e889d514f6272a11fc25b1ef905762f38370829f087c44b4005831a0f6c0028762822b3efc1048b0700762f2a02fc04700be054c0fa800702060dbc1cc838d045a0eb4136802f09ca023202fd00d081e017c08a8dc908e6010208ac05f008e103c08a80070956137c4518dc90c3e0e1c1c483810b3a007419d85670bad017e2758047081e001c2ec828b091a) (ReplayFast.packedGroup 6 0x1fa20dec0a5208906ee38b84d10cb615bc379416b9ee20a320b4cddd196d031e05c86430272031c20b40a181421a1203ec1bd02d205ac00f807d208903b60b28663088a03b20d3c4371f19000e1b68e270426279c00180eb02aa067649481ce8007389c136825b0496279c1b9800100060aec49440038002324c30486c904ce214c3c280030eb5065e33d841482e70c1406a41579fee022c7f8413195b606ea082c04f07e5038e340804f00a63b4a06fc36d0739027e1738d7280b3016406f408d811a130a04ec26d0602099204dc4f71be100be04e809b005d01fe28684b308cd017633c8aab0565016602c8228809701740a88045013e0384145857d00fe1d540fa8349061e038c322865107760e64252804a81c701740a88045013e0214070828b0afa01fc3aa81f506920c3c05788db073210c40eb83c300950386022805d013e021403f81510eaa02bc2be81f5090a0d2419980b30c8a038c0eb83990f610176022800f03e60c3444a83b1021206740828e070c8e191413580e103aa01fc239801308ea10d445980f10732120c243847b0aca0a0c21984a908220172070c19d021201140ec809b02621044059842f0732017619187b0801f0c04007826b02e6070432282f109ea12040f9834300ba389c007817303821914178826b011611540cb815705123a2c1cc8ae910fe0c8c0704157801e09ac0b981c10c8a0bc427a8895032e11e414b400f801e3b9c710808105e2191419981f50af9003e0d3848d01aa0a5c135800d001e3fdc1cc81d70052055c079861917cd069e14b826b006e08b40cb8297068620941224197860a17ec00086ec82af023c493893711d60294011852903da414400086a91b1617ac6e88771127a095479587c9045e24d41a08028829b0c3c06a40f1834e0a3a076c0f101da0a7a07ecdeb006e361a07dce650eda1e94360876b0e2607b433785e7032e3cf472387170f660bec3e38de90126032c39e82730de21bbc35a879701f615e407e8a8e81e339943b686c103da055c0788e4681fb164c18d8e650eda1e943b787ad0e0e1aec3b5866f057a1a1c0a68abf03a22a2c2a580cb00ce135c7f386e70dca1ad43cb870101fa15ec13c83f71e790ba606a831100510b9626a85251ea10b5e6458f7b1a750b3e2b483e4856714f40dc42a38636166c3c542a191820f7213ac7dd0c59000e627800319d1099e399872d0dba36f41338fc51a063e1462c42678b9a32b2130c7491cfd09662948530849b0784617423b98fa31ac3718baa84733dfc11640c381860a3210dc1090fbd073e1ab8a1510ad073612b879f10e905d67cc869703ca2a347f18f4f1f5e029c2c88d930d5602fa041c26d0106026c174831509360b7c140843d039905c62c081ce82b3099c2848158822705d412b40738cde13643b8879d1b161dac3898dd10eee059c21c81ed063a14a4052814f04ae377c828802b1e82401402784bb00e6024c249811302e1080e293823a840331d46648a3b1a6507de05281e50e4d073e23781cd8a1a119a0e4c49d06a1071623e8c5f17360aba051c0a3018106de489890105f2240a0d5c37f1ff5068e0a8809b09bd067e1448ab3145d03767628f4301ba0efc1af8eed0669062e2d3906506ad058e35f8b6702c60e5c5b74163969a1afc5b3816307322cf20b1c6bf16ce2db4073838d16d101f601880650d0901e629480a5063a07b454f904511322fec00f876b0eee01940338dd11bbe1e7c2798073022601e40b1807c82271bac3218fdd02261b9a0b1c0a502c505d6028817082c705940b1859682e313cc039803100d61a0434a86991b3e1de422f8275047105be26a844c82bb2cdc54f86410b89055e2228e650eda1e94360876b0e261ddc33283191e7a1ecc0b281970bce1c5c048861b0a9608040a78643014609320aac001026b160c0c5412d8422173a094c13d0f7d048e33583ee81d30bec0ae40d58002220a05bc40b1b95018e09b8174805b00b43194055872a0e8a013c49f1cc6108c743401987320e5c1c68bd5191235c46b580e71ab5005e3a383e8800f0c6c20f400180020dcc00c40018032005c01680070a1e102420580230052129410d800100420bd41cb838b00aa1f6c2a78543157a0d7415085bd209a009a02ac0170052008401180070a1e0a1445d8db50a8500860f181df121900661cb802d002e12943d84017805a005c18381730b5212b414b810900c6005c016830702e616a425384ad09f61ce413684e51d45005e00b826d061a13ec016880510722c840314017802e001c1c78397073602dc01084ad094e015403180d5061a0ff4108819f132208b41108171052604d40178f5d00321a7a010c0070736008405bc40b0251008600b858b049602dc1cd8397071e00b4003802107ba21fc247810d08120ff40cf806280430e6c1cb838f100a086c2c4840301aa0ff200cc019004204b4082816f01d2006c14383dc816f00b428f84ed1ed6001c1df839b072e20140c18e1712360a8c149821b0f823dec5e38237196900b60918007005a17ec28d851d0bca128c13680b70849048e28d80070a3a128c016826d016e048c33a86270346018c6f38e2915ae0a3a091c51b0a3a001c20d802d0cfa376c091413585ea1f6c34441239c4e048c1b4822c8247001c28d851d005a17942518b25024502de3128621083a)))) (q (q (ReplayFast.packedGroup 6 0x306419e8c0e800b06240a18d251a5200142de812a81872e840c48bc4804f00fc066815f041a1b5434186d90f2e1b4c0fd8367018633a46758bb719ba0f6c013814706723ebc25c856b0a2d030e36c87970db61a6c0618c1901a7062469240cd82c62e1c5c1833d06ce2de2063cb41170a1cf45b140c389ba02de0cd81e1028d02b65a38b87058a2e0204fc5bd013d02460f28090814708f42bb40a19122222c69b40998626030c18f409388e2250c0de802281230c74052811e8117350c0b48bca810b2efc6ee8cae810716dc3654045809601147ff8755010a020a03ec26b005901ce486876713a203544ff8023042601cc13689e7136223941ef87210e0e0a94154826f0222096c48b8e391b7101ce109890d0ece27440f580d513fe008c000832b0e421c1c13689e704b6092c4d888e519520aa466c8c4d1bba06fc3e14071921a240c72589068073003c1364031920624343868eb5120d00ae0f78489140227fc4d889e90ae61322007c0070ece001c016802311d619dc00089370ff61ffc007893b05d207e40398934801f23ac01189370ffe1fec01587af1e2d001e016800711d6008c0078937127a1fec3ff893b006200ae294905d00e21062007c02d000e0b8401c82f50b62008c4758933126e24f43fd87ff057a003c01483031256179c0158031888224c2015c66f0a5241740158e651c5e144c3b587731ba2073c0bc400f8cde029418e84450f9200c4015800f1da100e633c8023005a23ac052831d06660ec40ed8029126e24f43fd87ff0cde111427e8463006200ac7688245001f1dac0b280930122031c14f400780fa008c003800f1402022c01c8028811704240d6403993fe02dc4f885910cc600b429480b713e200b418e830113d2055c3c589f6801f001c016800f007100c629480a520ba00ac20c8e650a2200c43b58dd104ae09540288df314e601aa007c2c7005a003c05281ed1f1a007c0d3904511321dac2798df30062374437882570d363eda007c00f016e0c0448389090352055c01485b3121500e61638913014a07b45fd801f034e226424984f30b9237ca003c02d0a5202dc18e80070cde00e44e389f510ee281c43d89130b2202940f68f8d003e069c822876b046200c422e80e305aa04743214039805a001c3378529016e0c7401c883f137a210c48089c51f1a02940f6801f0b221dac44c845d0c1a01c201cc02d007200a408489171c3e142c10d40398cde059417d844503c60c743e48e6d0ed61db43bb87130d821ecc753819501d6032c01c880d0222190c0a780ad0fca0332003c529016e001c0938917005212944f48a0113fe27044f885730cc61eea003c0b71382280448689b1014a179c3318529063a27fc431886713e222dc003844f0eb21c6c3a486f704ae377c4f48217042a08cc2b986cd0b320dec1188ee309ae0eac3a0810080e302942948e65200a00ac3b5849309aa374438981131bbd00b61368071005901f627582a7081e08e4103402d811609b44cf802d00fa225401482e11332055c4cd85b3133900b6045826d005a05cc4d2402d933e00b404c4071860201c204cc1291415022e1368071932e01c404c892701161034153899b132a267c01182bb134a20dc47e80a109f600a2050c5e70cca166c090831910be11143e4851301f61dac0dd845d097a3b4a045c0710132022c4cf40998ece249a038c99f025201c40a689a480e301c44cf84fb00f901c601489970046267c17d8837106603b447e40658142028c060806500ce04f42fb807101321a1435380d30e660f841f184a10f09028e0df80b9029102860a180ef01ea030405e80a3014104a64d1802d04d9048e22181ed063205941078e410122024c063402d805a022e03e89a4805b1d9c49388fd005a1ebc18787670cd600a401182830686265c18c816513323e343b686c10886064c12780b9025100b618787af0ece00a40d88283145e00b41c48198805b0a24016407d91fa268c136808b00fa0c34590407d8116249c01181ed0cca000453a876f0ee21eb43ce82e502ba06c412484d709aa0194033883300fa3c8c2a086410a460db41b38d9319d20704676407d85ca0c341418343132e179c18c81f30666191c0978833106e07b4011824900ce057426a84d714ea1dac38981830a220acc30b853905da01f430981230da6266c1058db504de09f416d802f046e2e9a172c02314ea1dac186866505660b9430982831f120d0c29c85b70d96265a172ca750ee21e743b687a50cca14fc2a085bd0c7e10ec2b142b3861a07b41418343132e179c6d18998811700a413682b3134611140f68665004620dc73282e50ed61db43b987130f4a0b9c4cb8301068626542c989990ae638d404583f10a72183c003408b804610144ce8ff7011602dc7f842e7888a19942f382fb0cb61c5c42f87b30c3615c443842b385660b9c49388371066265c17d80ec85cf2234447852f14110ace180834305650a0e1418926857b07b40f488ea857723f40f6899e857326dc49e8a01022e281a159c92713460a0e08b899484e709cc4264279875e272a139c3b30572269a0cfc19f0059091649582fb127908a665c8f7b1889074e64984471ef6074c66e41f598e20ee463d41d98d4215d20b5c16b052d07564ff81ed122107464f38928839f0c6c2cd856c83831da4080867f0ade) (q (ReplayFast.packedGroup 6 0x1cec044c367196101761b984e5049600d410486d50d061b6c34d86d30cfe367c2b48ce7005605d41b38cdc80230db4002829306e600d421a82090db61a6c3698d9f0332306409980230a7614e4008826d0cfa017412584e504460b2c19d8bf30a0e1dd46084011954e00145fa849f006a0a4c21a82090db61a6c36986fd1b3e084c146826b060200b4132801d17e61bdc7e685f305a600442a8405d93ce0d9c4da8f99181d013e1c681b4805732ac39e8ce8804306d475682bf1aa1007e1ab84710037008c00f802b1351001600283990035007e011802b06e2275a00dc01b0512007c027811a803700141b7822d009e0a5c02380970352006c2ec802104d601260e881b0804317640d48183052e08b4016826d064e00041d880890c8e06c410580210db20a6411282950e1e0b0c03780488037013c04b8297000a011c1b7822d00ba09b41d684e5071a006a02ec1a9000a0a5c023836f09c2036c1d8848b067e017420883650c8e100204bc04f052e00141b7822d06fa007c06684e504420e340464077814a02a404b404f800a0e5c002836f050e0a14044820b0db21c3c00f81b102b60dbc2ec822d03a20c9c135804f05320084016404f85820b0c126814311590086011894304a611c200fc36d0009007629481cc800f08ac01b880311ba007416e8006803b0a04051801c800f37e4000839c800b00141158021006e092c1b9800102be082c3698d911ef60da41fd4005804208b410f8263044213941358005000e192c00f8289009e130c43f822d01b6008410f8211000a0f240bd81b900021acc319867a809f08b410f804f079a0d5c0008317004624a446585b101aa2a7c469876b08820d9c0838077006a23ba03bca8d026635541fb8d52809f17641ea401f80421394002822d043e001c325826b049601dc0ad900d081600040b68c93026e033c3698d9f062e008c38688e503da2a7c3b787710eee1d5c6c580a1015a1a3c026804f003e17dc0478187035200a2056c0bd011e3dec06340a1819e1b6c34d803f08520abc03a878d1c7a1a3c7cc8133020a273203bc297045a087c131822304d601dc7bd80a080ef05b4017c3570ad2008c4108929119603542c2840905963e3446985df093214643bb84411de61c941398278800f0084116822109ca09ac002800701d60a241fc820b0db21e5c7b9802f00ee042c0848f3509220bf203bc22d1ee60fe410586d90f2e087c109811902c633ac67381470b620672017c42900ea34442578146800f00841168023043e088c272826b0496001414b855b000e00bc80689e9120e272c46f8488805f24c47b980cf0da6367c01783a500ee1dd424b8cde80ef324c7b980cf0db61ad43698d9f007e0c5c01783a502c606646748ddd0e7604e409f80c9001201dc3488790805f07644da402180420014017828904da02b405740b5804611c405b81b0815f00043d78895021200b4011847104a6250c2ca8a00815b00bc002826d01c200841d8864703e6043409781ae80931b442a3402f804209b40f981ad000a02b40108005052e10d413e8225005e012419640ada05205aa021cc1901a62e0a010c021015e02b4144800504da0004066804309a600b413780b5064a030c117804309a6008c23885291bbe37443cc8d950571030e7fb8023005211c40eb8529200a26c44ff893713ee059c0fb40b58086134c016826f1166120c23d80d1001e008c0148471057209644d889ff0aba07da02ac22b1c4d0086056822d1efe0dd411680290042008c10980ad015e03ac01680cd004e0154238825304b9015613680cd015e0a2439c8aab0cf2005402a40ad816a08ac01b802d000a411c13f80c304da000407180ad01db381c1e38a2a81c721741e288b48187010c06681dc816b02bc1448005016a09b41168227000212cc068802d208e02b451040b587f208b41138299015e00b4002904704fe082c36d86d90e621c3c1368327000212cc06880ad085201d406183f50e9a02d2068c6770b95030e06182c31ef612ba05ac075016a10a2061c42900ea229c3bf8cd2816b12bc7568d06815f001414b803704da0c9c0148023019e1b6438c80b5086a3dfc016826f019a009c06180af0c12160c17f847102ca094c4d881f713fd033609b80388187001419380290046033c36c8719004e02bc05682c705fe129406186c704a627a44d8880713fd030e2d8800d01e6157c5a440b784a6250a05ac27b000a0a5c01b855b086a0ab41368001076a0a5c21a8029005a089c01380af015a19dc4a084c4815f0abc41e80f31ee502b6011807f947e094c3c34027804623ac1298936800f10a4157807509ba22a2002c285050e001c002808f05ea01fc7bd802680ff01fc135800e80ff056c4758023115624b2013ceeb16fd001e002839b1ef60dcc0af803f041a1b6c34d8005011e08b41098023004e01fc198826b061a0c3c01680af0a52073426386f90ee61abc00380630162109c05f890c80ff08b400289e70cfa09b42728223015a0a0416f839100fd02b617a8f5d0169009e0b18b85015a2e0a002cf7b000200fc0af820d0db61ad434d800516fe3bac068806b016e08ac01340b797e21bd45f740279dd6057c01f820d0db61a6c03586d90f2e1ad469c818f0dea02da002c373007e03340af820d0db61a6c01383670fb600fc06180050336) (ReplayFast.packedGroup 6 0x45c0fe8ed513a1004e002807508960712004cc61000b00141cd8012800b002400b8f7b170a3dec0048b7f06ce127c10586d50d061b5c6de86d30e6a19fc6cf8f7b001200141b98b83086a084c009816303f62de41c883391f5e12e45bd8b810a7613e427880d90b6e1de430b860d04a210a441a877500322d8a002c013000a0a3c15a8292802f0e64009c00100260dbc3db822b006e057c10686d31b223dec1b4800902c600145af8b6500da2de2009c001045a008408a86d31b3e005c2678061001200147bd801309ee0d82010c363002f005c01081150db61cc4224800916fd008600b8009009d006611684e50139005e00b822d06da045436d86a50da6367c3db82130012058c0118f7b170a29dc5a08b791706004c19e81330a7214ec0168b8700ee0a2c12b84290dee02b42f9401786da0014146822d022a1b5434186db0d361b4c6cf8c930012058c7bd8043170a2d045bc8faf0a76004c016826d01620c04186800f04ca11441d2806301822a4a009c24b04b6031a008c38708c900260008011001200d400280130732005c01b828f02be0ad410686db0e62112469d401780260e640088009006a005c16b822d00c2324c00282b5051e343c2ac80d71ef608a466482c90401005e01a80130732324c10686d50d061b6c34d86d30cfe023c0088f7b19d2350c69386971f5e3e647f18a8d028a149c05383d08027005c009801105ad004e1b3801706e6004401a81fb192608347bd86d30db61b546748b0b179a349c6a1867f0d361a0c029869700263eba00bc00906da005c14584b106c60dbc0048047002201040108d70802f0db40048005009a0a3a009cf991fc62a347a780bb017204cc09e852703962602008c02b0022002400984d3045600dc00b824b000a00d474686d31b223dec0284017800a0a3c17a8f7b006a3a3436d86a5005a09b40258301178e01dc051805f0046090c29484ed04aa1a4c6e881e680273dec00880351d1a1b4c39a8d9f00120014116802300ba092c272826b043e0c5c02a835500320a2c0228013072201bc0408d9b0e760bac3498caf196e32ac6598609015a14e40578fe1002e06da022cf7b0056004401a8e8d0da6367c36b849f000a0214046845f19690066008805d049613947bd8009006a001414784b3003203c41c880451b361824349401980563dec00880351d1a1b4c6cf80190e7a32d200ccf7b0031004e0098ee680bb08b40158011000a015403084cf01350156015801106e901460d88c9d00a2331a015c05500550146028829b043100ae004822d0056012c1d681a280570014015828f045a004401a8e8d0db61a6c3698d9f0dae127c7bd806b0496087c272826b0116021402e808d08be022401a8f991f462a32046cbb5046a2ec2035c005005608b413680cd00d613dc7bf8379082101ae008802b001209b4016831d045a008c29480351d1a1b6c34d8213003a1bdc37c8773000a0a3c2b480eb03a60334013814501523dec01a8e8d0dae127c002907f00d601d45e5845f196d01ae0118035015e2a7c27789c10bce1a4a015c009056a0a2c00880351d1a1b5434186d31b3e01ac12584e51ef6022c1b380a10e7a00ac65d83ed196101ae00482b505160bd41168011005a09b4180826500d63dec04f83670022084c01a8e8d0dae36f4369867f011902be29d81330be502b6277860f0d2502a6002888101bd028e1168cb509a6017a050cbcf176e2f2c1f68bc4813f017c65b408d873a0ddc07c808d1fc617fc658408d873a14541bb80f907d501ae1158f7b006a3a3436a86830b8e2f2c5e783ed06ce2f1202fc0351d1a1b6c3528077063a1b5c6de86d31b22367c24f8f551eae370c7e68a930bce05942948d950cc602ec3cc87091ba21c4c12b8f2d04d212fc77f4019893e2f3c5d88bc90c223f32008c009000a0dbc023836d002201ac14784b107320e3400c80d500be37ac06e84cb08c101ae1b68009009b0dbc1cc828b0bb208b4109804701d60e34026821f04421394135808d0339013613685a5061a003c09b810e80230db41b78009008e0014008828f06c60e64258838d004300642d8802080330014147801904d600b406684e1056202d200cc22d04da19f411184e502e2065a008c00906da0a2c17a803506de176401185390a7600440ea89ff151a3abc48889ed13c211b405386930d6e18443068dac80230dbc2a28399071a151c073809f19dd002e272802c8013002400582d70012002c3a98005006a082436d86b5073230c4667818d01ed002e0028293086a08ac0048011006a082436d849f0e6240740058d3906de0062005c00902b60044050803504121b6c23b88eb093e1a6c35a806b0046013400586f50a7614e40ef8937084224ba050c1430361025e21f833a802300240088005052610d41158c2e8023002401a82090db61cc43a68c15073230b45d180e7071a308a004c03504121b6c3988449001200d410486db0d360db460d8ce903120d9c6934009801200d47bc4009800a0a4c1b98035086a082436d869b04260a341b68011004600241358301005a099418e8529003a1bdc37d80970286003a04bc49f04121b4c37e800519ce330c655853b01963f342a885c3096e153427c844f05390026002829306e60db4008849f006a082436d869b0da6367c136824b09ca01740c48f970012))) (q (ReplayFast.packedGroup 6 0x8c01480f30016005e1298906801724342ae8090800f021402e81430089001600184fb0cf205542d8807d004600a4299822d004e001c005828b0512005458a83790a06056425a907f08d20394002807f01790016001822d1f82012c10980230a5200046498013000a00ec71f8786800b0644011800109b61e0c3c4867f0d361cc400e80050df23f8c034891d04a61572009c19100ba18d4036400b800613ec33c80a8800f000c27d802902aa003425280f30069000e000800306de004c00b813704e200dc115815f02b6042c081800709d2138c016800b00360a3c1e38e8f11be21fc56b80b11eb9006e0058001002e04dc001822b0026056c1b7803702be00b400380eb20ca0bd414283091c6e237c0118029056e23943868443101600840b289b88017000400b8137000608ac009815b06de00dc0af802d09c613a4003810320ca3784138867b00160a1418a8e370936025417188df012e106c282887e8017005c00990651bc2000c00482f70642025457a80c4800f005c0098003045609c400082a7000e04d4005400782b6042c832803706de001c147400ba0ca00a40d884a502b60bd414280a100e226c440589a88007006c00b801302b603ac0c590651bc200040018271045a002c0118029056e00ac61b8073004a0d1c05e8f351c46110c16780ba804b005c009822d0002000c01580730c12419401489e704e2002c00d818b06ea324c01280850112058c133874c804b237c22180248057005c009822d0cfa006c8328001000619ec01581ab017a02ec42d402b8026005c832822d094a279c00d818b06ea06c4012c35500460adc472870d1cce1dac3a283e901fd006e00b801302b641946f0800100061acc0bf80fd0512129417782f70085004e1b980170002000c09b8039045a002c4f383ad003614dc1b68017045a04dc01c800b003601cc00080ad0046103c15b840b005200c400980eb02160f242618491007a05840be88df08860ebc07f829f1ca2029c71186b11379004e00081371c3e0a3461b80250026026c79a401b802e102c2078b2100460adc2d380290062006c47288df1c621dbc3b687770eae1e94392802b135227544e689d7052203a44e78ff7137100ae0148e7d0f263f0c42d402190fa0a7c4e8401780560604000802b00d600841388003045a002c10989e700c213cc0d88075000201ac1b6819d002e0224019861707b20722015c021005e019c26981d106ae008c430802b1c7e0da4101804c80cf00840e8822c805f00840e88e26804300840d884eb010a058c2d8836d06ce214c46480890116019c185402189d609c405c80c3001602dc000800301aa234c0ec88cb0882008400084eb000607640968409005e0a5c059836d016902be1448ec5015e0064015821d00b502a600a80a880ab02240358c9302de0212016c163011223a402a4007800e00b2061c1310059003e125800e8073092c01c40c18496055a002c005047502f600281a08177001432a40b9836600b205bcf0b005902d600283ca81630b6401640af800a154a056c5e9005902a612584c68147092c30a40a1800a0d6a04fc00503090276002901e810f092c043409b800a2f8a04bc25f0059025611e802c811f092c120408d800a2f7a045c00518a102260028c4e810b001462b4081800a2d2a03bc00517d501d60028c4c80df00145f2406d800a2d42035c00518b101860028c4080bf00145a2405d800a2d6202dc005189101660028c4280ab001461d4051800a3232027c00516a501360028c78809300145f04047800a2d6a022c00517d1010e0028c62806b00145f3401f800a322a001c005008608b4011826d043e007c17a831302aa0c2400185a700520adc09b80310fde00d44728e7d08ca110c4ea89b91096211c3b5812316ad010e116826d043e007c0028cf505ea0c4c01481b1125223940ad88df0516110c32a8e3d13a900d61b6803c803f001417a822d003e00d4204826d13ce0eb4108867d09ca088c1b687ef00860a2c0a982d111c20e041e54043800a0bd43f7902108120a8416584990ac22f8a01ac005003e08b417a84530516403402d88eb04da008c496812509ca088c7418097125e0984391401f800a08b417a801f051600d413689e7042219f4272867b0356324c0218045034a02545f188a0808b001433d81ab050e0a2c18a88db0c0a075c45d8be7189631c44da80cb06960edc7044043800a19f4136867b0356092c4f3828b1672010c0c1849503a231646208639174d010e002828705160c54014860503ae19745ab89b506ce07d201ecc9306ce010a01ac01f051608b40ad8048803f08b401a8045060e09b44f383170cfa08fc111867b003e0a4c02c81f1034a07441b68b390079007e4f38109003d011601a822d04da279c18a83ad09ca19ec022839902a212cc149858d05020e441c94045806a09b433d822d0446139433e83ad062a279c1b6819109660114142849b02ee042c00fc1d1003d011618b83150526163401e8281048e08144944043800a058c62883b9189d00f60028413007901060028b590b7a2d7201ec00518ae31646208c5b174e0664627803d0c4500d6002822d0caa00d483281d1140e316462d861118a900d6002865513aa00a45038e9513fd00ae0028c3e804300146434019800a322200bc35700460adc42b87c510a6) (q (ReplayFast.packedGroup 5 0x2c004807d004614a4269801f00a2001c48689130c22015a003c0030002001401b822b00160024028801f036201f4011852909a60c7459b8a01000e182c13b89fe8017000c187867701da0c9413a400986e60012003c4eb000b000c002807d063a00040118529001e04dc003890d001224440a583430362240400181e9004619bc00c85b714ea00443b5891308ba0c3c2ef86ec8013000c011890d0cde003c29485d902aa13ec64a82e1001a15a4489802911fe242407982a3013e242c17a80c1147d001e001800900fa001c00740098006002c03e800f000a06c4001813712860d0c4e0802313fe19a4431886703ca01f40528529063a000400f8019013a16dc00981830f5e0c3450080090d96183c30b86b90d521d3c2e180bf00ca27a2009c003026e250c1a189c10052004c187800913d203cc0378b150512023c02d82c900b1004e001802913fe16f409b89430686008c3348787003604ec04f400b800601f40078137000a00042d885d901fa19e427d8c9505c2003401480f3036201bc00f8f15015e0054051400780463e343b58745034e07fc03c833907d22142002c00300fa001409b800e800b000c002807d0006001c025800b03e63854186810d0c8e10442458d81035e2ba41b584068017002c1168213004e008c2948063002e021409e80131c7e243200bc003000e002c025822d0426000400b806b06ce022c20883e71e9e124c1b6867f01121ca41d44017800600a4013813d002624342388911068616f448084d112260c3c70381c7033d004e001802700c600a4011852904a602943cf89430df20d0c0e189c08017000c003804b02c60174049836d06ce013c25c801300820a2451740078006009c011800700160db41b3803f002e026470a830d0cbe0a5c2b4801d0332022c09f8021121a244403d845a8043000403580230a520c7412980a510c628044ff84510a2211ac02a80be803b00040a281430c7a008200bc003004e018c014800b000e008c000801d0bde0f9c01080f3002e27a2010c03f00ee023429d8367009212e47a6845b0cfe029439484510dc602fa00ec03f0002324c014800b004e001c0118529063a0074035819901120d9c079833701160d3c25c80530e521cac7d2868304a63d2443182ed1401007601380630052008c0008143027a01dc046853b06ce0124029801b04a6299200dc003004614a418e890d140227fc4a180a50b6e0d0c05589c08017000c0138007045a008c294800102c6011c02f80930a7604ec0a08343001602640f9830d051a10a415580870102006c54f82530ed6244448080831225006e48689c1059a0242005c1630276) (ReplayFast.packedGroup 0 0x6000400280370456))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23501 : (runProg 6 (evenMask 217) (s23501,get4 s23501 0) p23501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 33] [30] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h68 h82 h84 h86 h88 h90 h92 h100 h102 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4060 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2237,(R Z7115 u92 92),Z2237,Z2237⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z225 65),Z4324,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1268 90),(R (R Z6012 u44 44) u68 68),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2530 113),(R (R Z7278 u44 44) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3319⟩,⟨⟨Z486,(R (R (R Z4787 u22 22) u72 72) u86 86),Z486,Z486⟩,⟨(R u90 Z1527 90),Z6540,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2732 113),(R (R Z7684 u92 92) u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3559⟩,⟨⟨Z669,(R (R Z5175 u106 106) u120 120),Z669,Z669⟩,⟨(R Z1894 u38 38),(R (R Z6844 u68 68) u110 110),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u90 Z2998 90),Z3774⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4140,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z949 84),(R Z5733 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2315,(R Z7141 u110 110),Z2315,Z2315⟩,Z3208⟩,⟨⟨(R u15 Z302 15),(R Z4456 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1355,Z6108,Z1355,Z1355⟩,⟨(R u49 Z2549 49),(R Z7391 u44 44),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3373⟩,⟨⟨(R u15 Z531 15),(R (R Z4905 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6624,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2806,(R Z7736 u44 44),Z2806,Z2806⟩,Z3616⟩,⟨⟨Z708,(R (R (R Z5324 u22 22) u86 86) u120 120),Z708,Z708⟩,⟨Z1990,Z6891,Z1990,Z1990⟩,(R u127 Z3050 127),Z3831⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4266 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u86 86),(R (R Z5843 u106 106) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2360,(R (R Z7190 u82 82) u92 92),Z2360,Z2360⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4640 u103 103) u120 120),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z6200 u82 82),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2610 49),(R Z7567 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3452⟩,⟨⟨Z577,(R Z4987 u112 112),Z577,Z577⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6721 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7765 u110 110),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3668⟩,⟨⟨(R u15 Z736 15),(R (R (R Z5359 u22 22) u86 86) u112 112),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z2130 u106 106),(R Z6987 u44 44),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R Z3092 u44 44),Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4296 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1161 88),(R Z5886 u82 82),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2477 u44 44),(R (R Z7243 u44 44) u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z447 65),(R Z4716 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1481,Z6292,Z1481,Z1481⟩,⟨(R u84 Z2682 84),(R Z7646 u92 92),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3500⟩,⟨⟨Z618,(R (R (R Z5084 u22 22) u86 86) u112 112),Z618,Z618⟩,⟨(R Z1817 u103 103),(R (R Z6774 u44 44) u68 68),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2955 113),(R (R Z7833 u44 44) u110 110),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3738⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5395 u22 22) u86 86) u103 103),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2158 u44 44),(R Z7044 u82 82),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R u63 Z3125 63),(R Z3980 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4096 u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5451 u120 120),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u100 Z2276 100),(R Z7123 u44 44),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3177⟩,⟨⟨(R u65 Z237 65),Z4352,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1324 90),Z6032,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2535 113),(R (R Z7284 u44 44) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3323⟩,⟨⟨(R u90 Z497 90),(R (R (R Z4793 u22 22) u72 72) u86 86),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u90 Z1533 90),Z6560,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2744 113),Z7691,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3578⟩,⟨⟨Z686,Z5185,Z686,Z686⟩,⟨(R u102 Z1907 102),(R (R Z6851 u44 44) u68 68),(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R Z3012 u106 106),Z3799⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4168,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,(R Z5739 u112 112),Z969,Z969⟩,⟨Z2340,(R Z7159 u110 110),Z2340,Z2340⟩,Z3221⟩,⟨⟨(R u15 Z314 15),(R Z4484 u103 103),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1366,Z6132,Z1366,Z1366⟩,⟨(R u113 Z2569 113),(R Z7423 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3392⟩,⟨⟨(R u79 Z545 79),(R (R Z4939 u22 22) u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1629,Z6668,Z1629,Z1629⟩,⟨(R u63 Z2815 63),Z7740,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3632⟩,⟨⟨Z718,(R (R Z5341 u22 22) u86 86),Z718,Z718⟩,⟨Z2084,(R Z6907 u82 82),Z2084,Z2084⟩,(R u127 Z3061 127),Z3854⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4270 u22 22) u86 86),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1075,(R (R Z5848 u106 106) u112 112),Z1075,Z1075⟩,⟨(R Z2370 u38 38),(R (R Z7222 u44 44) u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u1 Z411 1),(R Z4656 u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1452,(R (R Z6220 u82 82) u110 110),Z1452,Z1452⟩,⟨(R u113 Z2632 113),Z7595,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3460⟩,⟨⟨(R Z587 u44 44),(R Z5034 u103 103),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6744 u68 68) u110 110),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2920 49),(R Z7771 u44 44),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3686⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5365 u22 22) u86 86) u103 103),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2135,(R Z6997 u110 110),Z2135,Z2135⟩,Z3100,Z3882⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R Z4300 u22 22) u86 86) u112 112),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1181,Z5930,Z1181,Z1181⟩,⟨(R u49 Z2510 49),(R Z7247 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3269 63)⟩,⟨⟨Z455,(R Z4733 u72 72),Z455,Z455⟩,⟨Z1492,(R Z6336 u110 110),Z1492,Z1492⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z7650 u92 92),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,Z3506⟩,⟨⟨(R u15 Z630 15),Z5116,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R (R Z6821 u68 68) u92 92),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2965,Z7841,Z2965,Z2965⟩,Z3756⟩,⟨⟨(R u15 Z765 15),(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2203,(R Z7050 u82 82),Z2203,Z2203⟩,(R u63 Z3136 63),(R Z3992 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4108 u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z5605 u120 120),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R Z2291 u106 106) u112 112),Z7129,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,Z3194⟩,⟨⟨Z249,(R Z4360 u120 120),Z249,Z249⟩,⟨(R (R u90 Z1337 90) u92 92),Z6064,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2541,(R (R Z7289 u82 82) u110 110),Z2541,Z2541⟩,Z3327⟩,⟨⟨Z512,(R (R (R Z4797 u22 22) u72 72) u86 86),Z512,Z512⟩,⟨Z1542,Z6572,Z1542,Z1542⟩,⟨Z2755,Z7696,Z2755,Z2755⟩,Z3586⟩,⟨⟨Z691,(R Z5189 u112 112),Z691,Z691⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6873 u68 68),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u63 Z3024 63),Z3813⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4188,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1037,(R (R Z5817 u103 103) u106 106),Z1037,Z1037⟩,⟨(R Z2345 u110 110),(R Z7165 u44 44),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R Z3227 u110 110)⟩,⟨⟨(R u15 Z320 15),(R Z4500 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1388 u92 92),(R Z6152 u44 44),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2575 113),Z7444,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3399⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4945 u22 22) u86 86) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1647 88),(R Z6680 u44 44),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u63 Z2826 63),Z7756,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3639⟩,⟨⟨(R Z722 u110 110),(R (R (R Z5348 u22 22) u86 86) u112 112),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z2095,Z6936,Z2095,Z2095⟩,Z3071,Z3863⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4283 u22 22) u86 86) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1150 u24 24),(R Z5864 u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7229 u82 82) u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z423 1),Z4676,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1464,Z6244,Z1464,Z1464⟩,⟨Z2645,(R Z7629 u110 110),Z2645,Z2645⟩,Z3467⟩,⟨⟨Z595,(R (R Z5073 u22 22) u86 86),Z595,Z595⟩,⟨(R Z1737 u38 38),(R (R Z6754 u68 68) u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2930 49),(R Z7789 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3708⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2144,(R Z7004 u44 44),Z2144,Z2144⟩,Z3111,Z3886⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R (R Z4304 u22 22) u86 86) u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1247,(R (R Z5964 u68 68) u82 82),Z1247,Z1247⟩,⟨(R u49 Z2518 49),(R (R Z7253 u82 82) u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3273 63)⟩,⟨⟨Z470,(R (R Z4747 u72 72) u112 112),Z470,Z470⟩,⟨Z1497,Z6420,Z1497,Z1497⟩,⟨(R u49 Z2706 49),(R (R Z7673 u44 44) u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3524⟩,⟨⟨(R u79 Z646 79),(R Z5141 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1858 100),(R Z6829 u68 68),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2976,(R Z7846 u44 44),Z2976,Z2976⟩,Z3761⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5404 u22 22) u86 86) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2212 u44 44),(R Z7063 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3140 63),(R (R Z4024 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4126 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z938 u20 20),(R Z5650 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2302,Z7134,Z2302,Z2302⟩,Z3198⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4440 u103 103),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1341,(R Z6084 u44 44),Z1341,Z1341⟩,⟨(R u49 Z2545 49),(R Z7332 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3353⟩,⟨⟨(R u15 Z519 15),(R (R Z4855 u72 72) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6600,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7726 u44 44),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3602⟩,⟨⟨Z696,(R (R (R Z5320 u22 22) u86 86) u106 106),Z696,Z696⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z6877 u44 44) u68 68),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u63 Z3036 63),Z3826⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4256 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1048 u22 22),(R (R Z5824 u103 103) u112 112),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2352,Z7172,Z2352,Z2352⟩,(R u63 Z3233 63)⟩,⟨⟨Z354,(R (R Z4624 u103 103) u106 106),Z354,Z354⟩,⟨Z1400,(R Z6176 u82 82),Z1400,Z1400⟩,⟨(R u49 Z2597 49),Z7451,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3432⟩,⟨⟨Z567,(R (R (R Z4949 u22 22) u86 86) u120 120),Z567,Z567⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6713 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2860,(R Z7760 u44 44),Z2860,Z2860⟩,Z3649⟩,⟨⟨(R u15 Z728 15),(R (R Z5352 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2104,(R Z6976 u92 92),Z2104,Z2104⟩,Z3082,Z3869⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4287 u22 22) u86 86) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1155,(R (R Z5870 u112 112) u120 120),Z1155,Z1155⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7236 u82 82) u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z437 65),(R Z4696 u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1471,Z6264,Z1471,Z1471⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7641 u92 92),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3493⟩,⟨⟨(R Z614 u92 92),(R (R (R Z5080 u22 22) u86 86) u103 103),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1783,(R (R Z6761 u68 68) u82 82),Z1783,Z1783⟩,⟨(R u113 Z2946 113),Z7807,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3722⟩,⟨⟨(R u79 Z757 79),(R (R (R (R Z5390 u22 22) u86 86) u103 103) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2154,(R Z7030 u44 44),Z2154,Z2154⟩,(R Z3121 u92 92),Z3926⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4310 u22 22) u86 86),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1260 u26 26),(R Z5992 u68 68),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2526 113),(R (R Z7260 u44 44) u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z482 u26 26),(R Z4757 u72 72),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1504,(R Z6472 u92 92),Z1504,Z1504⟩,⟨(R u49 Z2719 49),(R (R Z7679 u44 44) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3542⟩,⟨⟨(R u79 Z657 79),(R Z5166 u103 103),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1885,(R Z6839 u68 68),Z1885,Z1885⟩,(R Z2989 u26 26),Z3765⟩,⟨⟨Z811,(R (R (R Z5409 u22 22) u86 86) u120 120),Z811,Z811⟩,⟨Z2219,(R Z7109 u92 92),Z2219,Z2219⟩,(R u127 Z3153 127),(R Z4048 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4072,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5415 u22 22) u86 86) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2238,(R Z7117 u92 92),Z2238,Z2238⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z226 65),(R Z4340 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1287,(R (R Z6016 u68 68) u110 110),Z1287,Z1287⟩,⟨(R u113 Z2531 113),(R (R Z7279 u82 82) u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3320⟩,⟨⟨(R u90 Z488 90),(R (R (R Z4788 u22 22) u72 72) u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1529,Z6548,Z1529,Z1529⟩,⟨(R u113 Z2733 113),(R Z7685 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3561⟩,⟨⟨Z671,(R Z5176 u106 106),Z671,Z671⟩,⟨(R Z1896 u38 38),(R Z6845 u68 68),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u90 Z3004 90),Z3793⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z950 84),(R (R Z5734 u106 106) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2317,(R Z7147 u44 44),Z2317,Z2317⟩,Z3212⟩,⟨⟨(R u15 Z305 15),(R Z4460 u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1356,Z6112,Z1356,Z1356⟩,⟨(R u49 Z2550 49),Z7413,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3375⟩,⟨⟨(R u79 Z539 79),Z4910,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6628,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2808 63),(R Z7737 u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3618⟩,⟨⟨Z709,(R (R Z5325 u22 22) u86 86),Z709,Z709⟩,⟨(R Z2001 u40 40),(R Z6896 u44 44),(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u127 Z3051 127),Z3832⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4267 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1071 u86 86),(R (R Z5844 u106 106) u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2361,(R (R Z7197 u44 44) u82 82),Z2361,Z2361⟩,(R u63 Z3247 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4648 u103 103),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z6204 u82 82),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2621 113),(R Z7568 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3455⟩,⟨⟨Z579,(R Z4988 u120 120),Z579,Z579⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6726 u44 44) u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7766,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3670⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5360 u22 22) u86 86) u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2131 u106 106),Z6989,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3094 u44 44),Z3879⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R (R Z4297 u22 22) u86 86) u112 112),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u88 Z1162 88),Z5914,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2478 u40 40),(R (R Z7244 u82 82) u110 110),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u65 Z449 65),(R Z4720 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1482,Z6312,Z1482,Z1482⟩,⟨(R u100 (R u84 Z2683 84) 100),(R (R Z7647 u44 44) u92 92),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,Z3501⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5085 u22 22) u86 86) u120 120),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z6783 u68 68),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u113 Z2956 113),(R Z7836 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3739⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5396 u22 22) u86 86) u103 103),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2159 u44 44),(R Z7047 u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R u63 Z3126 63),(R (R (R Z3986 u22 22) u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4098,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5504 u112 112),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u100 Z2277 100),(R Z7124 u110 110),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3182⟩,⟨⟨(R u65 Z239 65),(R Z4356 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1333 90),(R Z6036 u82 82),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2537 113),(R (R Z7285 u44 44) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3324⟩,⟨⟨(R u90 Z499 90),(R (R (R Z4794 u22 22) u72 72) u86 86),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1536,Z6561,Z1536,Z1536⟩,⟨(R u113 Z2745 113),(R Z7692 u44 44),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3581⟩,⟨⟨Z688,Z5186,Z688,Z688⟩,⟨(R Z1923 u103 103),(R (R Z6858 u44 44) u68 68),(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z3018,Z3808⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4172,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5747 u112 112) u120 120),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2342 u110 110),Z7162,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z3224 u110 110)⟩,⟨⟨(R u15 Z315 15),(R Z4488 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1381,Z6136,Z1381,Z1381⟩,⟨(R u113 Z2570 113),(R Z7424 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3394⟩,⟨⟨(R u79 Z550 79),(R (R Z4940 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1630 u24 24),Z6669,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2820 63),(R Z7743 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3633⟩,⟨⟨(R Z719 u110 110),(R (R (R Z5344 u22 22) u86 86) u103 103),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z2086,(R Z6908 u82 82),Z2086,Z2086⟩,(R u127 Z3062 127),Z3858⟩⟩,⟨⟨⟨Z88,(R (R Z4271 u22 22) u86 86),Z88,Z88⟩,⟨Z1129,(R (R Z5849 u106 106) u112 112),Z1129,Z1129⟩,⟨(R Z2373 u38 38),(R (R Z7223 u82 82) u110 110),(R Z2373 u38 38),(R Z2373 u38 38)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z4657 u106 106) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1454,(R Z6224 u82 82),Z1454,Z1454⟩,⟨(R u113 Z2633 113),(R Z7600 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3463⟩,⟨⟨(R Z588 u44 44),(R Z5040 u106 106),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z6749 u68 68) u82 82),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2921 49),(R Z7783 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3688⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2141,Z6998,Z2141,Z2141⟩,Z3105,Z3883⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R Z4301 u22 22) u86 86) u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5934 u44 44),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u49 Z2511 49),(R Z7248 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3270 63)⟩,⟨⟨Z459,(R (R (R Z4735 u22 22) u72 72) u86 86),Z459,Z459⟩,⟨Z1494,Z6344,Z1494,Z1494⟩,⟨(R u100 (R u84 Z2693 84) 100),(R Z7651 u92 92),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,Z3517⟩,⟨⟨(R u15 Z632 15),(R Z5120 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u100 Z1852 100),(R (R (R Z6824 u44 44) u68 68) u92 92),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2966,(R (R Z7843 u44 44) u110 110),Z2966,Z2966⟩,Z3758⟩,⟨⟨(R u15 Z766 15),(R (R (R (R Z5400 u22 22) u86 86) u106 106) u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2204,(R Z7051 u82 82),Z2204,Z2204⟩,(R u63 Z3137 63),(R Z4000 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4116,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5636 u106 106),Z917,Z917⟩,⟨Z2295,Z7131,Z2295,Z2295⟩,Z3195⟩,⟨⟨Z258,Z4368,Z258,Z258⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z6068,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u49 Z2542 49),(R Z7290 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3328⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4798 u22 22) u72 72) u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1545 90),Z6580,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2764,Z7709,Z2764,Z2764⟩,Z3589⟩,⟨⟨Z693,Z5192,Z693,Z693⟩,⟨(R u102 Z1956 102),(R (R (R Z6874 u44 44) u68 68) u110 110),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u63 Z3025 63),Z3814⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4253 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,(R (R Z5818 u103 103) u106 106),Z1038,Z1038⟩,⟨Z2347,(R Z7167 u110 110),Z2347,Z2347⟩,(R Z3228 u110 110)⟩,⟨⟨(R u79 Z340 79),(R Z4504 u120 120),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1389 u92 92),(R Z6156 u110 110),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2593 u82 82),Z7445,(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3417⟩,⟨⟨(R u79 Z557 79),(R (R Z4946 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1655 u92 92),(R Z6684 u44 44),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u127 Z2847 127),Z7757,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3641⟩,⟨⟨(R Z723 u110 110),(R (R (R Z5349 u22 22) u86 86) u120 120),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z2096,Z6960,Z2096,Z2096⟩,Z3073,Z3864⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4284 u22 22) u86 86) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1151 u24 24),(R Z5865 u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7233 u44 44) u82 82) u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z424 1),(R Z4680 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1465,(R Z6248 u92 92),Z1465,Z1465⟩,⟨Z2647,(R Z7633 u92 92),Z2647,Z2647⟩,Z3488⟩,⟨⟨Z604,(R (R Z5075 u22 22) u86 86),Z604,Z604⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R Z6755 u68 68) u82 82),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2932 49),(R Z7792 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3710⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5370 u22 22) u86 86) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2145,(R (R Z7027 u44 44) u110 110),Z2145,Z2145⟩,Z3114,(R (R Z3911 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4306 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1248,(R Z5968 u68 68),Z1248,Z1248⟩,⟨(R u49 Z2520 49),(R Z7254 u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,(R u63 Z3274 63)⟩,⟨⟨Z472,(R Z4749 u72 72),Z472,Z472⟩,⟨Z1499,(R Z6436 u110 110),Z1499,Z1499⟩,⟨(R u49 Z2707 49),(R (R Z7674 u92 92) u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3525⟩,⟨⟨(R u79 Z647 79),Z5143,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z6831 u68 68),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨Z2977,(R Z7848 u44 44),Z2977,Z2977⟩,Z3762⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5405 u22 22) u86 86) u120 120),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z2214 u44 44),Z7072,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3149,(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4127 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z940 u20 20),(R Z5659 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2303,Z7135,Z2303,Z2303⟩,Z3200⟩,⟨⟨(R u102 Z282 102),(R Z4444 u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1343,(R Z6088 u110 110),Z1343,Z1343⟩,⟨(R u49 Z2546 49),(R Z7349 u110 110),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3357⟩,⟨⟨(R u15 Z524 15),(R Z4857 u72 72),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6608,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u102 Z2787 102),(R Z7727 u110 110),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3613⟩,⟨⟨Z697,(R (R Z5321 u22 22) u86 86),Z697,Z697⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6880 u68 68) u110 110),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u63 Z3037 63),Z3828⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4262 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1063,(R (R Z5828 u103 103) u112 112),Z1063,Z1063⟩,⟨Z2354,(R (R Z7176 u82 82) u92 92),Z2354,Z2354⟩,(R u63 Z3234 63)⟩,⟨⟨Z364,(R Z4628 u103 103),Z364,Z364⟩,⟨Z1401,(R Z6184 u82 82),Z1401,Z1401⟩,⟨(R u49 Z2598 49),Z7452,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3434⟩,⟨⟨Z568,(R (R Z4950 u22 22) u86 86),Z568,Z568⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6714 u68 68) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2870,(R Z7761 u44 44),Z2870,Z2870⟩,Z3651⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2107,(R (R Z6977 u44 44) u92 92),Z2107,Z2107⟩,Z3084,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4288 u22 22) u86 86) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1156 88),(R Z5871 u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2470,(R (R Z7237 u82 82) u92 92),Z2470,Z2470⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z440 65),(R Z4700 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1473,Z6272,Z1473,Z1473⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7642 u92 92),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3495⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R (R Z5081 u22 22) u86 86) u106 106),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨(R Z1788 u36 36),(R (R Z6762 u68 68) u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2947 113),(R Z7809 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3724⟩,⟨⟨Z758,(R (R (R Z5392 u22 22) u86 86) u103 103),Z758,Z758⟩,⟨Z2155,(R (R Z7041 u82 82) u92 92),Z2155,Z2155⟩,(R Z3122 u92 92),(R Z3946 u106 106)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4311 u22 22) u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u90 Z1262 90),(R Z5996 u68 68),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2527 113),(R (R Z7261 u82 82) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R Z483 u26 26),(R (R Z4764 u72 72) u112 112),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1510,Z6496,Z1510,Z1510⟩,⟨Z2724,(R (R Z7680 u44 44) u92 92),Z2724,Z2724⟩,Z3543⟩,⟨⟨(R u79 Z658 79),(R Z5172 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1886,(R Z6840 u68 68),Z1886,Z1886⟩,(R Z2990 u26 26),Z3767⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5411 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2229,(R Z7112 u92 92),Z2229,Z2229⟩,(R u127 Z3154 127),(R (R Z4057 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4076,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5416 u22 22) u86 86) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2240,Z7118,Z2240,Z2240⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z227 65),(R Z4344 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1320 90),(R Z6024 u68 68),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2532 113),(R Z7282 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3321⟩,⟨⟨(R u90 Z491 90),(R (R (R (R Z4791 u22 22) u72 72) u86 86) u103 103),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1530,(R Z6552 u44 44),Z1530,Z1530⟩,⟨(R u113 Z2739 113),(R Z7687 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3572⟩,⟨⟨Z677,(R Z5177 u106 106),Z677,Z677⟩,⟨(R u102 Z1905 102),(R Z6846 u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u90 Z3006 90),Z3794⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4160 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z951 84),(R (R Z5735 u106 106) u120 120),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2318,Z7151,Z2318,Z2318⟩,Z3214⟩,⟨⟨(R u15 Z308 15),Z4464,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1363,Z6120,Z1363,Z1363⟩,⟨(R u49 Z2551 49),Z7417,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3378⟩,⟨⟨(R u79 Z543 79),(R Z4917 u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6656 u44 44),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2811 63),Z7738,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3619⟩,⟨⟨Z711,(R (R Z5326 u22 22) u86 86),Z711,Z711⟩,⟨(R Z2002 u40 40),Z6900,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u127 Z3056 127),Z3847⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4268 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),(R Z5845 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2364,(R Z7200 u82 82),Z2364,Z2364⟩,(R u127 Z3248 127)⟩,⟨⟨Z406,(R Z4652 u106 106),Z406,Z406⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z6212 u82 82),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2622 113),(R Z7572 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3456⟩,⟨⟨Z582,(R Z5008 u112 112),Z582,Z582⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6731 u68 68) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7767,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3680⟩,⟨⟨(R u79 Z742 79),(R (R Z5361 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2133 u106 106),Z6992,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3096 u44 44),Z3880⟩⟩,⟨⟨⟨Z146,(R (R (R Z4298 u22 22) u86 86) u112 112),Z146,Z146⟩,⟨Z1167,Z5918,Z1167,Z1167⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z7245 u82 82),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u65 Z450 65),(R Z4724 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1483,Z6320,Z1483,Z1483⟩,⟨(R u100 Z2687 100),(R (R Z7648 u92 92) u110 110),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3503⟩,⟨⟨(R u15 Z621 15),(R (R Z5086 u22 22) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1846 100),(R Z6808 u68 68),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2958 113),(R Z7837 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3741⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2162 u44 44),(R (R Z7048 u44 44) u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R u63 Z3127 63),(R (R (R Z3987 u22 22) u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4100,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5601 u106 106),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2278,Z7126,Z2278,Z2278⟩,Z3185⟩,⟨⟨Z244,(R Z4357 u120 120),Z244,Z244⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z6040,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u113 Z2538 113),(R (R Z7286 u44 44) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3325⟩,⟨⟨(R u90 Z502 90),(R (R (R (R Z4795 u22 22) u72 72) u86 86) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 Z1538 90),Z6564,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2750,Z7694,Z2750,Z2750⟩,Z3582⟩,⟨⟨Z689,(R (R Z5187 u112 112) u120 120),Z689,Z689⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z6869 u44 44) u68 68),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u63 Z3019 63),Z3810⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4176 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R Z5748 u112 112),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92)⟩,⟨(R Z2343 u110 110),(R (R Z7163 u44 44) u110 110),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3225⟩,⟨⟨(R u15 Z317 15),Z4492,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1382,Z6140,Z1382,Z1382⟩,⟨(R u113 Z2572 113),(R Z7431 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3395⟩,⟨⟨(R u79 Z551 79),(R (R Z4941 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1631 u24 24),Z6672,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2823 63),(R Z7754 u44 44),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3635⟩,⟨⟨(R Z720 u110 110),(R (R (R Z5345 u22 22) u86 86) u106 106),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z2087,(R Z6916 u82 82),Z2087,Z2087⟩,(R u127 Z3063 127),Z3860⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4272 u22 22) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,(R (R Z5850 u106 106) u120 120),Z1141,Z1141⟩,⟨Z2401,(R (R Z7227 u82 82) u92 92),Z2401,Z2401⟩,(R u127 Z3252 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z4660 u106 106) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1455,(R Z6228 u82 82),Z1455,Z1455⟩,⟨(R u113 Z2635 113),(R Z7619 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3464⟩,⟨⟨(R Z590 u44 44),(R Z5052 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6752 u68 68) u82 82) u92 92),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2927 49),Z7786,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3697⟩,⟨⟨(R u79 Z747 79),(R (R Z5367 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2142,Z6999,Z2142,Z2142⟩,Z3108,Z3884⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R (R Z4302 u22 22) u86 86) u120 120),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R Z5956 u68 68),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120),(R (R u88 (R (R Z1232 u72 72) u86 86) 88) u120 120)⟩,⟨(R u49 Z2514 49),(R Z7251 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3271 63)⟩,⟨⟨Z460,(R Z4738 u72 72),Z460,Z460⟩,⟨Z1495,Z6412,Z1495,Z1495⟩,⟨Z2700,(R Z7658 u92 92),Z2700,Z2700⟩,Z3521⟩,⟨⟨(R u15 Z634 15),(R Z5124 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R (R Z6825 u68 68) u92 92) u110 110),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨Z2968,(R (R Z7844 u44 44) u110 110),Z2968,Z2968⟩,Z3759⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2210 u44 44),(R Z7052 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u63 Z3138 63),(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4120,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R Z5639 u112 112),Z934,Z934⟩,⟨Z2300,(R Z7132 u44 44),Z2300,Z2300⟩,Z3196⟩,⟨⟨(R Z269 u38 38),Z4424,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6072,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u49 Z2543 49),(R Z7291 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3351⟩,⟨⟨(R u15 Z517 15),(R Z4827 u72 72),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1550 u86 86),(R Z6584 u44 44),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2774 u38 38),(R Z7718 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3595⟩,⟨⟨Z694,(R (R Z5314 u22 22) u86 86),Z694,Z694⟩,⟨(R u102 Z1960 102),(R (R Z6875 u44 44) u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u63 Z3030 63),Z3817⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4254 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1045 u22 22),(R (R (R Z5819 u103 103) u106 106) u112 112),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2349,(R Z7169 u110 110),Z2349,Z2349⟩,(R Z3229 u110 110)⟩,⟨⟨(R u79 Z343 79),Z4512,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1390 u92 92),Z6168,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2594,(R Z7448 u44 44),Z2594,Z2594⟩,Z3418⟩,⟨⟨Z562,(R (R Z4947 u22 22) u86 86),Z562,Z562⟩,⟨Z1659,(R Z6688 u44 44),Z1659,Z1659⟩,⟨(R u127 Z2850 127),Z7758,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3642⟩,⟨⟨(R u15 Z726 15),(R (R Z5350 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2099,Z6961,Z2099,Z2099⟩,Z3075,Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4285 u22 22) u86 86) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1153 u24 24),Z5868,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7234 u82 82) u92 92) u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u1 Z426 1),(R Z4684 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1467,Z6256,Z1467,Z1467⟩,⟨Z2652,(R Z7637 u92 92),Z2652,Z2652⟩,Z3489⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z5076 u22 22) u86 86),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1765,(R (R (R Z6759 u44 44) u68 68) u82 82),Z1765,Z1765⟩,⟨(R u113 Z2940 113),(R Z7793 u110 110),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3718⟩,⟨⟨(R u79 Z751 79),(R (R Z5371 u22 22) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2146,(R Z7028 u44 44),Z2146,Z2146⟩,(R Z3119 u92 92),Z3914⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4308 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1254,(R Z5980 u68 68),Z1254,Z1254⟩,⟨(R u49 Z2524 49),(R Z7255 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3291 127)⟩,⟨⟨Z474,(R (R (R Z4752 u22 22) u72 72) u86 86),Z474,Z474⟩,⟨Z1500,(R Z6456 u92 92),Z1500,Z1500⟩,⟨(R u49 Z2712 49),(R Z7677 u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3536⟩,⟨⟨(R u79 Z648 79),(R Z5144 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 (R Z1868 u68 68) 100),(R (R Z6835 u68 68) u110 110),(R u100 (R Z1868 u68 68) 100),(R u100 (R Z1868 u68 68) 100)⟩,⟨Z2979,(R Z7850 u110 110),Z2979,Z2979⟩,Z3763⟩,⟨⟨(R u79 Z790 79),(R (R Z5407 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2217,Z7097,Z2217,Z2217⟩,(R u127 Z3151 127),(R (R Z4036 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4128 u22 22) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z941 u20 20),(R (R Z5725 u103 103) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2304,Z7136,Z2304,Z2304⟩,Z3201⟩,⟨⟨(R u102 Z291 102),Z4448,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1344,Z6092,Z1344,Z1344⟩,⟨(R u49 Z2547 49),(R Z7357 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3359⟩,⟨⟨(R u15 Z525 15),(R (R Z4884 u72 72) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6612 u44 44),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u102 Z2796 102),(R Z7728 u110 110),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3614⟩,⟨⟨Z702,(R (R Z5322 u22 22) u86 86),Z702,Z702⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6884 u82 82),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u127 Z3045 127),Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4264 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1064,(R Z5838 u106 106),Z1064,Z1064⟩,⟨Z2355,(R Z7177 u82 82),Z2355,Z2355⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4632 u103 103),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1404,(R Z6192 u82 82),Z1404,Z1404⟩,⟨(R u49 Z2606 49),(R Z7475 u110 110),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3437⟩,⟨⟨Z573,(R (R Z4951 u22 22) u86 86),Z573,Z573⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6719 u68 68) u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2880 u40 40),(R Z7762 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3661⟩,⟨⟨(R u15 Z732 15),(R (R Z5357 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2108,(R Z6981 u92 92),Z2108,Z2108⟩,Z3086,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4292 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1158 88),(R Z5872 u120 120),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z7238 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z441 65),Z4708,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,(R Z6276 u44 44),Z1478,Z1478⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z7643 u92 92),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3496⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R (R Z5082 u22 22) u86 86),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨(R Z1789 u36 36),(R (R Z6763 u68 68) u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2952 113),(R Z7811 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3733⟩,⟨⟨(R u15 Z759 15),(R (R (R (R Z5393 u22 22) u86 86) u103 103) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2156,(R Z7042 u82 82),Z2156,Z2156⟩,(R Z3123 u92 92),Z3950⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4312 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1264 90),(R Z6000 u68 68),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2528 113),(R Z7263 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3317⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4784 u22 22) u72 72) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1516,Z6512,Z1516,Z1516⟩,⟨(R u113 Z2727 113),(R (R Z7681 u44 44) u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3553⟩,⟨⟨(R u79 Z659 79),(R Z5173 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1887,(R Z6842 u68 68),Z1887,Z1887⟩,(R Z2991 u26 26),Z3769⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R (R Z5412 u22 22) u86 86) u112 112) u120 120),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2230,(R (R Z7113 u44 44) u92 92),Z2230,Z2230⟩,(R u127 Z3162 127),(R (R Z4058 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4080,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5417 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2241,Z7120,Z2241,Z2241⟩,Z3175⟩,⟨⟨(R u65 Z232 65),Z4348,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1321 90),(R Z6028 u68 68),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2534 113),(R (R (R Z7283 u44 44) u82 82) u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3322⟩,⟨⟨Z496,(R (R (R (R Z4792 u22 22) u72 72) u86 86) u106 106),Z496,Z496⟩,⟨(R u90 Z1532 90),(R Z6556 u110 110),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2743 113),Z7688,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3575⟩,⟨⟨Z679,(R Z5183 u112 112),Z679,Z679⟩,⟨(R u102 Z1906 102),(R Z6847 u68 68),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u90 Z3009 90),Z3797⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4164 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z952 84),(R Z5736 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2319,(R Z7158 u44 44),Z2319,Z2319⟩,Z3218⟩,⟨⟨(R u15 Z309 15),Z4468,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,Z6129,Z1364,Z1364⟩,⟨(R u113 Z2568 113),Z7422,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3380⟩,⟨⟨(R u79 Z544 79),(R (R Z4937 u22 22) u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1606,(R Z6660 u110 110),Z1606,Z1606⟩,⟨(R u63 Z2814 63),Z7739,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3620⟩,⟨⟨Z714,(R (R Z5340 u22 22) u86 86),Z714,Z714⟩,⟨Z2083,(R (R Z6905 u82 82) u92 92),Z2083,Z2083⟩,(R u127 Z3057 127),Z3848⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4269 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u86 86),(R Z5846 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2367,(R Z7216 u82 82),Z2367,Z2367⟩,(R u127 Z3249 127)⟩,⟨⟨(R u1 Z408 1),(R Z4653 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1447,(R (R Z6216 u44 44) u82 82),Z1447,Z1447⟩,⟨(R u113 Z2624 113),(R Z7592 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3458⟩,⟨⟨Z586,(R Z5009 u120 120),Z586,Z586⟩,⟨Z1712,(R Z6738 u68 68),Z1712,Z1712⟩,⟨Z2912,Z7768,Z2912,Z2912⟩,Z3684⟩,⟨⟨(R u79 Z743 79),(R (R Z5362 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2134 u106 106),(R Z6996 u44 44),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3099,Z3881⟩⟩,⟨⟨⟨Z152,(R (R (R Z4299 u22 22) u86 86) u112 112),Z152,Z152⟩,⟨Z1168,Z5922,Z1168,Z1168⟩,⟨(R u49 Z2509 49),(R Z7246 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u65 Z452 65),(R Z4728 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1491,Z6328,Z1491,Z1491⟩,⟨(R u84 Z2688 84),(R Z7649 u92 92),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3505⟩,⟨⟨(R u15 Z622 15),(R (R Z5087 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z6819 u68 68) u92 92),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨Z2961,(R Z7839 u110 110),Z2961,Z2961⟩,Z3746⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2189,(R (R Z7049 u82 82) u110 110),Z2189,Z2189⟩,(R u63 Z3128 63),(R (R (R Z3988 u22 22) u72 72) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4104,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5604 u112 112),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u100 Z2288 100),Z7128,(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3186⟩,⟨⟨Z247,(R Z4359 u120 120),Z247,Z247⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R Z6056 u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u113 Z2540 113),(R (R Z7287 u82 82) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3326⟩,⟨⟨(R Z507 u106 106),(R (R (R (R Z4796 u22 22) u72 72) u86 86) u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u90 Z1539 90),Z6568,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2753,Z7695,Z2753,Z2753⟩,Z3585⟩,⟨⟨Z690,(R Z5188 u112 112),Z690,Z690⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z6870 u68 68) u110 110),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u63 Z3023 63),Z3811⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4180 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,(R Z5750 u120 120),Z1023,Z1023⟩,⟨(R Z2344 u110 110),(R Z7164 u44 44),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z3226 u110 110)⟩,⟨⟨(R u15 Z318 15),Z4496,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1387,Z6148,Z1387,Z1387⟩,⟨(R u113 Z2573 113),Z7434,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3397⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4944 u22 22) u86 86) u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 Z1646 88),(R (R Z6676 u44 44) u110 110),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u63 Z2824 63),(R Z7755 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3637⟩,⟨⟨(R Z721 u110 110),(R (R Z5346 u22 22) u86 86),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z2089,Z6921,Z2089,Z2089⟩,Z3068,Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4282 u22 22) u86 86) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,(R Z5852 u106 106),Z1142,Z1142⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7228 u82 82) u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z421 1),(R Z4672 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1456,(R Z6232 u82 82),Z1456,Z1456⟩,⟨(R u113 Z2636 113),(R Z7625 u44 44),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3465⟩,⟨⟨(R Z591 u44 44),(R Z5054 u120 120),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1736 u36 36),(R (R Z6753 u68 68) u82 82),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2929 49),(R (R Z7787 u44 44) u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3707⟩,⟨⟨(R u79 Z748 79),(R (R Z5368 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2143,Z7000,Z2143,Z2143⟩,Z3109,Z3885⟩⟩,⟨⟨⟨Z194,(R (R (R Z4303 u22 22) u86 86) u120 120),Z194,Z194⟩,⟨Z1235,(R Z5960 u68 68),Z1235,Z1235⟩,⟨(R u49 Z2515 49),(R (R Z7252 u44 44) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3272 63)⟩,⟨⟨Z463,(R Z4740 u72 72),Z463,Z463⟩,⟨Z1496,Z6416,Z1496,Z1496⟩,⟨(R u49 Z2705 49),(R (R Z7662 u44 44) u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3522⟩,⟨⟨(R u79 Z645 79),(R Z5131 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z6827 u68 68) u92 92),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2971,(R (R Z7845 u44 44) u110 110),Z2971,Z2971⟩,Z3760⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5402 u22 22) u86 86) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2211 u44 44),Z7058,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u63 Z3139 63),(R (R Z4020 u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4125 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,(R Z5648 u112 112),Z935,Z935⟩,⟨Z2301,(R Z7133 u110 110),Z2301,Z2301⟩,Z3197⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4428,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z6080,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u49 Z2544 49),(R Z7292 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3352⟩,⟨⟨(R u15 Z518 15),(R Z4836 u72 72),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6588 u110 110),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7723 u44 44) u110 110),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3596⟩,⟨⟨Z695,(R (R Z5315 u22 22) u86 86),Z695,Z695⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z6876 u44 44) u68 68),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u63 Z3031 63),Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4255 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u22 22),(R (R Z5821 u103 103) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2351,Z7171,Z2351,Z2351⟩,(R u63 Z3232 63)⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4548,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1392 u92 92),(R Z6172 u82 82),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2596 49),Z7450,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3420⟩,⟨⟨Z565,(R (R (R Z4948 u22 22) u86 86) u112 112),Z565,Z565⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6700 u110 110),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7759 u44 44) u110 110),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3645⟩,⟨⟨(R u15 Z727 15),(R (R Z5351 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2102,(R Z6972 u92 92),Z2102,Z2102⟩,Z3080,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4286 u22 22) u86 86) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),(R (R Z5869 u112 112) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7235 u82 82) u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z434 65),Z4692,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1470,Z6260,Z1470,Z1470⟩,⟨Z2658,(R (R Z7639 u92 92) u110 110),Z2658,Z2658⟩,Z3491⟩,⟨⟨(R Z613 u68 68),(R (R Z5077 u22 22) u86 86),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1782,(R (R (R Z6760 u68 68) u82 82) u110 110),Z1782,Z1782⟩,⟨(R u113 Z2943 113),(R Z7804 u110 110),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3719⟩,⟨⟨(R u79 Z753 79),(R (R Z5372 u22 22) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2153,(R Z7029 u44 44),Z2153,Z2153⟩,(R Z3120 u92 92),Z3922⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4309 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1259 u26 26),(R Z5989 u68 68),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2525 113),(R Z7256 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z480 u26 26),(R Z4755 u72 72),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1503,(R Z6460 u92 92),Z1503,Z1503⟩,⟨(R u49 Z2717 49),(R (R (R Z7678 u44 44) u92 92) u110 110),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3540⟩,⟨⟨(R u79 Z656 79),(R (R Z5165 u103 103) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1871,(R Z6837 u68 68),Z1871,Z1871⟩,⟨(R Z2988 u26 26),Z7852,(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3764⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R (R (R Z5408 u22 22) u86 86) u112 112),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨Z2218,(R Z7108 u92 92),Z2218,Z2218⟩,(R u127 Z3152 127),(R (R Z4040 u72 72) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4132,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z948 84),(R (R Z5728 u103 103) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2314,(R Z7140 u44 44),Z2314,Z2314⟩,Z3203⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4452,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1349,(R Z6104 u82 82),Z1349,Z1349⟩,⟨(R u49 Z2548 49),(R Z7365 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3372⟩,⟨⟨(R u15 Z530 15),(R (R Z4887 u72 72) u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6616 u110 110),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2801 u86 86) u120 120),Z7730,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,Z3615⟩,⟨⟨Z703,(R (R (R Z5323 u22 22) u86 86) u112 112),Z703,Z703⟩,⟨Z1989,Z6890,Z1989,Z1989⟩,(R u127 Z3049 127),Z3830⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4265 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,(R (R Z5839 u106 106) u112 112),Z1065,Z1065⟩,⟨Z2358,(R (R Z7183 u44 44) u82 82),Z2358,Z2358⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4636 u103 103) u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1413,(R Z6196 u82 82),Z1413,Z1413⟩,⟨(R u49 Z2609 49),(R Z7485 u110 110),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3439⟩,⟨⟨Z576,(R Z4984 u106 106),Z576,Z576⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6720 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7763 u110 110),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3665⟩,⟨⟨(R u15 Z735 15),(R (R Z5358 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2121,Z6982,Z2121,Z2121⟩,Z3089,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4294 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),Z5882,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z7242 u82 82),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3264⟩,⟨⟨(R u65 Z446 65),(R (R Z4712 u112 112) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1480,(R Z6280 u110 110),Z1480,Z1480⟩,⟨(R u100 Z2681 100),(R Z7644 u92 92),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3498⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R Z5083 u22 22) u86 86),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨(R u100 Z1799 100),(R Z6769 u68 68),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2953 113),(R Z7814 u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3735⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z5394 u22 22) u86 86) u103 103) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2157 u44 44),(R Z7043 u82 82),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3124,Z3954⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4320,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1265 90),(R Z6008 u68 68),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2529 113),(R (R Z7267 u44 44) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3318⟩,⟨⟨(R Z485 u26 26),(R (R (R Z4786 u22 22) u72 72) u86 86),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6536,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2731 113),(R (R Z7683 u92 92) u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3557⟩,⟨⟨(R u79 Z660 79),(R (R Z5174 u106 106) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1893 u38 38),(R (R Z6843 u44 44) u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u90 Z2995 90),Z3773⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5413 u22 22) u86 86) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2236,(R (R Z7114 u92 92) u110 110),Z2236,Z2236⟩,(R u127 Z3163 127),(R (R Z4059 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23501 ok23501)
