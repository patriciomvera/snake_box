import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s37721 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034801) (lf 891820483057057800) (lf 57349)) (node (lf 12953329817) (lf 13423108168) (lf 9002902924058358759484) (lf 12953329817)) (node (lf 127007486189767) (lf 119854821228572) (lf 127007486189767) (lf 127007486189767)) (node (lf 16443613413) (lf 12818513928) (lf 16443613413) (lf 16443613413))) (node (node (lf 2885804043) (lf 3195179) (lf 7748542315054057996300) (lf 2885804043)) (node (lf 11745419407) (lf 112163273244748) (lf 9002956974950468698186) (lf 11745419407)) (node (lf 59928551661581) (lf 123158724870216) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314408036) (lf 122608700391460) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3422724115) (lf 3490135) (lf 11140382756) (lf 3422724115)) (node (lf 103366241173652) (lf 83570937004056) (lf 103366241173652) (lf 103366241173652)) (node (lf 65426915254355) (lf 7896107282434980642868) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880275) (lf 1098983324385181746) (lf 16577880275) (lf 16577880275))) (node (node (lf 87971199107220) (lf 3383707) (lf 108862791794726) (lf 87971199107220)) (node (lf 35738222026781) (lf 9298077831044803428376) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101305037) (lf 981894677983346760) (lf 15101305037) (lf 15101305037)) (node (lf 16846250171) (lf 14765514844) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1138823) (lf 3219847) (lf 129749620555784) (lf 1138823)) (node (lf 1315106069256880132) (lf 1597560) (lf 9003002003250161090620) (lf 1315106069256880132)) (node (lf 48933166964745) (lf 123156980039726) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 1004410478438940684) (lf 16040911047) (lf 16040911047))) (node (node (lf 15944059559941) (lf 3326265) (lf 1098955282677694476) (lf 15944059559941)) (node (lf 32439284441139) (lf 123158389522528) (lf 134155988795496) (lf 32439284441139)) (node (lf 990904631520952460) (lf 123159664394326) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1135037413930598604) (lf 129757338239012) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 15944596496403) (lf 3408225) (lf 103359999082532) (lf 15944596496403)) (node (lf 65424633159703) (lf 6641611576436974796824) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769431) (lf 7527109351664846848054) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980549875) (lf 13153894463) (lf 16980549875) (lf 16980549875))) (node (node (lf 981886983751221386) (lf 10201096216) (lf 9002920928561263624234) (lf 981886983751221386)) (node (lf 1135012671898730676) (lf 11677319196) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 53332555800609) (lf 8855419053356566134862) (lf 53332555800609) (lf 53332555800609)) (node (lf 114852675792889672121417788) (lf 1062972121699680338) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630618117) (lf 3326221) (lf 1062926485121433612) (lf 4630618117)) (node (lf 15503515783) (lf 918841538581725238) (lf 120959433146436) (lf 15503515783)) (node (lf 58829174317131) (lf 102266795671606) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175145191) (lf 122605478903828) (lf 16175145191) (lf 16175145191))) (node (node (lf 1140973579) (lf 3195205) (lf 97866467393556) (lf 1140973579)) (node (lf 133603213631667) (lf 102264245534736) (lf 133603213631667) (lf 133603213631667)) (node (lf 1071978770998018190) (lf 7600869301964008489006) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911023) (lf 891817740988891178) (lf 16040911023) (lf 16040911023))) (node (node (lf 810731505810817156) (lf 3178861) (lf 108857557303332) (lf 810731505810817156)) (node (lf 8120705077) (lf 9297969744653746339864) (lf 8120705077) (lf 8120705077)) (node (lf 50033349713947) (lf 8265006138411358617658) (lf 50033349713947) (lf 50033349713947)) (node (lf 7986667575) (lf 909835989198389318) (lf 7986667575) (lf 7986667575))) (node (node (lf 270351) (lf 1008913529116033048) (lf 8560172053591711318066) (lf 270351)) (node (lf 12953559201) (lf 864790088797028380) (lf 12953559201) (lf 12953559201)) (node (lf 876579) (lf 1080983765390327898) (lf 876579) (lf 876579)) (node (lf 9445872513900345131228) (lf 76968229961736) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11208417415) (lf 3473695) (lf 8707709956493916209164) (lf 11208417415)) (node (lf 837765199679471754) (lf 918844288233209928) (lf 13288276038) (lf 837765199679471754)) (node (lf 129206509461643) (lf 131953878499386) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846266603) (lf 945860935041040404) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 3342667) (lf 108861583835156) (lf 13892706439)) (node (lf 64324987412517) (lf 8265042144118633463824) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832787605) (lf 8855256909476329340980) (lf 14832787605) (lf 14832787605)) (node (lf 16175177961) (lf 891817741525762098) (lf 16175177961) (lf 16175177961))) (node (node (lf 12282159239) (lf 3277173) (lf 129749620555812) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 8265006119719660945432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398229021) (lf 9298122889031309770816) (lf 51133398229021) (lf 51133398229021)) (node (lf 8121032793) (lf 14966931530) (lf 8121032793) (lf 8121032793))) (node (node (lf 1564823) (lf 123158389325852) (lf 990889780731117618) (lf 1564823)) (node (lf 97926681079912863791333380) (lf 981894675969933340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 12818087944) (lf 1990819) (lf 1990819)) (node (lf 2105535) (lf 294920) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 548869) (lf 8657969217) (lf 1062957271447273480) (lf 548869)) (node (lf 15101075617) (lf 13691543628) (lf 115461338054716) (lf 15101075617)) (node (lf 127008023109831) (lf 1135030259721961500) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892455) (lf 129755190755336) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3359023) (lf 9002920912068589207564) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 113262784872526) (lf 14093582418) (lf 8781505959233624260750)) (node (lf 12249124504285601103884) (lf 113263388508236) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13429788193594314358860) (lf 122609103093796) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 82814444134824463330082835) (lf 3359067) (lf 11408850980) (lf 82814444134824463330082835)) (node (lf 1098981675319574676) (lf 100065759117336) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 47834326425623) (lf 9298059832039456702516) (lf 47834326425623) (lf 47834326425623)) (node (lf 16309182643) (lf 891816085010505788) (lf 16309182643) (lf 16309182643))) (node (node (lf 1269787) (lf 3506559) (lf 11140792358) (lf 1269787)) (node (lf 68723570860061) (lf 8265105198911463276568) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135030266232520908) (lf 1080973869785677896) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 68727732084845) (lf 15570108511) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1204363) (lf 3318163) (lf 7305577262904345001996) (lf 1204363)) (node (lf 30239724199943) (lf 878301994572759086) (lf 108864805060676) (lf 30239724199943)) (node (lf 57729259970569) (lf 100067638165556) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1004413776973873164) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887580933094851559428) (lf 3506491) (lf 846758097832935444) (lf 9887580933094851559428)) (node (lf 63225878470707) (lf 138551552344184) (lf 1062977062656868440) (lf 63225878470707)) (node (lf 1062970472097415308) (lf 123159932829786) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584211047) (lf 1004410480183771174) (lf 7584211047) (lf 7584211047))) (node (node (lf 10182728842672787832836) (lf 3514795) (lf 1098981670956531748) (lf 10182728842672787832836)) (node (lf 855784546461073558) (lf 8855220865286147522584) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426882073) (lf 8043645207327418089526) (lf 66526426882073) (lf 66526426882073)) (node (lf 139104664461493) (lf 945863679390810175) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 51129237069837) (lf 837753098071392280) (lf 9002956957358282653738) (lf 51129237069837)) (node (lf 138551351550132) (lf 12885426204) (lf 138551351550132) (lf 138551351550132)) (node (lf 12987084341976450662432) (lf 1080977168320561230) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 139105067245757) (lf 122610311200856) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10000375941) (lf 3522833) (lf 7231925394598193938444) (lf 10000375941)) (node (lf 1400875) (lf 1080971125167358006) (lf 8707809066472044118084) (lf 1400875)) (node (lf 99740291233317385855918146) (lf 117659958689846) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175145161) (lf 860290892853379092) (lf 16175145161) (lf 16175145161))) (node (node (lf 3154239499) (lf 3342661) (lf 9002812830075578630164) (lf 3154239499)) (node (lf 8929043885775664726162) (lf 113259361976336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12470512453668972421186) (lf 819750797746552878) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 62129856946281) (lf 11409285162) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3691192343) (lf 3309933) (lf 13556596772) (lf 3691192343)) (node (lf 1405189058732671028) (lf 7600878297068635340824) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 121510733439179) (lf 963872582892437562) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781943) (lf 14966898758) (lf 16577781943) (lf 16577781943))) (node (node (lf 778255) (lf 107212585238552) (lf 108863597101106) (lf 778255)) (node (lf 1597507) (lf 1008905279020367900) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1135030259722158176) (lf 1925349) (lf 1925349)) (node (lf 9335178535360133824700) (lf 76971719622664) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13745036271623) (lf 3195173) (lf 107761535320076) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 1008916278633300040) (lf 134153707094086) (lf 8633913991695749628042)) (node (lf 8634004080183119200394) (lf 112163071557696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 1004423673115541524) (lf 16040943787) (lf 16040943787))) (node (node (lf 9346855575561) (lf 3408207) (lf 120956211920916) (lf 9346855575561)) (node (lf 7852236853) (lf 927820696129224720) (lf 7852236853) (lf 7852236853)) (node (lf 16443482309) (lf 7896044232040197341236) (lf 16443482309) (lf 16443482309)) (node (lf 1990771) (lf 12819251250) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 3375481) (lf 1099005860212703268) (lf 1253401)) (node (lf 103916399583387) (lf 7527172385566955733016) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057693) (lf 1080969471739166784) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 1044946177043005514) (lf 8389615707) (lf 8389615707))) (node (node (lf 1318945) (lf 11677491246) (lf 8707908135768241799218) (lf 1318945)) (node (lf 15369576645) (lf 963882476215304220) (lf 15369576645) (lf 15369576645)) (node (lf 7852597349) (lf 105015306240008) (lf 7852597349) (lf 7852597349)) (node (lf 2056383) (lf 129749620129800) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 155659) (lf 17249050817) (lf 13556596744) (lf 155659)) (node (lf 319523) (lf 14362894422) (lf 129754989428796) (lf 319523)) (node (lf 8486430125394151096454) (lf 100067235512366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274535) (lf 1004384090159480844) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3162419) (lf 127552744914956) (lf 13624270987)) (node (lf 12953444497) (lf 117658683899990) (lf 14764703832) (lf 12953444497)) (node (lf 130306960629963) (lf 131955086458956) (lf 130306960629963) (lf 130306960629963)) (node (lf 139104396091621) (lf 115461539381284) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161191059) (lf 3539291) (lf 909824986230177828) (lf 14161191059)) (node (lf 3691405335) (lf 112160387203096) (lf 3691405335) (lf 3691405335)) (node (lf 118211661586583) (lf 9298086853637220974644) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727597867061) (lf 12617244732) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3959644179) (lf 10939924496) (lf 1062940778773020710) (lf 3959644179)) (node (lf 68723570810909) (lf 981868289704280088) (lf 68723570810909) (lf 68723570810909)) (node (lf 778327) (lf 8265105227498765598796) (lf 778327) (lf 778327)) (node (lf 70926889558109) (lf 15839518828) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 801717702841630732) (lf 7158066364012550996100)) (node (lf 10847144912193109418018) (lf 1080959575597277230) (lf 111063828348996) (lf 10847144912193109418018)) (node (lf 127556839325892) (lf 112162266251316) (lf 127556839325892) (lf 127556839325892)) (node (lf 66528037642313) (lf 945860934504169484) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112709673787525) (lf 3350935) (lf 81369766330388) (lf 112709673787525)) (node (lf 92487031301390908245950482) (lf 7084234350616960499728) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12322920488879339946054) (lf 15033368672) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7449927727) (lf 14966636582) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182836931263069331460) (lf 3228003) (lf 945863679390810148) (lf 10182836931263069331460)) (node (lf 9076653868811560468630) (lf 7379508360984463310872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 8265042165009354391606) (lf 66526426767385) (lf 66526426767385)) (node (lf 2023543) (lf 122608700555332) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 900827138058944536) (lf 8117414167024857743410) (lf 33537050976269)) (node (lf 516151) (lf 14362001436) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 8855446079352376918102) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719069) (lf 134153237332056) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1105927) (lf 3293461) (lf 9002812825677532119052) (lf 1105927)) (node (lf 10994736881380318601250) (lf 864793393975787578) (lf 1098986069003272260) (lf 10994736881380318601250)) (node (lf 99740291233317385788735498) (lf 138550679928886) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 891817739512496148) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301985295) (lf 3293511) (lf 7748479269057321205780) (lf 5301985295)) (node (lf 4094074931) (lf 9664659472) (lf 4094074931) (lf 4094074931)) (node (lf 14698602707) (lf 7600959373956556062766) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792662171752) (lf 1004423674591936554) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5838659591) (lf 3408241) (lf 720932) (lf 5838659591)) (node (lf 1405189058732654616) (lf 7084387477402337886232) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 9224371956933029675162) (lf 1135009369001230394) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528440295513) (lf 122608834773062) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319055) (lf 1597468) (lf 9002920932959310135346) (lf 1319055)) (node (lf 680003) (lf 900822184887795740) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 122608700391487) (lf 1925351) (lf 1925351)) (node (lf 1007727) (lf 846758097832804360) (lf 1007727) (lf 1007727)))) (node (node (node (lf 79791760533807327459983364) (lf 3326245) (lf 8560172032700990390284) (lf 79791760533807327459983364)) (node (lf 61026049810447) (lf 109962102505544) (lf 8707908146763358076998) (lf 61026049810447)) (node (lf 51132458688581) (lf 123158187999296) (lf 51132458688581) (lf 51132458688581)) (node (lf 9224444023324234301610) (lf 1099000914557960212) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1224996691971784716) (lf 3539279) (lf 990873288056700948) (lf 1224996691971784716)) (node (lf 33538661720085) (lf 819738698689249304) (lf 33538661720085) (lf 33538661720085)) (node (lf 134155184259268) (lf 7527136372163099492404) (lf 134155184259268) (lf 134155184259268)) (node (lf 7986896947) (lf 1004418177570586674) (lf 7986896947) (lf 7986896947))) (node (node (lf 2214797333) (lf 3187075) (lf 7231970444888118886438) (lf 2214797333)) (node (lf 138001260044443) (lf 8265042148516679974936) (lf 138001260044443) (lf 138001260044443)) (node (lf 105181121531399715726917660) (lf 8265060189303468556360) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8255135803) (lf 1099000918181838922) (lf 8255135803) (lf 8255135803))) (node (node (lf 6509830173) (lf 13087703092) (lf 7748515319844572790844) (lf 6509830173)) (node (lf 8412634141899923931268) (lf 1008919572671741980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 108864469516296) (lf 7315693637) (lf 7315693637)) (node (lf 1958111) (lf 882803388063301640) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1138821) (lf 1157563658807279808) (lf 15570108424) (lf 1138821)) (node (lf 1400995) (lf 16107462768) (lf 1062952873400926268) (lf 1400995)) (node (lf 48933166964805) (lf 112161863598126) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040927463) (lf 860280996711710732) (lf 16040927463) (lf 16040927463))) (node (node (lf 7453250302387237781643) (lf 3178809) (lf 8707809035685718540300) (lf 7453250302387237781643)) (node (lf 1974417) (lf 1008926176385433690) (lf 127558113624156) (lf 1974417)) (node (lf 121509793800333) (lf 123159127523406) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 120959097602084) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14161240211) (lf 3293533) (lf 990889780730806308) (lf 14161240211)) (node (lf 7986405399) (lf 123155503644696) (lf 7986405399) (lf 7986405399)) (node (lf 1108007568553951382) (lf 8855419039062914973748) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13724936103172250681396) (lf 1098983325056270396) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14698111123) (lf 107212048367632) (lf 107763548586026) (lf 14698111123)) (node (lf 139101174472891) (lf 9298167903037351002136) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827031) (lf 9298140910026889052236) (lf 1827031) (lf 1827031)) (node (lf 68726792364093) (lf 115461539430482) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483101701) (lf 3326217) (lf 909804095509135372) (lf 2483101701)) (node (lf 11745419399) (lf 963877534721294388) (lf 8707773037675025088580) (lf 11745419399)) (node (lf 15570903238) (lf 123157382692916) (lf 15570903238) (lf 15570903238)) (node (lf 13282196222757368004680) (lf 1044957718492545036) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 112159850864778) (lf 3506497) (lf 7231889370199221420052) (lf 112159850864778)) (node (lf 133602945179827) (lf 9663905808) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532684431) (lf 16912449656) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 1099000915765919782) (lf 16175194319) (lf 16175194319))) (node (node (lf 99516071190661) (lf 3211625) (lf 1098986069003108388) (lf 99516071190661)) (node (lf 4362526745) (lf 8043591147639215128600) (lf 4362526745) (lf 4362526745)) (node (lf 1794139) (lf 927841586850152502) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 1062957277017636932) (lf 8121147447) (lf 8121147447))) (node (node (lf 85835946946058649289785356) (lf 963859940656201752) (lf 7453367409167124955186) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 983068) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 1135024762164019286) (lf 942181) (lf 942181)) (node (lf 139104664527069) (lf 1062977068226936936) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4764803079) (lf 3490077) (lf 103363488743436) (lf 4764803079)) (node (lf 102816082649227) (lf 107214866939962) (lf 9003074065242245660740) (lf 102816082649227)) (node (lf 129207314784459) (lf 113262180548666) (lf 129207314784459) (lf 129207314784459)) (node (lf 8255266891) (lf 9932627988) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892722831) (lf 3195211) (lf 107762072190996) (lf 13892722831)) (node (lf 33538661834789) (lf 7084369458605781860368) (lf 33538661834789) (lf 33538661834789)) (node (lf 14698569875) (lf 6863008549512073887796) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107241) (lf 860290894866645042) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282175639) (lf 3506545) (lf 16375513124) (lf 12282175639)) (node (lf 67623924949035) (lf 7379562404179991855128) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555817037) (lf 7896125303430559924288) (lf 53332555817037) (lf 53332555817037)) (node (lf 66528306077785) (lf 1098987173548294214) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269903) (lf 112163272884252) (lf 127555295051826) (lf 1269903)) (node (lf 1728707) (lf 1008911876090232860) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 134153237332063) (lf 1990891) (lf 1990891)) (node (lf 2105595) (lf 97859890610184) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9740205143287027277828) (lf 3260711) (lf 108861046964236) (lf 9740205143287027277828)) (node (lf 11142328850567594819598) (lf 963882483530252364) (lf 127556905664586) (lf 11142328850567594819598)) (node (lf 51132458688525) (lf 112163608428616) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930661) (lf 122607492284452) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10805715085) (lf 3293523) (lf 8707908119275567382548) (lf 10805715085)) (node (lf 103915996995733) (lf 927825091356753944) (lf 103915996995733) (lf 103915996995733)) (node (lf 1098999269451923604) (lf 864790092555223092) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577896691) (lf 1004423675128807474) (lf 16577896691) (lf 16577896691))) (node (node (lf 2214797321) (lf 3416479) (lf 8707709970787567370278) (lf 2214797321)) (node (lf 9224227824150619963546) (lf 8043699234030272217112) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218715) (lf 8265105225299742343240) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 720959) (lf 16980598971) (lf 16980598971))) (node (node (lf 4362346513) (lf 12482797626) (lf 8707746011679214305340) (lf 4362346513)) (node (lf 98530627489893313900199942) (lf 117655797940252) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 778248) (lf 6778560549) (lf 6778560549)) (node (lf 8658067577) (lf 882808885621522440) (lf 8658067577) (lf 8658067577)))))) (node (node (node (node (node (lf 90117) (lf 8658034785) (lf 13153894408) (lf 90117)) (node (lf 15100813465) (lf 13422362691) (lf 111063291478076) (lf 15100813465)) (node (lf 113812943986823) (lf 1135026961187029020) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906676933) (lf 14965997576) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885902347) (lf 3244331) (lf 909804096448970764) (lf 2885902347)) (node (lf 16040452263) (lf 1135019269370642508) (lf 1062960569982320714) (lf 16040452263)) (node (lf 59929625468941) (lf 131954818023496) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429734148749317144652) (lf 108864469516324) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5570207763) (lf 3178841) (lf 91265370996772) (lf 5570207763)) (node (lf 134153036538034) (lf 1134990677302804504) (lf 134153036538034) (lf 134153036538034)) (node (lf 48934106587159) (lf 8043681235024925491252) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577880243) (lf 1099000916571226162) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268885140) (lf 3408255) (lf 8707755006783841157158) (lf 10268885140)) (node (lf 68723839311931) (lf 8265069170114444247064) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980386013) (lf 9298140907827865796680) (lf 16980386013) (lf 16980386013)) (node (lf 16846119099) (lf 14764728412) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1204359) (lf 3260675) (lf 134148203937800) (lf 1204359)) (node (lf 10773348927598900822020) (lf 16912449571) (lf 9003056046445689634876) (lf 10773348927598900822020)) (node (lf 57729259986953) (lf 131953073193006) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 891817738975625228) (lf 16040911015) (lf 16040911015))) (node (node (lf 42332338626565) (lf 3359035) (lf 8707854071681992327180) (lf 42332338626565)) (node (lf 30240126951443) (lf 1135030264486920288) (lf 134156257230956) (lf 30240126951443)) (node (lf 1062962225558880396) (lf 131955757547606) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1135039063399366860) (lf 134153237332004) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 15944596496389) (lf 3440993) (lf 990895278289027108) (lf 15944596496389)) (node (lf 100617327796375) (lf 6715398552731947221016) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 7379562420672666271798) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664576181) (lf 13154902084) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15944730714125) (lf 819744752580083736) (lf 11409227818) (lf 15944730714125)) (node (lf 1135012671898730676) (lf 12080021532) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 12987084341976450695256) (lf 981897976518230094) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 114852675792886373586534460) (lf 1098993765584617535) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483200005) (lf 3375377) (lf 6936723446222775697420) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 963870386754863158) (lf 127556503011396) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 105565330604086) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257865) (lf 1004396185324437524) (lf 15638257865) (lf 15638257865))) (node (node (lf 1140973575) (lf 3227973) (lf 7748434233061047418900) (lf 1140973575)) (node (lf 133602945163411) (lf 105562780467216) (lf 133602945163411) (lf 133602945163411)) (node (lf 8781650092016033906830) (lf 7896017207143898185774) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 909832139498405930) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237015) (lf 3195245) (lf 1044943972181000228) (lf 1237015)) (node (lf 8120606745) (lf 7084369463003828371480) (lf 8120606745) (lf 8120606745)) (node (lf 104575551798932480008470554) (lf 864793391090106426) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577880279) (lf 1004413780866187334) (lf 16577880279) (lf 16577880279))) (node (node (lf 778273) (lf 1080947480969109528) (lf 8707746006181656166450) (lf 778273)) (node (lf 17248559293) (lf 900818886352863260) (lf 17248559293) (lf 17248559293)) (node (lf 942115) (lf 1135026961187274842) (lf 942115) (lf 942115)) (node (lf 9445872513900345131196) (lf 846753699786227720) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 13355901063) (lf 3490079) (lf 9002857861673805905932) (lf 13355901063)) (node (lf 1053944579064422562) (lf 963880282359513160) (lf 120959567364166) (lf 1053944579064422562)) (node (lf 129207314768011) (lf 12483231802) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726091) (lf 1004418175557320724) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892968591) (lf 3391821) (lf 111060607123476) (lf 13892968591)) (node (lf 64324987412501) (lf 900799098364952592) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443400389) (lf 819754096281436212) (lf 16443400389) (lf 16443400389)) (node (lf 17248952557) (lf 1004411580500721714) (lf 17248952557) (lf 17248952557))) (node (node (lf 14429642887) (lf 3309941) (lf 134148203937828) (lf 14429642887)) (node (lf 103916399648939) (lf 8855301930079440338968) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 981890279936835648) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445950943320) (lf 1004418179181199434) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1826967) (lf 13087211548) (lf 1044932977064869938) (lf 1826967)) (node (lf 11953940559313576148996) (lf 1008916274136809500) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8929278100447367282850) (lf 14965571592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056439) (lf 115454224138248) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 90119) (lf 8657838145) (lf 13288128520) (lf 90119)) (node (lf 1008911880453030032) (lf 13690830915) (lf 12617187388) (lf 1008911880453030032)) (node (lf 118211393151111) (lf 131949449314332) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449944167) (lf 134153237331976) (lf 7449944167) (lf 7449944167))) (node (node (lf 11476770955) (lf 3457327) (lf 115458116829196) (lf 11476770955)) (node (lf 1581231) (lf 981902379597906006) (lf 120960372670546) (lf 1581231)) (node (lf 121509793849541) (lf 117661435084876) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104396091627) (lf 1564708) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10134659219) (lf 3391835) (lf 846774590507466788) (lf 10134659219)) (node (lf 134153036538004) (lf 102264782405656) (lf 134153036538004) (lf 134153036538004)) (node (lf 103367511432038939215151126) (lf 8043699249423435006004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 891817742196850748) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1946378259) (lf 3539327) (lf 120957419880486) (lf 1946378259)) (node (lf 35738221977629) (lf 8855401009271242670104) (lf 35738221977629) (lf 35738221977629)) (node (lf 1826911) (lf 1135017065582624840) (lf 1826911) (lf 1826911)) (node (lf 68727732084829) (lf 15571083368) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 1335435) (lf 3326211) (lf 81373255860236) (lf 1335435)) (node (lf 56628540203047) (lf 918841538044854318) (lf 7748524331441874059332) (lf 56628540203047)) (node (lf 57730333745161) (lf 102266661453876) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 12818939916) (lf 1908841) (lf 1908841))) (node (node (lf 9887797105876965343236) (lf 3522875) (lf 891794094777729044) (lf 9887797105876965343236)) (node (lf 63225878437907) (lf 684626310076760080) (lf 1099005860212703320) (lf 63225878437907)) (node (lf 1695823) (lf 131956025983066) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1004411579695415334) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182836931263069331474) (lf 3539297) (lf 891820483057057828) (lf 10182836931263069331474)) (node (lf 1107989974220161190) (lf 783709906099617816) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769417) (lf 8265006136212335362102) (lf 66526963769417) (lf 66526963769417)) (node (lf 16980549813) (lf 945863686705791044) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888187405) (lf 864780748853870616) (lf 7305757427780161077298) (lf 18143888187405)) (node (lf 1564735) (lf 13422362652) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 8265123247394833252438) (lf 140752589668572) (lf 140752589668572)) (node (lf 139105067180253) (lf 127556167467096) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13221601413) (lf 3391763) (lf 7305712370893166362636) (lf 13221601413)) (node (lf 32438747488267) (lf 100066497855542) (lf 9002956971651933814852) (lf 32438747488267)) (node (lf 99739700883462732043010058) (lf 123157516910646) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080992019110461640) (lf 1004406080929234964) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5301723147) (lf 3162439) (lf 7231970434992514236436) (lf 5301723147)) (node (lf 8929061900174174208146) (lf 117657408552976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12470404365078690807826) (lf 8855274920576303972398) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 70926084186217) (lf 14966669354) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5838675991) (lf 3342701) (lf 945866977925742628) (lf 5838675991)) (node (lf 11511308769138041061400) (lf 8264961083723387158552) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 121510733439131) (lf 9298122885732774887482) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577650871) (lf 945864786217418822) (lf 16577650871) (lf 16577650871))) (node (node (lf 86441664369572614215221262) (lf 1135014318682636312) (lf 7748524321546269409330) (lf 86441664369572614215221262)) (node (lf 565315) (lf 1080962874132037660) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 1135039055815180400) (lf 1990885) (lf 1990885)) (node (lf 9445872510601273245884) (lf 990868890009567240) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 13745036271621) (lf 3227941) (lf 7748515293456293724172) (lf 13745036271621)) (node (lf 1433647) (lf 1008916280780783688) (lf 9002956972751445442630) (lf 1433647)) (node (lf 8634058123378647646346) (lf 113262583201856) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250187) (lf 1044940126843371540) (lf 16846250187) (lf 16846250187))) (node (node (lf 18143082815497) (lf 3440975) (lf 127553281785876) (lf 18143082815497)) (node (lf 3557072917) (lf 10200776728) (lf 3557072917) (lf 3557072917)) (node (lf 14832672917) (lf 8264979113515059462196) (lf 14832672917) (lf 14832672917)) (node (lf 8255348851) (lf 11946156082) (lf 8255348851) (lf 8255348851))) (node (node (lf 13745439023113) (lf 3424633) (lf 6936777503711955402790) (lf 13745439023113)) (node (lf 138001394393259) (lf 7600959361861928157208) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718491165) (lf 1135012667536113728) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389615675) (lf 1062960575552520266) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214830105) (lf 12080021539) (lf 7305793462074738245692) (lf 2214830105)) (node (lf 13490495621) (lf 1008918473160097820) (lf 13490495621) (lf 13490495621)) (node (lf 7047258181) (lf 122607492284424) (lf 7047258181) (lf 7047258181)) (node (lf 2023663) (lf 11140382728) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 548875) (lf 17248952545) (lf 14093533192) (lf 548875)) (node (lf 352291) (lf 14631067738) (lf 134153036005436) (lf 352291)) (node (lf 8486466154191170060422) (lf 102266258800686) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 105012755988492) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476885643) (lf 3227955) (lf 129751768203276) (lf 11476885643)) (node (lf 16174669969) (lf 117660831383638) (lf 15570108504) (lf 16174669969)) (node (lf 121509793849485) (lf 13691191372) (lf 121509793849485) (lf 121509793849485)) (node (lf 132507057823949) (lf 122609640030244) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013723795) (lf 3178845) (lf 11945787428) (lf 12013723795)) (node (lf 7986405427) (lf 113259898847256) (lf 7986405427) (lf 7986405427)) (node (lf 135804116066455) (lf 8265105214304626065460) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528306044981) (lf 1004418178241675324) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 6107127827) (lf 878301992559493136) (lf 7231970447087142141994) (lf 6107127827)) (node (lf 11658900736126696767540) (lf 9298140881439586730008) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 778319) (lf 963882478497087564) (lf 778319) (lf 778319)) (node (lf 68727329366109) (lf 16376127604) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1089541) (lf 3227913) (lf 846753699786424332) (lf 1089541)) (node (lf 10847144907794593103878) (lf 107214061633582) (lf 7748542345840383574084) (lf 10847144907794593103878)) (node (lf 13490503876) (lf 113261777895476) (lf 13490503876) (lf 13490503876)) (node (lf 108807751488355205487820872) (lf 122604942458892) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 79174300680324) (lf 3375425) (lf 1044916484390027284) (lf 79174300680324)) (node (lf 92487031319405306755432466) (lf 7600743184681767469072) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12322920488879339945998) (lf 138553498501216) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449731119) (lf 1004418176765280294) (lf 7449731119) (lf 7449731119))) (node (node (lf 99516071190675) (lf 3309923) (lf 107758045659172) (lf 99516071190675)) (node (lf 4362526773) (lf 7527082313574408159256) (lf 4362526773) (lf 4362526773)) (node (lf 12691900407449987498056) (lf 900819989085880374) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147507) (lf 990899682979577924) (lf 8121147507) (lf 8121147507))) (node (node (lf 51129237020685) (lf 918823944382414872) (lf 8707709977384637136946) (lf 51129237020685)) (node (lf 516143) (lf 14630469660) (lf 516143) (lf 516143)) (node (lf 140752589668512) (lf 1008923972329013334) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304224719037) (lf 134155384815704) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1006706695) (lf 3326229) (lf 7231970430594467725324) (lf 1006706695)) (node (lf 10994736874783047434250) (lf 963877535123947578) (lf 8707854102468317904964) (lf 10994736874783047434250)) (node (lf 120410416455883) (lf 105565599039546) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742763) (lf 1004411578487455764) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 3342663) (lf 846758099712180244) (lf 9731956875)) (node (lf 3557187621) (lf 138548129792016) (lf 3557187621) (lf 3557187621)) (node (lf 16309215443) (lf 900815591039369262) (lf 16309215443) (lf 16309215443)) (node (lf 1657395039200723052) (lf 1044940128319766570) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5838921751) (lf 3441009) (lf 14764703780) (lf 5838921751)) (node (lf 1531963) (lf 8264979098121896673304) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 7527172407557188288576) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121147497) (lf 1004423676470984774) (lf 8121147497) (lf 8121147497))) (node (node (lf 1564833) (lf 107214597963804) (lf 115460666966066) (lf 1564833)) (node (lf 1614019) (lf 1008908577555300380) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 1564767) (lf 1990887) (lf 1990887)) (node (lf 974959) (lf 9932275720) (lf 974959) (lf 974959)))) (node (node (node (lf 9740205138888510980100) (lf 3162407) (lf 8707745985290935238668) (lf 9740205138888510980100)) (node (lf 11142112669538808283150) (lf 109964249989192) (lf 9003056051943247773766) (lf 11142112669538808283150)) (node (lf 59928551710789) (lf 131954281152576) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 122606686879780) (lf 1941613) (lf 1941613))) (node (node (lf 1224996691971784712) (lf 3162451) (lf 1044916484390453268) (lf 1224996691971784712)) (node (lf 64325524299813) (lf 837753097467166744) (lf 64325524299813) (lf 64325524299813)) (node (lf 120960373522580) (lf 7600923348458071916596) (lf 120960373522580) (lf 120960373522580)) (node (lf 8255332435) (lf 105015306551346) (lf 8255332435) (lf 8255332435))) (node (node (lf 1677893641) (lf 3219847) (lf 7305757421183091310630) (lf 1677893641)) (node (lf 7010609527555859234970) (lf 900803496411463704) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492372788972978204) (lf 918844283200045128) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 16980599027) (lf 14094426194) (lf 16980599027) (lf 16980599027))) (node (node (lf 2214797329) (lf 12215148598) (lf 882808886963765308) (lf 2214797329)) (node (lf 1630279) (lf 113257751363612) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 122608834625544) (lf 7315693605) (lf 7315693605)) (node (lf 1958079) (lf 891810587452260360) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 15838576648) (lf 1204357)) (node (lf 1466531) (lf 983075) (lf 1098981670956761148) (lf 1466531)) (node (lf 57729259987013) (lf 113261375242286) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577798375) (lf 860285394758287372) (lf 16577798375) (lf 16577798375))) (node (node (lf 1155085) (lf 3211577) (lf 9002956940865608237068) (lf 1155085)) (node (lf 16174817425) (lf 119859854639194) (lf 129757136912476) (lf 16174817425)) (node (lf 130305886822541) (lf 131955220676686) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399416036) (lf 122610311200804) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14161436819) (lf 3342685) (lf 1098976173398310948) (lf 14161436819)) (node (lf 30239992635415) (lf 131951596797976) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553853078) (lf 8855446060660679245876) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 13724918087124272316468) (lf 891820491177246788) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12550627467) (lf 107212584484888) (lf 8707746001783609655338) (lf 12550627467)) (node (lf 139100906021045) (lf 1080947481506611224) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827023) (lf 1008918474770874444) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419804) (lf 122609640079442) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630585349) (lf 3178765) (lf 9395535884) (lf 4630585349)) (node (lf 15503581351) (lf 1008913530995081268) (lf 9002920942854914785348) (lf 15503581351)) (node (lf 15570903236) (lf 131953475846196) (lf 15570903236) (lf 15570903236)) (node (lf 13282196226605860044872) (lf 1098983321835044876) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 112159649513604) (lf 3522881) (lf 6936777493816350752788) (lf 112159649513604)) (node (lf 102816485367955) (lf 95667175669776) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071978770998051014) (lf 6715425586424339398702) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 1004400584847409194) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268876933) (lf 3260777) (lf 909835981346619428) (lf 10268876933)) (node (lf 8120705079) (lf 8264952076524132401176) (lf 8120705079) (lf 8120705079)) (node (lf 51133398278219) (lf 963870383869182006) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986896983) (lf 1062972120760156228) (lf 7986896983) (lf 7986896983))) (node (node (lf 85837127537679366701088780) (lf 963877532842246168) (lf 107764085456946) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 16912449564) (lf 1564847) (lf 1564847)) (node (lf 876647) (lf 8855446081551400173658) (lf 876647) (lf 876647)) (node (lf 139104664527037) (lf 1099005865245966440) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 7748479264659274694668) (lf 4765048839)) (node (lf 129205167055019) (lf 105564055994432) (lf 8707773038774536716358) (lf 129205167055019)) (node (lf 120410282221707) (lf 117660227125306) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255266859) (lf 12819005460) (lf 8255266859) (lf 8255266859))) (node (node (lf 11745222795) (lf 3244363) (lf 7748515297854340235284) (lf 11745222795)) (node (lf 33538661834773) (lf 7600878292670588829712) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206034056095482002) (lf 7084369478396991160372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194349) (lf 1004406082942500914) (lf 16175194349) (lf 16175194349))) (node (node (lf 14429659287) (lf 3539313) (lf 1098993765584617508) (lf 14429659287)) (node (lf 67623924949019) (lf 7527136356769936703512) (lf 67623924949019) (lf 67623924949019)) (node (lf 68725987057755) (lf 918839885153534016) (lf 68725987057755) (lf 68725987057755)) (node (lf 8121131113) (lf 1099000917913403462) (lf 8121131113) (lf 8121131113))) (node (node (lf 1564827) (lf 117660831105052) (lf 129754318340146) (lf 1564827)) (node (lf 1613893) (lf 105561169854492) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 105012755791880) (lf 1925315) (lf 1925315)) (node (lf 2105591) (lf 103358119837704) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1138699) (lf 3309863) (lf 8707754992490189996044) (lf 1138699)) (node (lf 11745452199) (lf 981896882039767116) (lf 129755928952906) (lf 11745452199)) (node (lf 59928551710733) (lf 113263120072776) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722662989) (lf 105015977410596) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 87970662170764) (lf 3342675) (lf 846767993437601828) (lf 87970662170764)) (node (lf 134702859460787) (lf 981868287690506264) (lf 134702859460787) (lf 134702859460787)) (node (lf 134155184144532) (lf 9298023803242437673012) (lf 134155184144532) (lf 134155184144532)) (node (lf 16846332147) (lf 1044940128856637490) (lf 16846332147) (lf 16846332147))) (node (node (lf 5972893705) (lf 3506557) (lf 9002857875967457067046) (lf 5972893705)) (node (lf 9224227823600260169882) (lf 8265060162915189489688) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853197) (lf 963880279473832008) (lf 14832853197) (lf 14832853197)) (node (lf 16846315739) (lf 1564760) (lf 16846315739) (lf 16846315739))) (node (node (lf 6509830161) (lf 12886237248) (lf 9002893916859104002108) (lf 6509830161)) (node (lf 98531217785703672605851654) (lf 1135024762163740700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 1826824) (lf 15906709733) (lf 15906709733)) (node (lf 8658067569) (lf 12616957960) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 155653) (lf 8658034753) (lf 107758045659144) (lf 155653)) (node (lf 12953329809) (lf 13423370312) (lf 7748542341442337062972) (lf 12953329809)) (node (lf 127008023060679) (lf 1080987063388209180) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 120959097602056) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033517067) (lf 3309867) (lf 8117477196528920117260) (lf 5033517067)) (node (lf 96218744414351) (lf 963883583041880142) (lf 8707854105766852788298) (lf 96218744414351)) (node (lf 12249124504285601153092) (lf 13422755912) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13429788193594314408012) (lf 122608834625572) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5570256915) (lf 3211609) (lf 1062940778772611108) (lf 5570256915)) (node (lf 1098981675319574676) (lf 95667712540696) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 65426915254343) (lf 8265042163909842763828) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315731) (lf 882810542942093372) (lf 16846315731) (lf 16846315731))) (node (node (lf 10738671766) (lf 3441023) (lf 111061815083046) (lf 10738671766)) (node (lf 33539064504349) (lf 927825094175735832) (lf 33539064504349) (lf 33539064504349)) (node (lf 139103322218701) (lf 1008916275747618888) (lf 139103322218701) (lf 139103322218701)) (node (lf 9298289549712696230074) (lf 14967079004) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1335431) (lf 3285391) (lf 1099005860212703240) (lf 1335431)) (node (lf 10773348927598900822020) (lf 16912769148) (lf 9003074060844199149628) (lf 10773348927598900822020)) (node (lf 57730333745221) (lf 11677925422) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 1004411577950584844) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143965709) (lf 3391803) (lf 9003074034455920082956) (lf 42333143965709)) (node (lf 63225610018867) (lf 131952335061104) (lf 1062970465587003480) (lf 63225610018867)) (node (lf 1062970472097464460) (lf 14362280022) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 134155384815652) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 3473761) (lf 1044938474622779428) (lf 29139004497941)) (node (lf 135801968418983) (lf 7084333434206809341976) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882121) (lf 7527136373262611120182) (lf 66526426882121) (lf 66526426882121)) (node (lf 16443662517) (lf 13154115652) (lf 16443662517) (lf 16443662517))) (node (node (lf 33537051025429) (lf 819738699561877528) (lf 120957688315946) (lf 33537051025429)) (node (lf 138551351550138) (lf 12214255644) (lf 138551351550138) (lf 138551351550138)) (node (lf 106390194929471084095537184) (lf 1008919574282502222) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139105067245805) (lf 1098993770618060882) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630683653) (lf 3457297) (lf 91268860657676) (lf 4630683653)) (node (lf 1908903) (lf 963877534855512118) (lf 129755526299716) (lf 1908903)) (node (lf 58829979639883) (lf 109963377180726) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175145189) (lf 860285395295158292) (lf 16175145189) (lf 16175145189))) (node (node (lf 3154255887) (lf 3260741) (lf 801722103438393364) (lf 3154255887)) (node (lf 6863008549520194945170) (lf 109960827043856) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 8264952088618760306734) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 1004413778987139114) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1677910035) (lf 3244397) (lf 1062958370958917668) (lf 1677910035)) (node (lf 8120705049) (lf 7379517368183718068248) (lf 8120705049) (lf 8120705049)) (node (lf 104576584825608357357961242) (lf 900822188109135930) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880247) (lf 13289119814) (lf 16577880247) (lf 16577880247))) (node (node (lf 221199) (lf 1080971123154092056) (lf 9002893911361545863218) (lf 221199)) (node (lf 17248559265) (lf 918833285130780700) (lf 17248559265) (lf 17248559265)) (node (lf 106994141370981130044981282) (lf 1080987063925211232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345000124) (lf 882782497342062600) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13356032135) (lf 3522847) (lf 7305793435686459179020) (lf 13356032135)) (node (lf 1053937981793255562) (lf 963880284506996808) (lf 127556637229126) (lf 1053937981793255562)) (node (lf 8634058124478226456770) (lf 138550948364346) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726059) (lf 122605479329812) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600842263877932630150) (lf 3490125) (lf 7748542319452104507412) (lf 7600842263877932630150)) (node (lf 4094074917) (lf 918813496874467344) (lf 4094074917) (lf 4094074917)) (node (lf 14161584277) (lf 7084387492795500675124) (lf 14161584277) (lf 14161584277)) (node (lf 17248952553) (lf 909832140035276850) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429905047) (lf 3342709) (lf 1098999263142838308) (lf 14429905047)) (node (lf 103916399648923) (lf 864774699392434200) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057741) (lf 1008911877701107776) (lf 68725987057741) (lf 68725987057741)) (node (lf 2056315) (lf 122609103208522) (lf 2056315) (lf 2056315))) (node (node (lf 1564815) (lf 11677319203) (lf 1062947375842787378) (lf 1564815)) (node (lf 11953940561512599404548) (lf 109959216431132) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 122606686879752) (lf 1876069) (lf 1876069)) (node (lf 2056431) (lf 5905874952) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 155655) (lf 17249050865) (lf 1062958370958917640) (lf 155655)) (node (lf 1335331) (lf 13825761358) (lf 120958896275516) (lf 1335331)) (node (lf 8486466157489772093634) (lf 138546787581980) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7986815079) (lf 134155384815624) (lf 7986815079) (lf 7986815079))) (node (node (lf 13624254603) (lf 3506479) (lf 9395961868) (lf 13624254603)) (node (lf 1433745) (lf 1008923975214694486) (lf 127557442535506) (lf 1433745)) (node (lf 130305886871749) (lf 119860458373196) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 778276) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10403094675) (lf 3473755) (lf 882803388063301668) (lf 10403094675)) (node (lf 1499191) (lf 105563317338136) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215052822) (lf 8265060178308352278580) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 1004413780195098684) (lf 2007157) (lf 2007157))) (node (node (lf 3959660571) (lf 1335363) (lf 129753513033766) (lf 3959660571)) (node (lf 68723839311925) (lf 963853891194765336) (lf 68723839311925) (lf 68723839311925)) (node (lf 794719) (lf 927853681478058060) (lf 794719) (lf 794719)) (node (lf 68727732084797) (lf 15839256684) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1597579) (lf 3350935) (lf 7748299120674179547148) (lf 1597579)) (node (lf 56628540137479) (lf 1008913530592428078) (lf 8707755023276515573828) (lf 56628540137479)) (node (lf 12101532535098123534404) (lf 105565196386356) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66528037642343) (lf 9396019212) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797112474035109892) (lf 3244349) (lf 9932406804) (lf 9887797112474035109892)) (node (lf 92484965266054652776169490) (lf 83572547584016) (lf 1099008059235991640) (lf 92484965266054652776169490)) (node (lf 61028197556295) (lf 138553095848026) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584210991) (lf 1004413778718703654) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836929063844724740) (lf 3162467) (lf 909834881834975268) (lf 10182836929063844724740)) (node (lf 1107989974220161174) (lf 6715425574329711493144) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332287234073) (lf 8855301946572114755638) (lf 53332287234073) (lf 53332287234073)) (node (lf 16443547829) (lf 1004418178778546244) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477269) (lf 878307490654584856) (lf 103366038880306) (lf 33537319477269)) (node (lf 532543) (lf 13690830876) (lf 532543) (lf 532543)) (node (lf 123709958095008) (lf 981902374564741206) (lf 123709958095008) (lf 123709958095008)) (node (lf 139105067180221) (lf 129749620555839) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13221666949) (lf 3178773) (lf 97865930522636) (lf 13221666949)) (node (lf 58827831894059) (lf 107214598504502) (lf 990899676335767620) (lf 58827831894059)) (node (lf 99740291179273090748661770) (lf 131953610063926) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1925227) (lf 882810540257738772) (lf 1925227) (lf 1925227))) (node (node (lf 3154239495) (lf 3211591) (lf 7305757411287486660628) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 123154966773776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12470512451469747699730) (lf 864786794020339758) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13577380161132323242088) (lf 1004418177033715754) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3691175955) (lf 3285391) (lf 1062960569982205988) (lf 3691175955)) (node (lf 1405189058061565976) (lf 8855256894083166552088) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 9224371956933029675210) (lf 9298167921729048674362) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1112522164304265398) (lf 1004418178912763974) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1319067) (lf 1335324) (lf 8560181060790966075442) (lf 1319067)) (node (lf 581699) (lf 864791188308672540) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 14965792804) (lf 1876163) (lf 1876163)) (node (lf 1056879) (lf 81366276538376) (lf 1056879) (lf 1056879)))) (node (node (node (lf 40133852274697) (lf 3260709) (lf 882782498684698636) (lf 40133852274697)) (node (lf 25841409253391) (lf 1080973874818842696) (lf 1062958370959065158) (lf 25841409253391)) (node (lf 8634058124478159274122) (lf 117660629778496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 1062972117538930708) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035172900632860393480) (lf 3457359) (lf 129752305074196) (lf 10035172900632860393480)) (node (lf 7852171301) (lf 783709901133414424) (lf 7852171301) (lf 7852171301)) (node (lf 16443482261) (lf 9297996781644673400884) (lf 16443482261) (lf 16443482261)) (node (lf 7852679251) (lf 14966734898) (lf 7852679251) (lf 7852679251))) (node (node (lf 1677910037) (lf 3449251) (lf 7231925408891845099558) (lf 1677910037)) (node (lf 102816351084699) (lf 7896107267041817853976) (lf 102816351084699) (lf 102816351084699)) (node (lf 12839492374438441861196) (lf 7896125307828606435400) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8255332443) (lf 1062972121162809418) (lf 8255332443) (lf 8255332443))) (node (node (lf 2214830097) (lf 12080930868) (lf 7453367414664683094076) (lf 2214830097)) (node (lf 15369609413) (lf 112158239719452) (lf 15369609413) (lf 15369609413)) (node (lf 7047258149) (lf 107764957872136) (lf 7047258149) (lf 7047258149)) (node (lf 2023647) (lf 882798990016725000) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248952513) (lf 720904) (lf 77978150488493595035746308)) (node (lf 417827) (lf 15033720928) (lf 990895278289256508) (lf 417827)) (node (lf 8486466157489704943750) (lf 105564793733166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798631) (lf 122604942032908) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624369291) (lf 3277107) (lf 134149814779916) (lf 13624369291)) (node (lf 1581201) (lf 1135024766928781398) (lf 15838576728) (lf 1581201)) (node (lf 130305886871693) (lf 138552156323916) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091597) (lf 12818513956) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161207443) (lf 3244381) (lf 945853783786012708) (lf 14161207443)) (node (lf 3691307031) (lf 117657945423896) (lf 3691307031) (lf 3691307031)) (node (lf 1108007568553951430) (lf 8855401024664405458996) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13724936103172250681444) (lf 990896933999181884) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 6107389979) (lf 918841536031588368) (lf 103365502009386) (lf 6107389979)) (node (lf 11658900734477227950108) (lf 8855446045267516456984) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1843423) (lf 8265123241897275113548) (lf 1843423) (lf 1843423)) (node (lf 68727329366077) (lf 16375513183) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 872488965) (lf 3260681) (lf 882782497342259212) (lf 872488965)) (node (lf 10847144912192639614982) (lf 900818886352863267) (lf 909834882774548548) (lf 10847144912192639614982)) (node (lf 127556839325892) (lf 117659824472116) (lf 127556839325892) (lf 127556839325892)) (node (lf 13282196226605860044900) (lf 1004423672578670604) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 918813498284261508) (lf 3408193) (lf 1098959680723779604) (lf 918813498284261508)) (node (lf 102816619602099) (lf 8264825971336519286800) (lf 102816619602099) (lf 102816619602099)) (node (lf 12322920488879339913230) (lf 16107110512) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194347) (lf 122606687289382) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268876947) (lf 3342691) (lf 1044942872669356068) (lf 10268876947)) (node (lf 3691421721) (lf 7600869289869380583448) (lf 3691421721) (lf 3691421721)) (node (lf 12691792317210438467608) (lf 7896125297933001785398) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8121147495) (lf 1004423676336767044) (lf 8121147495) (lf 8121147495))) (node (node (lf 51131384569877) (lf 918841536568459288) (lf 9002857882564526833714) (lf 51131384569877)) (node (lf 1581247) (lf 15033171996) (lf 1581247) (lf 1581247)) (node (lf 843877) (lf 9298167937122211463254) (lf 843877) (lf 843877)) (node (lf 141304224653533) (lf 1062972122370768988) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1543577607) (lf 3375389) (lf 7305757406889440149516) (lf 1543577607)) (node (lf 10994736881380117200906) (lf 981886984287633466) (lf 8707908145663846449220) (lf 10994736881380117200906)) (node (lf 129206509478091) (lf 109963645616186) (lf 129206509478091) (lf 129206509478091)) (node (lf 7449960523) (lf 909832138022010900) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731956871) (lf 3490121) (lf 9002857866071852417044) (lf 9731956871)) (node (lf 3557187605) (lf 7379508356586416799760) (lf 3557187605) (lf 3557187605)) (node (lf 14430134419) (lf 1008901982096457774) (lf 14430134419) (lf 14430134419)) (node (lf 1657395039200723048) (lf 1062972119015325738) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10268893331) (lf 3457393) (lf 15570108452) (lf 10268893331)) (node (lf 33539064487979) (lf 8855274908481676066840) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 8265042170506912530496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8121147481) (lf 1044943978019749958) (lf 8121147481) (lf 8121147481))) (node (node (lf 1826977) (lf 105564055535644) (lf 11946098738) (lf 1826977)) (node (lf 1630403) (lf 102262634922012) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 122609640030271) (lf 1892547) (lf 1892547)) (node (lf 909407) (lf 990873288056143880) (lf 909407) (lf 909407)))) (node (node (node (lf 9740205143286557491204) (lf 3211559) (lf 9002893890470824935436) (lf 9740205143286557491204)) (node (lf 11142328850567594852390) (lf 1135017070347386952) (lf 13556711498) (lf 11142328850567594852390)) (node (lf 42336231399437) (lf 12885884992) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930667) (lf 105014769303588) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1224996691971768328) (lf 3227987) (lf 1062930883168370708) (lf 1224996691971768328)) (node (lf 64325524299797) (lf 864774695634042904) (lf 64325524299797) (lf 64325524299797)) (node (lf 134155184259220) (lf 8265006135112823734324) (lf 134155184259220) (lf 134155184259220)) (node (lf 8255332403) (lf 122607492595762) (lf 8255332403) (lf 8255332403))) (node (node (lf 48929945329673) (lf 3375485) (lf 103365233573926) (lf 48929945329673)) (node (lf 9224227824150620029098) (lf 7600977376260437671960) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305051) (lf 927851482454802504) (lf 15101305051) (lf 15101305051)) (node (lf 16980599019) (lf 14093639762) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362346521) (lf 12482723875) (lf 8117450201319434911804) (lf 4362346521)) (node (lf 47834058006599) (lf 981902372551442460) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 111063492804616) (lf 7852564549) (lf 7852564549)) (node (lf 9445859000902036996286) (lf 11945787400) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 16375513096) (lf 1335429)) (node (lf 1315079680977813508) (lf 1335416) (lf 8560280145480326545468) (lf 1315079680977813508)) (node (lf 40136939708425) (lf 117659421818926) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 1004400582834143244) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559947) (lf 3277113) (lf 990868890010189836) (lf 15944059559947)) (node (lf 131954281660560) (lf 1080987068958376032) (lf 134155183489116) (lf 131954281660560)) (node (lf 130306960629901) (lf 13825409102) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218402152652) (lf 127556167467044) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 7748434236364146507923) (lf 3318163) (lf 882808885621522468) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 10201530392) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 9298239976024551850036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13724936101522781798452) (lf 1004411581708681284) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14698111115) (lf 10200834072) (lf 9002902914162754109482) (lf 14698111115)) (node (lf 139101174472885) (lf 9298239960631389061144) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 9298167931624653324364) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672658419772) (lf 1004423677276291154) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1409392645) (lf 3244301) (lf 945832893064970252) (lf 1409392645)) (node (lf 12282290311) (lf 864791194952532022) (lf 115461874925636) (lf 12282290311)) (node (lf 1663051) (lf 12080578612) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028488) (lf 1099000914021089292) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 112159850864772) (lf 3547567) (lf 7231925398996240449556) (lf 112159850864772)) (node (lf 133603213615283) (lf 98965710602256) (lf 133603213615283) (lf 133603213615283)) (node (lf 999912930287337614) (lf 6862999539014284247086) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943791) (lf 882810541734133802) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147957909) (lf 3309929) (lf 13288128548) (lf 12147957909)) (node (lf 8120623129) (lf 8855247886883911794712) (lf 8120623129) (lf 8120623129)) (node (lf 67626206978123) (lf 1008906380142968886) (lf 67626206978123) (lf 67626206978123)) (node (lf 7986896951) (lf 1098986074036666436) (lf 7986896951) (lf 7986896951))) (node (node (lf 85837127663781805736280084) (lf 981891931351760920) (lf 7748515314347014651954) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 927837185984806940) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1008926171352268890) (lf 942183) (lf 942183)) (node (lf 139104664395965) (lf 1099008064269221996) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 846753701665669132) (lf 11208351879)) (node (lf 129204361715851) (lf 107215269593152) (lf 9002920943954426413126) (lf 129204361715851)) (node (lf 129206375243915) (lf 119859250413626) (lf 129206375243915) (lf 129206375243915)) (node (lf 7181262891) (lf 9932890132) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 3260747) (lf 8560172037099036901396) (lf 13892706443)) (node (lf 64325524299827) (lf 8265006115321614434320) (lf 64325524299827) (lf 64325524299827)) (node (lf 14832787653) (lf 7379517383576880857140) (lf 14832787653) (lf 14832787653)) (node (lf 16175194345) (lf 882810542271004722) (lf 16175194345) (lf 16175194345))) (node (node (lf 12282159251) (lf 3178869) (lf 120952453791780) (lf 12282159251)) (node (lf 67623924883483) (lf 7600923333064909127704) (lf 67623924883483) (lf 67623924883483)) (node (lf 53332555816989) (lf 927847084408291392) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121131097) (lf 13557555274) (lf 8121131097) (lf 8121131097))) (node (node (lf 1826971) (lf 119857706909724) (lf 134152364916786) (lf 1826971)) (node (lf 11953940561512800755778) (lf 918844280247222300) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1925283) (lf 122604941836296) (lf 1925283) (lf 1925283)) (node (lf 2105583) (lf 107756703219720) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2885787659) (lf 3326247) (lf 9002902897670079692812) (lf 2885787659)) (node (lf 11745452175) (lf 1008918479804039244) (lf 134153975529546) (lf 11745452175)) (node (lf 59929625468997) (lf 117661166649416) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930637) (lf 122608163455012) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1204243) (lf 3359063) (lf 882796790993436708) (lf 1204243)) (node (lf 134702322573461) (lf 1008889885857382424) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 7527172400960118521908) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 1062954527366152242) (lf 16443662547) (lf 16443662547))) (node (node (lf 87971199107220) (lf 3539325) (lf 107763280150566) (lf 87971199107220)) (node (lf 1548349) (lf 8855355973274968883224) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 9298122893429356281928) (lf 16980353243) (lf 16980353243)) (node (lf 16846315707) (lf 778328) (lf 16846315707) (lf 16846315707))) (node (node (lf 6510092321) (lf 13087801408) (lf 7453376421863937851452) (lf 6510092321)) (node (lf 98531217821732469624815622) (lf 1008926169741606940) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 115461539381256) (lf 16443580645) (lf 16443580645)) (node (lf 8658067553) (lf 103359999082504) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 286725) (lf 8657969249) (lf 1044942872669356040) (lf 286725)) (node (lf 15100813457) (lf 13690830883) (lf 8707773033276978577468) (lf 15100813457)) (node (lf 118210990497927) (lf 123153356161052) (lf 118210990497927) (lf 118210990497927)) (node (lf 1099008067021611204) (lf 127556167467016) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 9597722763) (lf 3326251) (lf 8707773006888699510796) (lf 9597722763)) (node (lf 131403384971407) (lf 1008919579315667022) (lf 9003074068540780544074) (lf 131403384971407)) (node (lf 12249124504285601153036) (lf 138551887888456) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13429788191944845590604) (lf 111063492804644) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5570453523) (lf 3277145) (lf 891806189405683748) (lf 5570453523)) (node (lf 134152566751380) (lf 98966247473176) (lf 134152566751380) (lf 134152566751380)) (node (lf 48934106488855) (lf 8855337974269622157364) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315699) (lf 1004410481660166204) (lf 16846315699) (lf 16846315699))) (node (node (lf 10738671764) (lf 3473791) (lf 115459861659686) (lf 10738671764)) (node (lf 68723570860085) (lf 8043744270026546003992) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353229) (lf 9298167929425630068808) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 15570821224) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597575) (lf 3293443) (lf 7231790286609372577804) (lf 1597575)) (node (lf 1368103) (lf 16912449603) (lf 7453376426261984362564) (lf 1368103)) (node (lf 48933166948361) (lf 138550143057966) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 909832137485139980) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143932933) (lf 3473723) (lf 801722100888141844) (lf 42333143932933)) (node (lf 63225878454323) (lf 131954482544752) (lf 1098999263142838360) (lf 63225878454323)) (node (lf 8707854107422429315212) (lf 138552827412566) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211051) (lf 1004400584578973734) (lf 7584211051) (lf 7584211051))) (node (node (lf 83417800140907063963435012) (lf 3490145) (lf 1062952873400696868) (lf 83417800140907063963435012)) (node (lf 135801968320663) (lf 7600842268271616311320) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106505241) (lf 7600923349557583544374) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980549861) (lf 14966882372) (lf 16980549861) (lf 16980549861))) (node (node (lf 33537051025421) (lf 878301993096364056) (lf 127554758180906) (lf 33537051025421)) (node (lf 138551150198964) (lf 12482723868) (lf 138551150198964) (lf 138551150198964)) (node (lf 12987084341976450695200) (lf 9298167932724164952142) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245789) (lf 1099000918718709842) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 4630814725) (lf 3490065) (lf 6936777489418304241676) (lf 4630814725)) (node (lf 1900710) (lf 1008913531129298998) (lf 134153572876356) (lf 1900710)) (node (lf 50033081278475) (lf 112162400469046) (lf 50033081278475) (lf 50033081278475)) (node (lf 15638241481) (lf 1004400583371014164) (lf 15638241481) (lf 15638241481))) (node (node (lf 5301739535) (lf 3293509) (lf 8560090972305744085012) (lf 5301739535)) (node (lf 8929061901273753084066) (lf 112159850332176) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 63227757748243) (lf 7084369475098456277038) (lf 63227757748243) (lf 63227757748243)) (node (lf 1974385) (lf 12819185706) (lf 1974385) (lf 1974385))) (node (node (lf 1677910023) (lf 3260781) (lf 1098987168514752548) (lf 1677910023)) (node (lf 1405158271735988248) (lf 7527091320773662916632) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 104576584825608357357895706) (lf 9298059835337991585850) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 13288333382) (lf 16577781975) (lf 16577781975))) (node (node (lf 188431) (lf 89620399194136) (lf 7453376416366379712562) (lf 188431)) (node (lf 1153027620231151776) (lf 981883680853491740) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1892581) (lf 9298240000213807661152) (lf 1892581) (lf 1892581)) (node (lf 9445872513899808129212) (lf 9395339272) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 891803995751956615) (lf 3178789) (lf 7453367388276404027404) (lf 891803995751956615)) (node (lf 1053944578863022218) (lf 981894683016511560) (lf 129755660517446) (lf 1053944578863022218)) (node (lf 8043708269824413548682) (lf 109964048269376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943819) (lf 990896931314827284) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 3359055) (lf 9932832788) (lf 1187857)) (node (lf 4094074901) (lf 8043708236831480463376) (lf 4094074901) (lf 4094074901)) (node (lf 16443400341) (lf 7379535397975390371892) (lf 16443400341) (lf 16443400341)) (node (lf 1153054011731837160) (lf 1004413779524010034) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7896026202252887867526) (lf 3252619) (lf 1062977062656868388) (lf 7896026202252887867526)) (node (lf 138001394393267) (lf 9298023787849274884120) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555702301) (lf 9298167925027583557696) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615731) (lf 1004423676739420234) (lf 8389615731) (lf 8389615731))) (node (node (lf 8191210140627507527822) (lf 11678277678) (lf 1098976173398622258) (lf 8191210140627507527822)) (node (lf 13758963909) (lf 1135017065582231580) (lf 13758963909) (lf 13758963909)) (node (lf 7315726437) (lf 105014769303560) (lf 7315726437) (lf 7315726437)) (node (lf 2056415) (lf 127550328438792) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 548871) (lf 17249050849) (lf 1098987168514752520) (lf 548871)) (node (lf 303139) (lf 14362632278) (lf 127555966140476) (lf 303139)) (node (lf 7896134315035445444742) (lf 98967723868206) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7047274567) (lf 860268902083624972) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3522863) (lf 120955675049996) (lf 11476787339)) (node (lf 1974447) (lf 1008923977362178134) (lf 134154512400466) (lf 1974447)) (node (lf 112713566560397) (lf 123158993305676) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 1826852) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013707411) (lf 3490139) (lf 891810587452260388) (lf 12013707411)) (node (lf 3691405351) (lf 109961363914776) (lf 3691405351) (lf 3691405351)) (node (lf 135804116164807) (lf 8855355988668131672116) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867123) (lf 12819333180) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6107144219) (lf 878285499884830736) (lf 134151559610406) (lf 6107144219)) (node (lf 68723839311901) (lf 8265123213309972791320) (lf 68723839311901) (lf 68723839311901)) (node (lf 778331) (lf 8043744298613848326220) (lf 778331) (lf 778331)) (node (lf 68727732019293) (lf 15838576735) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 1597587) (lf 3178761) (lf 666609716570521612) (lf 1597587)) (node (lf 10846928735012479320070) (lf 1080959575597105187) (lf 9002902928456405270596) (lf 10846928735012479320070)) (node (lf 128106595147973) (lf 109963242962996) (lf 128106595147973) (lf 128106595147973)) (node (lf 66528037642341) (lf 14966423564) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112709673787531) (lf 3277117) (lf 945837291111481364) (lf 112709673787531)) (node (lf 92487031319406406334308386) (lf 6641512492847125954576) (lf 9003074085033454960744) (lf 92487031319406406334308386)) (node (lf 43435743043599) (lf 131956428636256) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960527) (lf 12819152934) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182836931262867980292) (lf 3195235) (lf 13153894436) (lf 10182836931262867980292)) (node (lf 1107989974220062870) (lf 7084360455804573614104) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526963769369) (lf 864791192066850870) (lf 66526963769369) (lf 66526963769369)) (node (lf 1135041812513980596) (lf 107764958036036) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 51129505521685) (lf 900803493189935128) (lf 846774592386596914) (lf 51129505521685)) (node (lf 516155) (lf 13825064988) (lf 516155) (lf 516155)) (node (lf 1153045214564941984) (lf 9298140915524447191126) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304224719085) (lf 129757338239064) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 107762072780933) (lf 3277077) (lf 801717705391882252) (lf 107762072780933)) (node (lf 10994520702000933650442) (lf 1135014320695902262) (lf 1062957271447437380) (lf 10994520702000933650442)) (node (lf 99740291233316286277107722) (lf 12214796342) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255283307) (lf 1004410478975811604) (lf 8255283307) (lf 8255283307))) (node (node (lf 5301723143) (lf 3260743) (lf 103364025614356) (lf 5301723143)) (node (lf 1482805) (lf 131951059927056) (lf 1482805) (lf 1482805)) (node (lf 12470512453668770955282) (lf 9298023799943902789678) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13577380161132323242088) (lf 105014769680426) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5838659603) (lf 3375473) (lf 14093533220) (lf 5838659603)) (node (lf 1405189058732671000) (lf 819738703118647320) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 8191345281055680184474) (lf 1080966173204283450) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8121147509) (lf 108864469663814) (lf 8121147509) (lf 8121147509))) (node (node (lf 1319063) (lf 548892) (lf 9002902918560800620594) (lf 1319063)) (node (lf 614467) (lf 100063611633692) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 12818571300) (lf 1876131) (lf 1876131)) (node (lf 1056863) (lf 801722100888010760) (lf 1056863) (lf 1056863)))) (node (node (node (lf 9739988966106397196292) (lf 3309861) (lf 8117450174931155845132) (lf 9739988966106397196292)) (node (lf 61026049810471) (lf 109959216431139) (lf 1098987168514900038) (lf 61026049810471)) (node (lf 1679437) (lf 119859653066816) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 1098983322371915796) (lf 15772246187) (lf 15772246187))) (node (node (lf 1224988445433233416) (lf 3490127) (lf 134150351650836) (lf 1224988445433233416)) (node (lf 7852171285) (lf 810731499300290584) (lf 7852171285) (lf 7852171285)) (node (lf 16443285653) (lf 7379562419573154644020) (lf 16443285653) (lf 16443285653)) (node (lf 7852679219) (lf 945860937054306354) (lf 7852679219) (lf 7852679219))) (node (node (lf 1677910025) (lf 3506553) (lf 97867675353126) (lf 1677910025)) (node (lf 138001260109995) (lf 8043681219631762702360) (lf 138001260109995) (lf 138001260109995)) (node (lf 12839366271999406604316) (lf 8043699260418551283784) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8255332411) (lf 1098989372571549770) (lf 8255332411) (lf 8255332411))) (node (node (lf 4362346525) (lf 12080144436) (lf 107764756545596) (lf 4362346525)) (node (lf 13758931077) (lf 981897974504865820) (lf 13758931077) (lf 13758931077)) (node (lf 7852630117) (lf 122608700391432) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 11408850952) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1106053) (lf 17248821441) (lf 14764703752) (lf 1106053)) (node (lf 1368227) (lf 15033983072) (lf 1044938474623008828) (lf 1368227)) (node (lf 1646665) (lf 109962840309806) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1004393985764278284) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624500363) (lf 3309875) (lf 945832893468000268) (lf 13624500363)) (node (lf 1974465) (lf 1008926174237950042) (lf 16375513176) (lf 1974465)) (node (lf 130306960629957) (lf 119860592590926) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 14965997604) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013756563) (lf 3277149) (lf 97862440861732) (lf 12013756563)) (node (lf 7986405415) (lf 119856968712216) (lf 7986405415) (lf 7986405415)) (node (lf 999917328870719638) (lf 9298122882434240004148) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676557187077582389300) (lf 1004423675799896124) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12550627475) (lf 1008913528579162128) (lf 846770194340085802) (lf 12550627475)) (node (lf 106115557187765) (lf 1008889887468552216) (lf 106115557187765) (lf 106115557187765)) (node (lf 1827035) (lf 981896877006602316) (lf 1827035) (lf 1827035)) (node (lf 68727329235005) (lf 16376389748) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1409359877) (lf 3293449) (lf 891789696731217932) (lf 1409359877)) (node (lf 12282355879) (lf 900827139937992756) (lf 8117477227315245695044) (lf 12282355879)) (node (lf 127556839325892) (lf 119858847760436) (lf 127556839325892) (lf 127556839325892)) (node (lf 13282160193960349040712) (lf 1044940126306500620) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 918813498284261508) (lf 3473729) (lf 91269397528596) (lf 918813498284261508)) (node (lf 100617462112403) (lf 8855121781696298680336) (lf 100617462112403) (lf 100617462112403)) (node (lf 131405532717255) (lf 138554572243056) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194343) (lf 1004423674323501094) (lf 16175194343) (lf 16175194343))) (node (node (lf 12147925139) (lf 3178857) (lf 1062957271447273508) (lf 12147925139)) (node (lf 8120623157) (lf 7896017195049270280216) (lf 8120623157) (lf 8120623157)) (node (lf 12691900403601495359512) (lf 918834387595395126) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8121147479) (lf 1044942878508122180) (lf 8121147479) (lf 8121147479))) (node (node (lf 51131384569869) (lf 927848735823216664) (lf 7305793456577180106802) (lf 51131384569869)) (node (lf 1564859) (lf 16107044892) (lf 1564859) (lf 1564859)) (node (lf 876645) (lf 1080981566367072342) (lf 876645) (lf 876645)) (node (lf 141304224653501) (lf 1098999268176199772) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2617319431) (lf 3391773) (lf 7453331359479384997900) (lf 2617319431)) (node (lf 90068884532267569981440010) (lf 1008913531397734458) (lf 9003056050843736145988) (lf 90068884532267569981440010)) (node (lf 113813212455051) (lf 112162668904506) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960491) (lf 1004413777510744084) (lf 7449960491) (lf 7449960491))) (node (node (lf 11745239183) (lf 3162443) (lf 7305793440084505690132) (lf 11745239183)) (node (lf 7852171315) (lf 8264952072126085890064) (lf 7852171315) (lf 7852171315)) (node (lf 16309248211) (lf 1080959576134516782) (lf 16309248211) (lf 16309248211)) (node (lf 1657395039200706664) (lf 1098983323848310826) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 10268893319) (lf 3482023) (lf 15838576676) (lf 10268893319)) (node (lf 67624059232299) (lf 9297996766251510611992) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810525) (lf 900825486644019264) (lf 1810525) (lf 1810525)) (node (lf 8658034805) (lf 1062958376529264710) (lf 8658034805) (lf 8658034805))) (node (node (lf 1269911) (lf 109964249595932) (lf 120958225186866) (lf 1269911)) (node (lf 1663171) (lf 981890277923356700) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 14965997631) (lf 1892515) (lf 1892515)) (node (lf 115457138689183988937637950) (lf 91262015537160) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9740205143287027277830) (lf 3227943) (lf 7453376395475658784780) (lf 9740205143287027277830)) (node (lf 11142328850567594852366) (lf 927853686511222860) (lf 120959835799626) (lf 11142328850567594852366)) (node (lf 59929625469003) (lf 138551351017536) (lf 59929625469003) (lf 59929625469003)) (node (lf 68726792478797) (lf 105015306240036) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956877) (lf 3277139) (lf 1098959680724205588) (lf 9731956877)) (node (lf 64324987297813) (lf 900803493189877784) (lf 64324987297813) (lf 64324987297813)) (node (lf 134154513055892) (lf 8855301945472603127860) (lf 134154513055892) (lf 134154513055892)) (node (lf 7718199347) (lf 990896933328093234) (lf 7718199347) (lf 7718199347))) (node (node (lf 5972893717) (lf 3391869) (lf 8117414160427787976742) (lf 5972893717)) (node (lf 9224227824150620029082) (lf 7896125281440327368728) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890977997) (lf 8043744296414825070664) (lf 123709890977997) (lf 123709890977997)) (node (lf 16980599003) (lf 14966997074) (lf 16980599003) (lf 16980599003))) (node (node (lf 6509830169) (lf 12483584058) (lf 8560172059089269456956) (lf 6509830169)) (node (lf 47834057990151) (lf 1008923970718318620) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 1564680) (lf 7852564517) (lf 7852564517)) (node (lf 2105473) (lf 1044932977064558600) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 127550328864776) (lf 1597573)) (node (lf 1315106070263537698) (lf 983107) (lf 8707854098070271393852) (lf 1315106070263537698)) (node (lf 57730333745223) (lf 119858445107246) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 882810539720867852) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932939) (lf 3309881) (lf 1062926485121859596) (lf 42333143932939)) (node (lf 1466419) (lf 123156242038880) (lf 129757942218856) (lf 1466419)) (node (lf 1062970472097464516) (lf 138552290541646) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135039063399416012) (lf 129755190755364) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1220629) (lf 3375457) (lf 12616957988) (lf 1220629)) (node (lf 65424633258007) (lf 138548666662936) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348809) (lf 7084387493895012302902) (lf 53332287348809) (lf 53332287348809)) (node (lf 13724936103172250566708) (lf 1004413780731969604) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14698373275) (lf 10939990040) (lf 111062083518506) (lf 14698373275)) (node (lf 105565801365684) (lf 1134990677303558168) (lf 105565801365684) (lf 105565801365684)) (node (lf 70925010313305) (lf 1080976068808933452) (lf 70925010313305) (lf 70925010313305)) (node (lf 114852675792889672658288700) (lf 1044950575089516626) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483134469) (lf 3293453) (lf 76971719819276) (lf 2483134469)) (node (lf 15503646887) (lf 878307492667850806) (lf 13154058308) (lf 15503646887)) (node (lf 50033081294923) (lf 138550545711156) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789404873) (lf 105013292859412) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1171471) (lf 3178821) (lf 7305712375291212873748) (lf 1171471)) (node (lf 102816619585683) (lf 100065222246416) (lf 102816619585683) (lf 102816619585683)) (node (lf 1071978770998050958) (lf 7084360467899201519662) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 1004410480452206634) (lf 16040911055) (lf 16040911055))) (node (node (lf 12147925125) (lf 3342697) (lf 945864778902454308) (lf 12147925125)) (node (lf 4362510361) (lf 810731503863889944) (lf 4362510361) (lf 4362510361)) (node (lf 51133398212635) (lf 1080963974181027894) (lf 51133398212635) (lf 51133398212635)) (node (lf 7986798647) (lf 1099000917779185732) (lf 7986798647) (lf 7986798647))) (node (node (lf 85837127663781805736280076) (lf 1008895936929988632) (lf 882803389405626418) (lf 85837127663781805736280076)) (node (lf 11806492703664705601568) (lf 819754091852234780) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 9298167939321234718810) (lf 942187) (lf 942187)) (node (lf 139104127525053) (lf 666609712007053320) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355835527) (lf 3408159) (lf 8560136003903971360780) (lf 13355835527)) (node (lf 129205167022219) (lf 918844286085726280) (lf 115462009143366) (lf 129205167022219)) (node (lf 129207314800843) (lf 123157785346106) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 14966489108) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222791) (lf 3293515) (lf 7453376399873705295892) (lf 11745222791)) (node (lf 29140480991253) (lf 864770301345923088) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443482323) (lf 8264961099116549947444) (lf 16443482323) (lf 16443482323)) (node (lf 141303419347177) (lf 1004410480989077554) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14429642899) (lf 3195253) (lf 127550328864804) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 7896071238244798824472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605901) (lf 963875881427320896) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034793) (lf 13556768842) (lf 8658034793) (lf 8658034793))) (node (node (lf 1237135) (lf 123156241842204) (lf 9002956961756329164850) (lf 1237135)) (node (lf 11953832472922519257092) (lf 963880277192015900) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1990851) (lf 122605478772744) (lf 1990851) (lf 1990851)) (node (lf 2105567) (lf 108856349065224) (lf 2105567) (lf 2105567)))) (node (node (node (lf 5033271307) (lf 3162411) (lf 111060070252556) (lf 5033271307)) (node (lf 16040452267) (lf 1080976073842098252) (lf 8707809069770579001418) (lf 16040452267)) (node (lf 51132458639373) (lf 119860189937736) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824881924623630630988) (lf 107764957872164) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1543675923) (lf 3424599) (lf 891803990382395428) (lf 1543675923)) (node (lf 134702859460757) (lf 1080947480969052184) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106587207) (lf 7600959377255090946100) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662515) (lf 1062972119552196658) (lf 16443662515) (lf 16443662515))) (node (node (lf 87971199107220) (lf 3359103) (lf 8707745999584586399782) (lf 87971199107220)) (node (lf 35738222026805) (lf 918817894920978456) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766861) (lf 8265123239698251857992) (lf 139103053766861) (lf 139103053766861)) (node (lf 16846250203) (lf 1826904) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805780625) (lf 13422362659) (lf 108864268189756) (lf 10805780625)) (node (lf 118211393167559) (lf 1080983764853276700) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241477) (lf 122609640030216) (lf 15638241477) (lf 15638241477)) (node (lf 8658067521) (lf 990895278289027080) (lf 8658067521) (lf 8658067521)))))))
set_option maxRecDepth 524288 in
private def p37721 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13da9e7d3cf177135266af83811a914f4e2c6880b0b4a4d2c1df53d187ae19bc2f153cf98ea0e0463153cd80924c029e5c5950406203c2d74377876e0dda9e4c2030b5d221e4588886a78f0b34018825903360de29e2c7dd0cbe1f1a9e1c6270c461fd2158c21505614f063bc8376a68720349a153bf90220f1a9dec60f00b218e49ddc075277324f441bc91d106d4ede0ff8184a5db0ed4100839d078d22269768888a76b031413c46158c2a1bc418e85c5046a20b449a4379876e0de29d9c3b70ef20de29d8c66f012e099a9d7c7f90e221e7a851c5eb0c71093e109807d049d421e36086bd0bc514de27f8536a10b084c03e82548b67204c2d950738a6235e2837c5290a46149c6c24ce382f605cc8174b3f967e338c83784732145338e59f8ce308e241ca67cc4290bd60f8a671c477167f421c842847d20cd2cb65a18b2d167e336c1a28ce2967f0ce419e8cf8965b2d0c59f8b2d06762cba9d6c7fb0f3d4eae0ad8518a4a711e423a9252a75301041f253a7839a075c0bf53a58426021412a53a38dfa13ca1f2c5f107c9207624085f10ca60f2c109807d00822072463c91d118d4e860e681d703094e7e081804305ee4c5c9ced30d0259214648e8850a7371b9436e87f4a73318043dd872ea72f2324429c8b110a54e562e885d30f0924c62e485cb0f09220e1da881704120f1a422c8170b61062640887c6829b07ec403858d0d5a0ecc0628353123e24944c0895710ba22244bf884512aa4e4c13c80f101e61b4c36a82490c22015c03e80350ca6179c12a8885110624744b38827126221dc00a85c5046a053439e81cb0fae06243b28378a7271ab41d980c504ed25464bb897912a14e462c688070b4d4e3e2f787950d0d4e362f98653042601f4997825325ce219a9c5c3d50b36166420a5387902e4e1a9c4c08504a522464b88890a70f165410485b2a70b07fc9c1c0d901f5061e0c392450bea4a8a0c3c5ef0be2491a0c1c183039e061a9c0c11b09b54dfe41888c0a6fb00ec1f0537b87aa017c0718414a6f348fc23e9290a6ef00c496282c306594dd691f848121194dce0468466a6e32604444536f83a6079407d536d8b1a169c0dd936b92424da64bc8856a6cf08049b2c15b03094d8e403858d0d5612d436a92ed11cd4d863ba87730bc54d7e2ae8c8c817b199c36240b98172006405e5359811a11a293dd27b248a4d64918527ba4f611d42399092a4f749ec240907ea6bb0714078535b831e151a9acc47b08e641a225fc59b01c612fa9abc08d08d54d563bd84d70aa14d4e801901b09023f1a9a8d351248a11fc849535188fa120c834534fa11e4a6c2409240a69b17ec331869ca69722e4493c929124d4d260ac820103094d1e3b8819506bd4d161db878126871ad43fa5341809a0fc299fc70902360b22999c5c526661a1a111c5ed04454cf630b805b07f94be6039893990d220c64b9883090432304410893925f14cee3bc87f4a67320343e05337928a21aa99ac79309061a1a1eec3cb07b94cce4a0897112594cc63c9871ca65f083c01f8224a65b1944341532b841e0bcc112532987960f92993c6530d054c963ca8684a647230c4a2c96712894c8617987950e3920a6463882910ff21bc1104825904a258438e481d84aa21fc40e88bf07c94c7e3a581650659235e46b8971117d4c760d980aca637235c4b88866a633040c09753178bee0bdc11253158e96059428c531383e2072c2d2885d1302247a988c3d10dda040c267530f825e4c36436884f929a213a985c1cb121625e442f5309815a4c1e46b897110754c1602583f0a6071ddc2a85301811602ca97ec5950b651a261eb92fc8d0b1a242db8684a5ff194423b8686a5fb19bc04b8468a5f717a44188837104220a44af893d0e364be62de8638a5ef1e041ba52f38b7618da003c007000a4bca97ac08b04f60992974c1410052042c07c80b28217043408581e690e74ba443944bf8d8612fa3e5c59b0d86130a3e4c7c90fb21f2a960c21b05fa4b02979c6ef05614bc60ac817c90fb166c25f482d905a21f2468c91d11a14b5e96b887ea5df1f5c36a897f25db26044a752eb92e2235a465c81d11954ba64b88936a5cf25c443f52e5919a2362966c6532599228641688a091ef209447b52e38c1e0fea970c63925bf208449c52dd8c7216f438a4895904a2252466c8211199002607380390066002496980b30116442296dc8db12ce23d2004c0c5018e039c00492d2a59b25043434009807200cc004800700064b3405e865d08de094c22688df11094b6646b92d792e2250296ac7fb0da921d64b98874a5a700e401a903a91bf20a446f52d192e221ca449c893259f259c44152cd816602348a452cb81ea4b2649292c792ae2112351c15f02c600c234fc6a30b921a7a962c16102ba00c2697c15702aa00c25a7c0c501e50efe1d683be96872d3c6978343066e2d0a697cb4f1a5e0cd45b24b4f86820ccc19f8b4e850b085c1428260a58711f480b52c1821e1bfc16452bf96fe366c2918d92a57b12048f64221841e088295cc2170ba60b0412152b7a5724ada95dd2bb05a20b9488952bba35a0b4c88f52b7a56e44a416991b4a5730ba416882e522354ade16b82ed22154ad602e806103cd4ace0ac818287bf0f2c1ef52b1806e00f40218fc0a54b4ac484f847f25494ac6240847d2139) (ReplayFast.packedGroup 6 0x114c2a9545b8f7613eaa2cc5f328af5004a2ad3370d0d514e22b8098a8a3114c25f544fa6e209daa26c9590da9512e2c085b0a893067c3c185528f9b0ffc25e46d787fe13043f5851a8da31b5c3e686d0a88f07bca22c809077d510e3d087d10da5510610392fca87f211c45c543d90160efaa1dc6970e4e1f02a1cd36b037d50de493888ca86b202c1df934b0b4d50ce0108266a863031c259542f92aa1b52a16c08d017550ae0df936b0b4d50a63bb855292b722ec4ad5427840e16c2a12c2070b5d508ea0f85a8a843169ca0fc92712b150769cf80f2a837239c42154198d6609e2a0bc8f7118950563b48544a82711d4897541183be0612a07c7a1281b2584490540ba806502696480f2a80f080c97e5405918e21829edc82b123d4f1e047809710f94ef64138860a5974b2ca0153b5839624ca9d4c0f10da64e7e424895aa71317d49fb537d8d721b9a9bbc3ff0a354db606380f2a6b71ff49a8c5690b494d3e455892aa687046c38482caa66b1e7c2f787a0829b0edc0a6533184364f1a974c04925d14cae02480b2a6430ee49bb53138b1a4c4a96ec5e925b918561088614a62f108c9de52f583e24db2971c5ef2661494e2fb932099f317bc99a498ba6a24d3a2d7c5950b5d262623d9252930f12049d44985807633e24c1c7752685260610b93da92f30ecc9da48458b2a21124bbc20f273d0f961e583e492e70f2c9be49718cba4e224b6c58f26b5259e1e692e292af010c98b49298bee4caa111c20f0445247610c92f4855b0854156421d841e087213bc3b304ed0946109825084ab084c12a42578426095a129c21304a511461e78450921f07e45a745a78b1a169a1fec3cd07f908d61088234846308441184233842208ca117c211045d09e61d9827884e70ecc139444d879e113213ac3b304e9087e107821e844b083c11242b3842a0aca157c215055d0f861e583e0917b01141ef44cd87a213321fcc3cd07f10fee1e683fa89930f4426444cb87a2132a2a1c58f0a85151e2c785468967164c259484b917a212a45dc8bd117522ae45e88aa911f22f44474849917a21220e5c92903952166494885891cb24a447248ef925223ba46ac929121d211e4948846916324a446a401591620052438c8b110e121064588840907322c441c4827923a209a48cc91d123120fe48e883e91f3247447c495592ae2552476c95711d9222e4ab888a91ff25b447f410992f204224b0c97912ed242e4bc890a91c725e447148a592f22292496c981125920ae4c0882a9213260448448fd930223f2473c98111cd228e4c088a2929b25344b04917929a245a483c94d120d22be4a688ae913b253444e491592ce245246dc96711b522b64b388ac907b259c41e490592e6241244dc973113521964b88864903725c440d48f392e223ca3ebc9870fad25fe4c587d6926b260c3eb493393121f5a497c9850fad24b64bf87d68b8b24bc2e24865925a1712431c9350b89218649985c48397218c0e5485d90c2072a425c865039520ae42e81ca8213212c084401590560052413c8270029208e4118014903f207c00a481b9036005242bc1f10b1a169c490897910ae06340de89770ed61e7c48f898111460b8c1afc3af06bd0d861d783608a8b163c2a2450b8b22142a286c5910a1912c62c984b0896b164c25a444b879e112a227c3cf089d11261e78448899f0f4426745a58b1a16922d1c58d0b454fc610c93f0a7bf0edc9ef53038b2e4c0a2d9c5950b654efe1da93bea79316549e453c58fca4f129d5c59927554f4610c93d0a7830edc9e0540383f64e429d2c65d27494dce1eb9372a7031c249c0535787ae4d5aa00c5f3265d4d1e1d79346a6b30f5c9ac533d879a4cf29a0c3d326814c161e99304a6ab165c9aa52f7876e4bda144c3bb0511130e2cd84c284c30864130426584320992131c21904c50fc61e983f08a9b165c2a6446d87ae11b2233c3d708cd11961eb8464897b166c25e44bb8b3612ea260c59b09810cae1dc832a865f0ee4197433187720cc21bdc3b706f50dd61db837486e70edc1b94243842e090a133c21904cd0a160478284858b086c16242c984360b2226dc3d909b5104e1ea84128a3b166428e451b8b32146a28cc5990a310ca61dc8328865b0ee419642cd84360b32163c21b058d0b2e10d82ca84d30864134441587aa1052208c3d5082110361ea840c881f0f54207446987ae11a2235c3d708d514562cc85148a2f166428b43c7876a0f1a2aac5970aa915462cb85508a9f165c2a745538b2e154a2d6c5950b5916ae2ca85aa8b6316542d853eb87aa4faa9d8c21927614c562cc9314a67f086c99f531f87724c7a9ffc5fd0e5d217e42f81caa7fb01141f153fb82064f5a9fcc5d30e5d24064948900a7eb4fd438d53f78e360f8c9fac8c712c54fce08093d6a7e309f40478264a7df21444b153ed8d161a442f153eb80ca18a420a53e984361de43b982cca7cf037c06d803087c70f2c1f145af8b0616ba9f2c1ef07024f8e0c681bca7c307c449581bd10b722f442d53d383fa4f4a9efc77906e916a62c685a88d6b1adc35a85e2a7bb0ee40ac83289fab1d8c491896b92da25aa7e5d3dd1f9606d40db8fbe9f973f540d88fcaa7bb3f447e181b31ffd4f6e13d8262a11311cc2409088a7b31f6c3f187c0a7af0f2c022812d272e0f8a9eac3d907a6)) (q (ReplayFast.packedGroup 6 0x575e1db83b92bab046c38482ccaba7198c34c55d1928a1a02ae7c21d2b9b56e405555cb89360fc2ae4c003000a095444982b29a5b35a419e8d2c95bf253c36a4ad98d5a09d4447897e91170eac1dd83b502de05e456c833d199a222c56f4ad987560ee41dd83b5198e2b64445c0c52726222c42e55c7876e0eecad855c598ea0ce462755c3876e0eeca5453efa7de04b2ae0c6ff058d56fe1db83b5073d56f6a6980acab7701f405655b9907a21aaadbc66f04d156d621383e2ab670edc1da83a0ab63022c130530d825a4c3411155af8846183cad6c05907f956ae021812d2b534c3411250a38836183c85155a7808e50e2ad2c61d0825568e3ae8c3cab431bdc08384ccab3f05dc096559d844a566e38d9599929a21b21d1c7870745565e377871aab2b1eec1d055938d5a1b4a285c5290a1556461d7876b125950fe40481f9287d34265e18d090712339aac7c04710520f72a64c70729911e863b587a0ab1b010c10e558b8c0a4c12ac4c7210e4e421aac3c7db0a35561610385b2a9cb074443e54cd81a253323cdc79b29ca25eaa97c55b0ed21ff40f894af072254baac1c4252145560601c85f705da55fe03a957d92720892abdc057007601d49bf83deaaf3067c3c18550aa631ff4a9840d381a603540185577840653ee40794faaaeb06343b5835e908b082442255738ffa156c2d355718ab210fc93b54ef83f653baab7c3e709f155b60fd85a88a17052c39b850aa87317e41f147a3a81a1e8a839d2c500620adc196506f83e2063c2ae94390b492e266d98b9716e214945c44db3a0de41cc6d95561996232042988b18a50b4a14ab0556b8a5a14ac5805569836a06dc81755679b7232b42ae8bba9b73156c2b48bb29afb36e46be85211b02156c6c54d7d97be15a46be4db98a56147c6d6855b1b714a162969284aacb059428e55638ab62c0aa35c76928d55586aaf8d7b0a5e2db2aafc5210a462dca942c52b0a3e2e3291bcb3f131248dc2409284823314bc95f4115823204540f35283a506427c23a924eaabb19f465c4c038aca159c2ac8c02aab72c7c33e8b1aa54b134428a524da54a4932aacc2370511555e36180e30981514e06e9452aaab192c1235553859e54dc95b48a5914a22d2aa8c08b28d9541ea8383e0a8db1994132543d83fa50f2a2ed525033e51ec1bc543b87ce161c3bb845328ba50ec2a6849f03b2135c347946d0979539e0f687fb014a539aa6cc92d29b14d760f6884710b24d72aa6c0a52a99553e063954d83da52bcaa5d2c901e1552609a813b00615376a6e80f0aa8f134428c53db8b1a148c0a593db0b515516300872eaa87015c11a55418cda099a092c12503d606f2a9fc7690f41545ea8b81bcaa7b0574194553b91da2492a9cc3290e8a0b2aa9bc10f058954d60b2851aaa67056c28d55318b4a54bea06879eaa5b0fbc02754e983e653a2a35c7fd28d5549ea9384d10fc61542a95c3d907ae153aa94c6ff2731549e268854f0a32116c351552588b606742a95523830a060c09d8d2ea9bf1aac421884711ce2564a6f551f80460502a50c4532a3d23aea5088eaaa43212c478551f8fb21f74a8ec5532a37076443e5519a8f206faa8bc85911515456356822712f1215e2b48856aa274b7c2e254c1896a12cc30794c1089d54462689314aa1f06441af550d90822322a85c25500ae54264138884aa0f18e4a82d2df1181532e1db94caaa071894209545d8eee5172a80c8d5031e1da40e585030a89512e1048817289552de10394b6a8f70994130866f28f553fe14c869ea9fb23fc491541ba83612caa7dc5850b6153e60e683c6a963169c96494b0a9ef13bc25454f592162482a79c3bf037e53c642c88b8a9df031c07854ed8b0e12a2a75d49307c553a635580c72751539e33e94b491fb23f448f85a8a9cb249c2d354e3828e05141588895104552ae0c694aaa9c3222436954ab871252aaa6fc4b5083e1b52a6ed2c710b9536e48588e8a9b3253c36954d78fb61f8c3e354d58d0e534e420894aa9a31d0c3fa54cf887e533635984b2a9971df41bb94c98e061fd2a63c6b304ed531631c94c3a5be21a2a60c8df10c152fe3c08378a97b13442a887e30a3152ee3bb85790f8d52e64338224a96f203c2d754b5818a1ab49d454b3831a0e040df5469871e51a2a0dd41b01e11cfe1c4873ea963031407854af8ad252b63fe85a6a9571dac1b054a98cca098aa53c7ff294b0efc3d089611169528e1f3843aa94323fc286549f83fa50d2a11d4230da5503e403940f280551f6356947ca93b203c2c285aaa93710f4259547d901251f2a4cc80f0b0a509aa4bc1c5287d5256112949390e22322a48d2c90b51523e9b88842a91b1dc421f8546a9174b14197548981a212d2a43c7830aa91cfe3b5818d075e15a43fe81f10b1a247c49088a326d225841b0835f037a06fc3d0879f266a01f432986ef02020294341894125ce2244432825305621cfc358892ca90b056419654318d5650c2a41c0c7096a108c36a5481818a50faa3fc049016950fe1df943f01e151f6a23895b0da551ee0cf8552a8f3216c4be54778e421f02a3ac3e7086551ce1f384f0a8e307440ef817ea8df0564197546d8802178aa35d40f0b4d4d769ae81bea8d31ffc1df54678c3a12eaa32c6ab0965518e3148412a8c3076407d545f831e158c3b48546a8bb) (q (ReplayFast.packedGroup 6 0xedc1dc83bb0486174c166810f01fa0b3c77e8e3f27ae05cc6f04efd808e53ac1114de9abfe3b747708e771dfa011c6f48222ac0357fca5c95132b8239dc77e8047044237a67308de8ab830edc1dc83bb2b6f0b1c16285d30046090aa89c3b707723cf4ae08edca9730edc1dc8ee12b823d62a0dd5ff262f4c5c78d9359884637b298bd5ff1ed7106c2148df08d9357fc3648f371eaa3a747dc80471c0e10747b48e37090220a44b94f69abfe3d5420e80471ed63da42398973119221c41698224a5c7022c1344f6babfe3d5420e8059008e0ee41dd92e30442005c433824311963daa971c08d2bfe3d5420e8059008e0884437883700e6039c05a4f6b8ba218249ac84ab07f5351603e80aa8d931b246a28ded008e57fc6f8890188362402153c0470796348410a8f6a854b011c1e58d21042a11cc32882a7054a3dae73388629a4357fc3078df0854f11cc02395ff044a21bc46383e1083637c2152c3b707720a9c1528d209a8b3784364d5ff1a8a1b2478d8e831d3310a44d2c047120353ac11046c987563dac73f8dcf1d3e1bc43648e868de300ec307842300b20f3410a84730ca20f8445f88c91182232c432883913491b2601d8dcf0c1e108c02c83cd042a0eac7048e750ca63ec449e88610c6e18e437b86f50de220043648e911266240474c83e1117e2324465883907fa142c03a4e9988fa137c74c4fb18076108c46383e29cc300ec211886f118e25cc24084731cc13dae7918ed380720f3441489849ccf21c41104e618c1e108c02c886710de21a4465883725be259c03a80730c6e07cc06386c9283538261db83bb0cde025c1344d45876e0eac1dd8f3d1eb237647518fbd0796011c21480590c1e2ddc76b8d4512e612042398e3b1ede0234adb4d459192230441c887125be01d411183430c712dde3078059042a194c110886710de21a44658865106e269696f896707fa1bdc37a86f100ea18dc31c86ab0a1620044808932813f027c1f489a494df183c1e68d44934b3abcaff809f0bca17fc302860307760ee42e38243076e172401082690b96008c1668a6f00a226947d58f4f076e0eec1348b771d9d379eacc92e296ef3a5421180391f62084c30783cd16ee3bcc170822310ce3516465886512ce197432984ab08d23daa5bbc6ef1de529be7058e091be2381c6f08de71bd2194c1e6860f041e1bbc170886510ce087a4d2c3b7077609a4aff89a51c1638246f88e071bc2379c6f48653079a183c20f8759041e1bbca898638934b57fc5bb87ef03c2146c73095fb08420edc1dd826903c2074c1dc8d7b14de334c6a28d3309fe399c74e8f9f1da63bec01c84e5049605fc73581751349399e21083cd076e0eec134860f0c7224dc4658967095611a47338f011f7a3b5c154930d8ca62192733c4210c1e18e449d894d261a3a447438e9f1cee139426e84771c32399a986c039257f05ec98b4e619eaa3a0c7708f5900721bbc17087590e3656641114b778fde078428d8b771cc23d547ac842b0eb235ca730c7e103a610846b68d731cc2148427585b11ae12dde7058df11c0e1d6420f8d7282333b946c8811916ed38161228eae9a6b1974226409f813e3abc7028d349f772dfc6accd591a6d39860e981e102fe1f8421084ff16d2148c0ba8d711cc213742d84f41903652e2702c1e10fc2074c97e8e05268205fc7bd8ee589fa4afc290852916f5356619c833d1ab534d604f8eaf2bfe07840e983b90fde0ed428d8d591a6a061419c8b769d8710e49a0409f9d5e027c70283f09c3317a41718e189cab1334728c8f7119d389e2f694c50445386e5c88559172d384e2fb82e10449381612295ff087124e649c82209353164c06881ca934b040410a83b7077201d441788351036213c4d289a9054204b2700c10105be4c3204fd5ff076e0ee41dd80170032006c019804d00960fac12185d10ba6182430f82cd1c26027c7aa8df11ca23a0c77085ed02020b7c110886f10a204b40ba8f4e813f396c1db83b9059a027c6f08e071bd217b408082df043a21bc4368851129a04bc0d98e0509d2382c7008e198dde577a04fc3cd076e0ee416683bb04d2016404f846b1c4e11e403f8e191c3610842118faa9c37083c02c83cd076e0ee41668e551196206c1fe8103020213f426d8eee9c3307840e98e9d1d32108c2748ea302fe386474a409f83c2074cb00817f1d86027c74e8e951c363a8a761cefb1de63c0470dc42b1c3305d43ac8b72813f083c16f8101013e088c11285f71f75027e433886f1036214404f812e9c270edc1dd82691c6e383c7118e1b1bb6384c70c842305be016423482230956219c46589669cab219cac6822105be17b477d4e279caa3d047618df51d0e3b941e6821300fa016416f81012c06563270cce371c1e388c70d8e271bb6384c70c83cd042a0b7c0808059010a088cb01c82710dd58063f481db09c613a42a855ff87720eecafec62900ca090aafdd5fb1f621d6c7d555fb8ec21d747dd55f980860bac0b9930cabef17440108242a6af198c9ab55f58be6089499b92feabe70b3ca4ad495265157c64388224a9e353c40de55ef82f601d2af6c07f2bd721bc41f80acabd317b4af3c047084a5796a758224abc7021432e844eabc31b8434f55df8eb21c6aaeec38918a5576e436894d0e2d57661dc83bb076a331e663833d1649) (ReplayFast.packedGroup 6 0xed46218c53045609344324ec7813e0eec1da822f06723052760c7950ca61a0271dc3b9076e54dc16780471c763abeaf8896496470cec1a28b229d47172c2ec86a09cff0edc1dd92e29c770ee41db9537059e011c112886f118e0be46f085cb0dd2174c96083e3082e027c11382470c961b847c98f0f24a63e32702c05700e926161db83b91e46011c4c292c11bc254dc37482cf044621b44a68e091f25261672d8f231c0a2612704c75b0e352616023822310de231c1e589851bed38167918047013e1844aeb83b707720eec16782f7058a0b1c07e80290dd2176437f82691c763b5c7d282210796027c108886710de23cc43288c7099e194c32e93290a723ef47b7846f26ad2dde24a93568d93194c67c435b8a76113a04fcdf716ee3e347458e050bda3abc1ad8ee92b820b3c10f886711963b0443492df10de231c41b92e72bfe3d1430786c9041e027c21180591cfe18dc31c83fb00e63c8c40086ab091a24044b88f5c8d931b247574dd390e2087a5bbcdd31c123abcaff8f451d8e194c5bb4dd39d5e57fc6e98f449c474cdc3414dd39eba19445bb46c98d923b1a5bbceaf06b63ba4ae082cf1c0a183c1e68e8b0bda083c10f886710de219441b86e91bc2396c0218df702e62b662118a6e86b73a2c70285ed041e027c7518ed306b6123c24c8efd079a183c110886710d6251456c8f5d1f02194497f88650f261bdc7c984e31ee52b66769809f06b6126c7c6488b8d061d7e733894a86b7388c7518e8b1c0a17b41db83ab07720ed49b7822110ce21bc43488cb106e4b7c77e83cd0c1e374c6fb842300b201d45bb86390c6e0ff40b48345067a1cdc3af95d91116347c1ad8ad89dfb3abcaff8f449df702b42b192fe9d0f0eec1da829c9c473e34769809f092e3a8c7458e050bda11bc75783b707760ed49b786c91d8e0a743638695044221bc434883f25be388c1d28efa9c473a2c70285ed1d5e57fc7118e871d293beeadd8f81036e3c3a770c7610c713b4e7918ea31d1638142f682211d1638142f6809f08de3abcaff886f118e3dac1f04ec19d16011c7918e8b007e027c24d8e2a9d473a2c01c8df69d3f01fc2264e7f9d1600e404f846f1cfd38167028f869cff39fc1f04e9d8be600e41104e9986aa572274ac60f0c6d3a4605694d325fd3a1e6ed84231c453a0e442883f2b7539fe7028eaf2bfe10a420e8f549cf705ecac04e778f3257d204fceaf048a027a73ac103076e0ee4aeb82cd0dfe3e92735c2ed0449398601d83e326fe01ca71bd2e704a937c619e83451885339e2e886a08d930edc1dc83bb054b098cafb8260813f027c15286778cee17b42f58e7e8cef3cdc2fc8e9c854b027c75782a50cee3a2c3648f37008e57fc6738f549bd3174434c46c99d5e027c74582a50cee1b246f483cb008e089443788c7130a0a9433b8e8b008e089443788c72bfe37c420d83e29bd3027c6f4886925be3abcaff809f1e36183c3ad93590c71381e2e385d10d391b26757809f2bfe4c5c757809f1d161b2415286771c7e027c79e872b1d5e57fc04f8f1b0c1e37a443492df0c6e1b1c34f4de99bd208926fac107103537a601c8dec9bc30edc1dc8dcf821e0b32480d593111225e2364c2a50d9219dc61e8e9d0ec23a52364c2a50cee57fc36489011eaa3d64aff8c3d0eb23d3a480c9011cc2011c673c22510de231c67383e29a43011c6e7822494df016403a49019e6e3cf43ad8c3c8d930a9433b95ff12021b2402182a50cee57fc1e58a6f1eaa3484112886f118e2612690d5ff1be129be537841b19cf10747034a6f80865792364c2a50cee57fc6908de10d9210747698e6b03c21fbc28d84371f56340427f84e71f3d1b2638686c90cee57fc7aa84292b863b04aff8ce714de3c2a673c3b706aa10dc6734de1abfe381c6f88e611a4357fc480cf1b1e6e37b41dc83b50072108c02c822510de20dc03a816916591bc62ec872e8cef0edc1da82cf2b821bc473f8edd0cee0b6479e95951e091bc616795c10de2240473b4a6f8f7656ca480c2cf076e0ed416b82d11d46565473d46f1859e0bb416986c9ab8257fca5c8efb008e2402152c6c9054a0b3cae086770de23a741708efa8de30b3cae095ff05da3a0c74f8e770dde1bc233bce7f05c23b72152c6c92bfe0a9478d8f371cfe183c6f684230072089443492df0eb618e2153d4c30c690a9636495ff0cee1bbc5378d211d063a64aff8f57054a0a9c6fa86531c123b02690ca6f1a423a7c02382250eb6373e43492df2145348653786ef1cc21bc66f08dcf0c1e08541e583ab0de23a1c7048e750ca63ec44304a6fabfe3d5474e8fb91c0e10747b48e3709025004a4989728cef1b247c383cb2bfe29bc7418ee11eae083c02395d71e961bb4112886710de21b4463894d130a0f9438e8d210cee2192537c41b1bd229bc74f8e3f808e5792537d5d70836183c1e583b707720eec7308e910dda29bc12185d10ba60b34014810f04d238fc73a80450426194ca0283e294df106c1e583b707720eec028802100460b346f085d9130a09a445f8e75042629ba730c04708365792364d5ff076e0ee43648f87283658041678de91dfa008c16686ff1e7a3d647058ea31f7a00ec73082249dfb58041678de92bfe0edc1dc83bb0486174c166810f1dfa3c6c73f8e4d043e010c43788371bda01640b980749dfb)))) (q (q (ReplayFast.packedGroup 6 0x4c66ad48126a62f16642cb8f9ea61f0d8c1cf4ec1808e3b02971c47f2651428e5c7852117213f1639587c49f7b0cb419782b91f7308fc2f14afb95f63ee45c7856917253ee62ae856317313ede0f181d503093ec606894c69f3307c47b5ce350b4d38f629a8905118138e640394031c6b507c36a4e29a85e22da712c93900f136ce2ca85990a5e36ca6eece391c661d846ee4e11919220e47128a6e9bbb384471e8e391bba17ac7b5893d118e0f742378f731c5213b471a4e3d9c6638e471e87591f313eae08884da9f3337742f58f6b127a231c7cc83e29c23384471c46338c661b1c34d4e119c2201146ee85eb07c6230496f8f6b0ec238ca7d2c5291a253e7e1ec93809c4b230496f88c9107222fc465860f1ac2016431b94e900e5385e71293eb1c2d3e660238e149ee7165c2cd8f6f8cc611927b5c5eb0b32166c8518e2527d6385c30886391bbb10a46ee4e2988e211fc7144f698ad602940f687fb071e525ca794f5d8f06067c1bc4b51871e0e245a84f598ffe1da4a524f5780ca518a7aac39b27812bee57d956315f93d3e406933a9e97541431b4f45884a17ac7704f41839a518279ec5e92bbd23e642888f9025a14a42664f3980b608ca799c28f04c90d6e03f847906b53cbe6a592e710ce0882795c5bf099d21fe41f887e9e3318742084f0f8bb2099a782c36327613c0698c84cf11e6213244bc8f9112d3bde3f586e69de71ddc2a64eef8cca1a8276cc6650d393b4e13d946c9d9f17b41104e6f85e206c472dd30f04493936337846a9c9301fc23d80aa9c8b184402b82329bb30d8c1654ce580fe19446724d618c1e108c02c83fa889b19442264d4b8ca642126a4c7790f8533ee308954299db183c211863899d702940944ce99ca2132a672c47b08993366429812c999f4e74a004cbd8e965592456c43b08190eae1128395115a21aa134c03f00723f120d6c10705b20acc78d8224834b21d443440c99d1605c47268f2b019206940d682d905be39220d6cf0f034a027c0d6830f19b108ae7bd84251f0d06b602385f9044a21bc46383e310a2219c43881a51cb60f2c080812f025a06d47c0872b112207843f783bb076a137c28c81ad1f321bdc15982b106aa0e241c08ecf0456333a0d6c3b7076a14c42938d48834b17e402381e10fde0ed47228ed905e20894437886d10a2231c457932907c6069439581ad04d206d41c483811dee35ac26f85191de614946b042699c8a1f840e9812f0262040c0b48eef09be3bcc2d8956b045314c460341ad9db239141db87e103a606b4097839502063bbc26f8ef70b6215945e941ad83c20edc3f783b5036a3bdc26f8c531dde1464779838f020606b46a541a583c20edc3f783b51e0a06d477b84df1dde14647798103034a33a40d6c527025906961c4838119f6160c67a852b187903262fc804706123b4c0648ed91e020894437886d10a2231c4a683e319b2069476c8e45076a06b40da838907023bdc38f8cfb0b063bcc2958cf4835b39141da813106722f020d2c3b7185503262fc80470796027c1db83ab07760ed47978e6f1e323764080822510ce21bc4388851025e06d40d681a519b23edc18d826919ca32f41c7822919da03242c1884b19d624ac76bc80b0b4d09a666c835504d23b5a797ce5b0dde17e4023809f020208944338891061e0ac2795c1711e560c1cadf4f2b876e0ed44c2839e9e0b04c40bb8ef29dbb17e402382249da73b4c72282f71e0139367458171013e3b74726830f02020b7c0218f371e7a3cbc79c8f05043a0404433886f11222144158812f0dee06d479584df1e653ce602182df02023cdc79e8f39044a21bc428959e9e730edc1da85f31e721eec1d24f378bee1bbc11282b11e3722444334f0ba8d220ac4594efd83de53ca769c2e105be39ba114c5f9008e0f2c10882291e813af60838ebc9d8f17e402382209d8320a49944ebd8dee133a115c09f04220edc1dd822a84d3027c10883b707760ed41548381197e08ae115822910c6206c326807b04d139fe187834c9ceb05d403a4e3b80220aca718c601092a387e33186a09c1f0e0c6164e0b929a251a66dc38f18c933661db83b9076a336466d8381177d37f629d84ce9bb720b446449858e560e920b8ce8b053e05c42fc85f72a263cf416782fd1c9a010c6fe958d10de214409681771e5d05c6aeb89851e46011c0b88e0b1c62383c08182eb044a21bc428812d02e6376a705ce5b008e0bac112886f118e4ca46f6c46f0171347e00d8029016905c64c28e5b013e039c7918047130a0bac112886f10da214441b894d1bc237b40b8809f008e039c175822510de20dc6f088c71a3e4ca26fec0fd1ce9347e23783b70772382c37f82cd0dd7006c01480ba82e3575c1db83b9076a37f408186ed263204b438d871d02e20cf41a286eb0712347a375c70d2bae0a7c1db83b9076a0cf41a28d1f031a13e42ab81bf10aa228c1af95750dd61c726f6c09f008e039c175822510de20dc6ed8de180ae05cc0374c4187760ed4370829c930b2614aeb83b707724b046f095370dd2176416782f91c763cdc70f8f2b1e7a3c1473f83d11d7a087c433886f10da21ac41b894d128a37b401c8c411e0a3cf41dd83b5053a1b1c3708ec11e71310604f805725a20edc1dc80e700de3b1c7698339068a31041c187169da7027c10883b70772) (q (ReplayFast.packedGroup 6 0x3e2c7cb8f271efe0bb4af44db988de194c2f68ed10d0e36e47c24ed1807e17b43af4db98b2a165c2b18db919513b2e0a8942f1d953afe01f8ece9ccf05447b9848d08de00fc7c585ed1cce232475f4e67807e3e2c2f68e669b9b043c0a04887aa0a0f8a414d3292a1a02b22a0c42912e50a8e1768c3c82a30a8c72f84eb1f1620a42a081510bd63a022a0c0411d0105461518e5f105213ac740815108ea3d820a8c2a31cbe20a476888c909d6221c45f8e81118a25344798f8b108213b41e584e10aae162c73c8ea51d2637347448215020e1bdc75e807f0a82005426680ad0156030c0a881ed10563a5c42a8759037a0b7438d4ed58cca099a768c4eb1daa3c9a75fcea91e4d20a627084ed10513aa61f084251efd20a601f8f8b0bda13ac75488291e7d3aa601f8f8b0bda3aa4414c8291da93aa67c585ed041e221c2758f1f1e5a168476f83cf020e1bdc1708ed110ce224443282b30562193432e83531d7e26041878ea89dab52947b04ead8c22183c739ce7327d63a12443c8871d1d369621293f6910f13b42758f8b0bda00fc110886d129a21bc46393171b4a52947b188871ee136962f68f3f1e5a221e37682ed1c110a8e72f8f8505463d8444384791f163dfc27285951b4a14ec76a8ead07ce3bee6cd855d17d93b562158dfe9b4b16542cc85971b7a365c6d683e70a3e3ab2443cf85110e0a8c7b0847909ca3e2c6d285950b32165c7d98fa70a763b546d594971b293b562cc85970a4214ac6bb83e71b1d3aee6d287611f653ab62ca85971b0239a66c2855d17c937462cc859b0c22183c75693eb1e8535d6a9084b28c67524407945a18b32166c308860f0b3f3aa49f58f1c895b4b844af42a39f0a221c3198f1f1f163cfc798875900fe0f3c6e885950b32162c2cb859b1bde00d421582a31d524fac78e84371aea36146c08d7b095e12b42d0859f0a7e14f4283850527690a8e798842b1e7e1d642f485990b2e084430880570c7224dc49d92d11036253467d84f107b24e047368edf0dd20a8c38d4633910e3e147c58e690c6636963ac8f7e8c6701042f592e311824b7c6d286329d6f16642cd8eb527d63d42734cf8b1cd218443078bf29cd33e2c7d980410bd64b8c46092df0ec218ca6d2c5eb0b7a18443078bf309e201042cc85970b360f649c092e3118a253438d8da527d63b8c1708e849b4b3a9c1708e7297e716642cd8eb927d63d6a319c47f008217ac1e5809b0b32165c3198f7125c622fc9758e6909e20f649c08f03042a21945f984a11b2d2fce2ca859b088a36942ae8bf29cdb16642cb8faa9cd316642cb85bf0dd20d6c7d58fa68c6701042f592e3118a253431984f09cc7043c16546338bd616642cb83d92702044426d86e90bb2172c38a871b0f0e1e4c73182e11dfe18cc77a4e638bd63a8474b8633884a18ca72bc5990b3618443078eb727d63d4a721c6650d35221e7c588871cd2395c23c807f1d7639b476a8e6309c6393c2f5804125c622fc4648841015a06dc7218e4a9cc739a4731853b0b2a165c5d98ca9036e36e472587bb19593b5603f8479059e3b544798e410bda00fc768886f107e231c0569329036e393c72584e305f6398c7668e469dab0b3c4338e411da317b49974ecd8a763af2721c7bb11e64bac1d38ecd1cc614ec1ad8ebd0cba391c1b18e429d9b1bf49cc4ebb80fe11e47c585e70ca23aec73184e31c9e010499488bf1192230c9758841128a3bea75dc651079e14ec1ad88dd25d623dc45f89411d7a261c7238e4f0c0a1bfc7c585e725fe1e1c3cc8e4b05f61cba443cf8b09de139c7838ebb00fa084c4438fa91f3a3d9c79a83d10cba17ac0208475265222fc46492e711e63b447628ef9020e1bdc266801510ca13fc028860927163d4a443cf8b09de139c7838ebb1ec219747668f2d0a760d6c47088dd110e23dc75e8edf1d8a3b461a990849d9b197423c85eb00824ca445f92eb06b6558c7494ec58dfe043c17e82ca9d771f9c0ee8ebf1d8a3b3476885eb008211d429d94a5117e232446192eb11e621044a28ebd1eda3aec76a86ff021e0bf4165939906f13c1e27384ef013616542cc85971e0e129c79d8f651e623cb478f8f350a762624ab24f659f163d9474d83cb2ac6261a7b2c3cb130e230c4a288c9108222fc975848100823e2c2f38f6d1eca1094ac78e889edb01fc3288efb889e01fc77d4f3b8136129c2ca85990b2e3db47da8faf1f423cec23a853b2acb363c6ca85211b2d3c1e27384ef1f163c1c7408e9b1d263a242f5804108fe4b8c29d807f117e232447988411d7a39e437f810f05fa0b2c1b18e7d2a2706dc0564f078c0213bc04d8f8b2a2613bc27385972aca3cb478f8f351e0e14ec0db8bb2aacb00fc2f6956307c64b8c2128fa8aac700fc2f68828aa271eec2508eee925f1d8c4b5892ea9e716fc22743fb80b6185c1fd482391ee208aa74c6ef0bea0b8c080871b067a0ac2a63c4730ca223d447b88db118a113c00183e4a6134c2422754b98ca211dc29d84489a1720944624ce78b8e339a5e2cd0d178a157468554a588ea4ca2a4bc3e70a4a35faa31c5d909b5336666c88c8a8c313b43e1542f8b2e166ca0dc0970cde11b2a02c6ff05954d6625784ad27694cee01080b2a14716542cb933b087e428a99dc5950b364cea9abc0cb019e206a99dcb830a422e121d0c3630741) (ReplayFast.packedGroup 6 0x7dc9ed53218bbe4c82704c5e91c11529603e95129ccf17bc7335481808a529279bc2e11e6d51ae2ad946a9c03010c70049018d5a2402690c5eb1a4151763c1945c9f3b07e4a404857870e215a7a6c6191f393cee7a68f3a937707c44dd4ef183f63bc2285c5210a15533e01f82209d5b010c7564ddd8c023772a59c04129493d3e1db8f4e9e8b18447a252e380824b8aa57c39d175126a61d989a8a92f0344a67548d832a5232a1ac1fb28694fbe2fc93ee9edb05847b6549580723b3a134c04704d1520e1c49574a8d316042d6542f83de51a2a07c1f1295d4fde1019364930f0f2c4c34971842625c24abc20f12ad4bb640892eca7df011c1f045418bd615029ebc04b091e50b29c0c5f91dc94d5e03e865304a54cbe2fa95b48a931524235530d808e57ca985c74b2a694b2e30c861b0fe939fe1698e7ea14717fc982506f8ad2503a7dac5a72a7612d27d4c5d50b9a192a7d3c063081d3e96333846c9f3b197c2fd85e29ee3017c0f34f6d847a0cba7b3cf671eda3d3421192429edb3cec8014f679ece3cec8004f679e9a48a27b2cfef1f8e406c9c68fe09cb7040472d4f638c2208ca7adcf5b05be0bdc8ee4f5ba1de0b848604f4d885210749324f3ba032106c8054f2b927201ba78fd4c9059526ee2ae85a4937326e44dd85e29e2f245447a4f0d9522148c54f4f078d56031c45c88b7108e23bc4aa948301e53be635d85e28aef15dc22994a10b6207340e885530fca21f2778c0c52a96500a773c0c70d5612d2772c04729293ade04582669bfb1f743f287c09baf1aac71c4dd583e206f26c7c1ef29652e0619d8339172d23f637782b08a17200c0fb88fd0a1501c67bf8071170213a47c24b819cae107c03885950b32165c5c084ff1baa2fa46c78d910ac236aa6c7c5990b2e159c2ae8d8e97d316542cc859717d22fd42ac8bf69bab13fc2cc8dd509fe16542cc859707ce35dc2ae8d789bab0f9c5ef4b8180e2138c7bb4b6f8ab62e025b5c1031bf901c631580711cbe139c72b83f308622dac72b4b6d91e613325b5cf071efe16643b08d7b09fe3dda4d7c10302023bc22c5c5990b2e142637e84da80e301c4094c17702e6380a038c11f03aa078c0bf8e5707e618ac21b8f271e0e17ac02283e3119220e442988bf0b2a16642cb859b16da2dbc5b58b71135e3adc77280710206557c7cd407187ee0f342c5812926ae206c0f8818f088e37546eb8e031f3601c4284809d29b937562c5850709fe375498585429dcb047c0ea81e302fe16545b8859916da137caaf8fa89d6f047c2cc85970aae157427981290dfa03f426d4eb38dfe1cba72dc0431cb53ac630086651bb93ab617582249d5718049cc87bb0bb21a6a754c80320dd3a9e3c385889d3714ec795835a9d2700a400d80b29ce7158c5fb4e6f8b32166c7394e578b32166c75893eb1e91167e2cc859b0b3d386e0218e6e9bbb1eec34d4dd18206567a2d0c6110c1e16846f24bf389b613da2d0c6110c1e2fcc70b85a105a637725f9cea908561684167860f0c2218240f185950b3207542cb859b0c5606140bd8dd10ec22dcc5f986ff1d264fac21b83e716fe13a470d8e569d27078c3f68eab065e4e2c01182c89c2f16642cd8e9a9ba316841768ddc9b4b010c0964b8d928a19fa2d0c6110c1e3694749862b171a377472f81511c2e3adc2da85bd2bce168478f8dd109de2fcc744895d12ca23cc4388225000a133c29d84eb1cad36965c68ddd1cbe18443078eb70ec216d42de84e709ca2fcc2d080471b492e36308860f1d6e1d840f1859903aa165c2cd811f02ee06044e48b8d0206040474993811d373b8c9f58ea6971b078c0ea811f0302183c3088eb702ee1d842ca8b970b322e3428f8b730b2e2e442da85bd0b364f5c2d083e71dca428c2ac8dd11cae4dcc2748e1717e600f49f795de9d2716642cd8eb327d63d32744c5b50b7a38226f2c5990b3637cc9f58de49c2f16642cd8e169c2b4b444174ddd8b32166c75641dd9cbe05447c5859709ce37747498e1516ee13bc2768e891d023a6c2f5847107ba22fc4798ecd03ba39e276dc08b04c9077672f82fd25821bfc76281511c2a1f9c0f181dd0fda0cbc9cc83791c43199448e4ddd9cbe38841678ddd09da0b4c1728ef92a523c5a6eece211cbe05442cb8f3b1bba2ddc7ad8edb059e0b4c1728ee72a523c327adc2cf09ce0b4c1728ef12a523c4a76dc53b1e76388472f85950b32165c2cd8edb1afe35dc7ad93eb1efe148c7938eb11bf611c4abd4f5b9efe13fc7a44edb859e16642cd843127d622b47ad8edb0ba64e627adc1e30fda0cbc9604edb85a60b9476d48d39072234a710ce5f1c4213bc7934f538072015cabf4f439e863e9459d4f438a4214bc59b4e3f89fe36b2710cf8b0bda38fa6eecddd1c413cee2778e5e9e6b180c02595ca9e3f165c2cd848f26e53c1e20f841b1e613b460fd92ca9d97084c2f3930c84630c3c118415182a23a3a75fc17b2af53aa6308860f1d6d399e3c987149b731094ac1950507c121fe376871a82a3399c0a88f908ebf00a40a041519cbe3b2c0a88f8b0ebe120c2408f8509d63c9a3afc653007e17b42ca85971d7e21bc43588c7128a3aa43438f270f0e16243af415188de3b2c01f8f8b0bda054443f95ba82a305446dc8eca8ebf00fc2f68f850ebe1b242778f969b733e2c6dc848b09da))) (q (ReplayFast.packedGroup 6 0x49ba49cc93900e92fce2bd8bf2ad1b1facb468ef8ae1704442785709a6863b142795707803a00ac05a4bd1868633ba1c3c38717a15c160e7832eadd35ba480a54778fca1f74a3b569f871e4082a61d4c3043d36de20d8e9495e32bd419d8af09b6326b419d89a694bb297419c8a4c9acf0f54b4f4d4197b235041c48d66971736dc6d88b8b172936c629785291b612e2e2908b8aae07188420a5701a5a233eab7fc6ff05915a7e1eb969f2dfb036425e56fb81aa019ab7ccb4d06762d8a696d6471a595bde03096caadeb4054930842325252ffe2b3855917fd5bce0fe81f103ee2bd2b78cf6d20e55bbe92882e1237d5bb680a923f083a4982b75d015247e10a494956e982e6439ab73d30b1711584e2ff969099ef584c67b56e58c421032b6dc5c72db54a160128021002e08f4962806697134a145c453219eda4c82b39d67f2ce55b8e5b081eb17b15b861a2834116615b7e2f98e2494cb5b84b6f96e30a422992b70d6e115415b8e29596de9a670d046994bf98a3e2fe2b70ca930a3e29cab6fca8f0a4a29aab6ec5fb2d215b6e2e486c49b2b15ac2b18d94adb31c9c6fe569f8baa5a7ab65c7f30fca1fc43ee96caadaf1fcc3f896d58112021c0f356d3809602cab68c11706ca0b120e3c73707ea071c28656cf8cd20992b66c09303cd168ea0f85a2ad974f0c12156c9856a3d54b63c1d7065936a64d48da8ad8b13c40888140ad87005c01080baa03f1d6c80f56c18af61532b5fc143066151e63b49478ad73067cb5c54798ac6063ca3c56bd839e0cb2b5dc66904c55ae62bd9354ad6f159c97a4a3f8e461c2a4d6c9ad067a28fab5ac72b0f8522b64568430ad6704f40c153b782b24edab58c5d30bb21b1249ac593291a1dc449a5479837a51e49d756af867e30f21bfc37f17460e04615437f87160dfc5d356ad8e5e4adaa86c3752a1a0ddab55c19b04c95aa62c387c0ad4f22a41af56a589a61462b51c6950f815a860eb9302ad3f176c362569d89ae114c2a6569b80920502b4cc65f0d355a5e10b821b06555a563348edaad271f943ee87c50f86161cb474935921624d2a8bd48307120634a8b56918c32192ab47c65f0d395a361ff966e9df31afc77c42bd857a0ddab45cbb7071e32da943d67f0bc5481e903928723f15a261c88ba8ad0b08dcb4256878fca1fac26987250e155a1615c832aad07146428a816308215a066338339188959fe1ec83d50a2957166f895c4acfb086c1ec87090bc5288650e8a210bc5285e50a8a170bc559ee15c832cacf30bd48b141958ee206542a25677acee32c428f8ca4acef14ac2928ca0a287450c20e9134aceb1c2427b56738d46146ab38c4d3275559be2698514acdb080c2d9566b81ca079ab34c57f0aa5599e0ad9546accb120c83654db811e09923a0d48d29b6525a0a9c0d102a61d02475c769031e1e7ca3c81bc8e830fd43a088eaacc7598c1a28341160d598e5868343185959861b18262acbf02945d5565d987a596e19e8c28acb30ad498f565782ca0cc2104c20929f51e8e40187110ad2503c1c887a2acab1efc422565399620cf462553e1a7c2169a7adcf5b22b242b41719112aca30e5c1668306ac9f42443ad9094ac9b3f1c848842920d1592e1cc839d059559260e6855091d723ac25a5647868a0ce469f56458b0216aab21c2b51ea9207e418881eac83159c6cf563f8e6e1432b1ec8070b51168e40385a2ac5b18c4b16563b8af2154ab1cc52f1619071e0e384b4ac6f10a4211912aac6b058c121557daafa01bab16c52b2c5958ce3078e26ac63011c994562f8a5a14bc6ab562d900e54d42d4472d87d21cb43034e2580723892b15c41f245958a62938ca4ac4f1dc44965625982a0d14582562382061332b10c165065d22c64588958aba357444354f398c2e3ce2b0fc1cf0a3558760e792fca4cb108493255f7abee57cab06c1172c19586e48588b4a043063ca8c953ea01b586c810900d08324022b0dd61b245a1084927561b883a109c9365619ac1e154a98dd31b089d215e3fe88569b6f37145cd85231b6d2da65b48d53068a35cab0bc36307495856b0a8c3d19c20cf459e5615ac2a0d0c19b8b4cac2b34fc19a8b9aac272d8c1a18d689bb30bec6ec514d811202ca820d137208211d48a65611a2a244bc2138fe090e721cc31b560f833e0e9ab06c3650595582e2bd84d109e158262978ea8ac0f14bc65756058e7205249da5603900607dc29785a8a677005c99d5601a2b20b5c8894c439886313c1998c74abff2c642908b14abef14bc2948ca0abe72c746588523194957a641b8884ab2b0124aca55e790f6234499e55dfabbe579c7ee84191fbd579e21084272255579604480baabbf3f94899841d22815766642834518cd572e19d8b08ab9300dc7ee55c186d2099a621c3370682310aadac52b161d56ce61f867d186156a608782c8ab3f161c05c5595828200a4059450b8a1630d2ac1c13d061555fe11b832eaaeb08dca375565907e392243bc83d10ed558e01d80732abf4dfc4b95535924a25543665529aa520e341bf8c64aa53314c1c38c76a0af415c2399052aa435484896847b20695486240847320714a1e23a9060a14b496494384752149544e1bc819b01753d2e7a583e0aa1b024c132550595722b041c48ad29e5700e47954db98bd636e20d6c6f70359333e01f8ccea7b7) (q (ReplayFast.packedGroup 6 0xc1a6d4c7e50fba359e39596a89a7f34fc6334d4d9a9a359a6b4c8071c69358e4048e29288d34fe5d5838118a91696b5985a498df04f49d34bcf867a349a5c0d5c52b962c72578c39b06f11d465788bce8b4b358c69f872b07360df414c829501aa1f943ee86a50f82155c3a8857d18e21694b1c8c748b4b0df41cd8d6718e22c3463a8c731002169448f892512122554a578c6918a631bc3b896091ad21b4a3a8c7dd0fca03543e0855705320a542be87eb170222dc4aa88b911aa216445986a51b52527c3a84d8f992614bc5884751875a2ed465788091b1e32c43678ca918be1d442c796269b531fac5c088b712aa22e446a88590d4a4f4c5da8caf0fe2363e6478ca918be1dc46c78d6988f625b269fc0d51a7d359eb7996e298af0e0462b4d638fba51026afd641176d2bc61a28af09aab007401580ba9a7f1f943ee96b49a5758f43188e349a5318c436a4cd5961a37c463a4b819a9a5cbc40283be96972e04b8e834516952976aec8b0e935b26b452e4a3f831e15746ea49358fca1fac51f4739948e2a1c4f08a7d14ae2a6439c85611269302e23a8b658bf2563a5afc51b17112d1e19d8345168d26b66d88345135907fea0f86d081ab5acc06a410b842e091a06ac1ff0d2e0a3414c8d670cbe1facb7b81ff0d2e526414682991ace042c14a865f01aa186436296dd16c6302c66a8b6513561484b468b5e99ab14bc2918a5b2d1a357a605c65f0c321b143158673161a1f743528c73100e1b3c4ac8927181626ec66a833d14b650ec6b14cd5947a50ec6944c0b97b60cf45e64b639a56359206ac1ff051a0a645b182470cbe188cb6586c501aa019421a848d09792d8e0ff94990532042c14a86730d4a2d8c5b28d691aca07dcb178cd696c707fca4c829902160a5433986a516c634fc69541ff85320a3432f869d2db617ec0ff829902160a5466a86730cbe1a742fd86a51816353e301843a9817302c63a8c711a7f5bcc401942318e5335666a865f05321a742fd8729051a5b6c3ee82070b624e0c3df972699ab197c14c869d0bf6180c146810b052a34fa605ccd516c7302c57a8b6103e22d8a695cb61067a34aa69fc2472d96019421a8f6718cd335e403942299ab2d94b178d64981714bc2988d5496c72d8cb168b5893470d1419d89a296a707f440585a9269650f2085d6b302152d3666a8bb4954b127407d410b82161a5c14682991ace509414a865f0ce61f7435287eb1a9a2d345a996f71a7e18ac30c86c52e5e22e445b89551a9e37146058aa51e9a335cb468b8a99af202c49389bb19ae5ae46e04d4f90121b3a69fc10b29462d4a66bcb9b154a34fc66b8d4f1b8205240c6943b1b512d4e5a6810b0d2e0a3414c8d67284a0a5432f86730d4a1fac5a9972f171222dc7dc89552e5a202c3699646ae472c742968c84ac8f591c5cd56ab90121b3cb49c95b288959061c08c6099ab0e0462f4b538fd60a3414c810b169a0a54a128d4d0ce61f943ee85870e561f141be972f1172249cb208cd51b8a51f46034b4d82161a5c14682991ace197c3f596f7169a201414a94251a9a042c14c86730d4a2d4c1be83bf116e2554b49862b06761b3c62656938532197c14683e7086a188436284032d96091a5a9c10b05321cac34b9692969b201414a94251a9a0a6433986a50fd65aac1df8345169a2d4cb649728ad575094ada829902161a5c1468d670cbe1facb5596f7ad2e3ef40e781df01f65b5e05780b125893ef6b4b8fbc9f735a5c0b296212cf63ee2b55c8051172249c14a94251a9a16a4a129722969b0d1419d8b4ca70b4f7cb5593c09daf073c0ef80fa82170a64146865f0d3a5b6c2fd810b03ff07fc9c282472dee05f4b6b81390175042e14c9425052a19cc35287eb1a9a042c76b972eac83202c2d44ed7916e255476b972d10161b4cb208c0aae5f3534b9796c9279e50f4a228dc4ae5f571458e4ed7917222dc49389551dae5cb66e287f190121b4a085c2990cbe1a742fd86030876042c14a94251a9a0a3414c865f0d3a5b6c06c86030e5219cc35287eb0fe21efc1a2833b169a5cb419681cf01f55cb617c84fa8fe3201414a8d4d0e520a643f287dd0d4a1fac3e28557068a0cec1858b4d023e5b245a99729077e22e4ada87f0ae530e045854b5395ee5ca457e47f1924e21642d28b5327ca2bf2085c65f05321a742fd86030876197c14c869d0bf60cec1a280f9052a50946a6828d2db6036430187290b9619cc3528b4d2e4e1efc27d87f30fca1fc417c804902164c7c05d95e509e20234b95c55309b55ca6b168afe969b2d145a5962d16995c9e18582470606012419196d701755c965f1852f15ed56d6ab0852f2b695c8e19d8c4aa84b1f74a12572187aa0f4c2194d4dade607d40f78afc97a735341c1838f17a535366a6838118115c7e08d84f6979f2f3c19c8b00a69f503c9a794aaae3b2e0469e4a5d94ba27225ead71d07060e3c5ea571d981a0e046a8542b8c023aca943d671250d50362b285a6a4730b242ef8d2ea46f15f43e04b3f83f650aa4c4cb3f246e2624241847f24714ebea0693aea85702942b3942aae37016c11a53518ff214bc9a857198b061f12a3cc39128f15c5e17890eeae2b4a5c3ad9292ae271c941814bd197a22d62b88d29705da5842b7bc1592ded5b1e15a96c706ed587eb0f92fcae1f07342d8570d883a) (ReplayFast.packedGroup 6 0x5f86be5927aaec3041cbb04f1b820e3c6cbb057df8bda087aa09d41322915f76923848125455f6e9218481253d5f66331846aafaf17742e786a0afab1284ba384a8afa7175c2e7864a99ab2e0466a55cb8bd6572abe8c48122ad5f3e94a927508f64232be6d55d19695f2e2ed85cd0d315f266348c93068a2c42be3c5d10b92192ab9fc2192e7d0ade15b8328af8b00f40d880acaf8717cc7119670aacb559443757c1988e31a419d8c92af7f184431b4b81877a2e020fac1f503f22ad20a9c6b302a55ef63298686856318441878639126e4b444488235001a0ac2a69d4d32b754ef610893bcaf7716642cd842f2f455ee673684f0af6f13fcad74eaf8bee3abca0f57b58bf61b8434d57b3808e011485357b18c06574abd7c48f2f5b012c05a558f8bf2109cac757ab83320472a98c56903e254c2bd4c0c529b95e9e1dd86c10fe95e9634a86e6af471874206579f8b5a0734271979eaf4315e42d5579f8aa21f642d5457f8afe5492bccc19d2f315e763bd978b0aa55466a8c879eab1b16049cec2070b59117e3bd85e308be154a4bed58d008604049ce46bf92fa22ec1df44098d7e1024260578b87ae1804bc553778fba1f6c9bb579b8fba12eabccc19900615d36268966f254a145c3f1874703ae1a8c2f184630aa95b0622c96c0ae1f203cba65487833e521ab1dc80f0af25c3cb1d477b8ef61dfc2f157978d7221f2bcad72f2ea54b8e2fa92e2af27036426054178bea505abc8c61b0e86178abc7c1d70a315e3633086630a995e2e33185e291af0104bba88d707c15e2636d87f4af0f164c2c780850cba1142bc2c80f0b551126224976d2ef958b6024962caf070234a3f578185ee5b8abbac5930b1e5dd2a0bc3e3282e5dfe376858f0b22132278bc58f0b221bb4bbe8f1709915df62c7858d2ef914d62c785910dda14d41f2577d8f2615b229ad41709910fe629a80591206232c1fc577b8b2216340ba85352ee25de64798902919f241c4675777810e023443e44498b26163c3288448aeeb01fc22552dba5b65dc2bb9c1b30add5dc62c785910206132abb7c44b2edb4bac489576b893602e2bb4c8130b555d9e409937caecb0cf431c5763a5ce020c12a819110355d8637b82b0aebf1d84215863ca9fb1944227450dac7a53f428653c78d724f1ca36575d8f2a17bc340495381a2254a726c0971c9958de032975ca56b080c2d65143a56a090a7f3cfe72c6e450abaec62908213f9e7f38fdd08363f7abadc7470a3555061b59540ab3b17dcace47058e0a1c043fa451d8e861fd4382851caeb3180c1f857578df61be43fa569d8ef65a72baac77906f550660689418aea717ec32557518cca3adaba7c6ab0da55d362c185aaa6ef0ffc9bb81df09814c1e724930719c958fe0a585292c7d5d2e14e80e30d865cf425f5749900e55b24b5c8012ada248c492896b12aa1d8c3e986d4abf757ec61e40798a22018c209407780f2000403b57478cc611b2ba2c40d2dca5d0e31287f4ae834b2c3254cd18d561ab4668570da4a25c3481141c78a4a071ab9fc21705115cf69d88288ae7707e4aec450989f61424279440f80be103ab9cc6ad1a514aae0fc83be9e0f07e44048f07077d222635686d3111209e2694c8011a51254e35994cd255609e20e3c6ab100218c436a895312b223fc0e3531980864c62aaac2170bae173caaa41c791de071ab9bd72d09755cd66178c67071a321ab99c6ab2bb15cc637f82ccae5f171c2e8869aa473086c0aa815924715cb6209805f10f9383e6158e0f187d5c9e330869aae3b1f943ec86e69a57200469556f78b062112b79c72b0f914aae477888c82631904322936080e301c47c5412b826200140954f99900e3e62366c43f0d561fec33e855f0ed21b344ac88d511de151c0e284b2a4df4aac211926e9e1b040c08091bc9a830f547864bd397a635026f0c0371bc1459e2fc916695e31de457856a58e865a92b1dc7772c755b7636c96dcacf71d14b3d56858e8a5a12b37c7432cdd16be10185aea9131acca44532f80764cbab71c039044559c62f994ceac431d0cb38552b8e965882708c4231c2154062c795009aeb164c6ba48f9820623e2a93d52b2a4d538e0a494e2abff1cac1854d699ad258f2afbc3010f760c1aaf9c7bf0f720c2a991d5f32bee57fa786c6210bc53bee33f932307b9375601f8dd49b2f3bec6cb49bf937e3c344e349bfadc626fc2948a8cadc714bc29089b898af124ca164bad98d2315c5d656cba3e6524c89056b9a11a49d423a923ead6b4ec425056a9843e5a36acc871eac8f075c2a856418ada2454461563988e241fab17c045008e42b2b16c08d092a02eab13c2072705508640394210da5582615a93deaa6b201ca9a85a6969b2d3463855d9a88a256c3f84d35810a34d26afcd5f18e5573e301968ea77b016c9de54eb9dba17e402394eaab9717d48b450ff80ae016487f54939dba524c9f752af8bda4aba8b3c5f10bd6459aadcc5ed0be617e492a54afa2ae11cc8a44fc5873a3f12a12c6ed2711508e377871ca83f1bb438e4f2b80ae3caa9a5c7290e461ad27b5c8071ed54be67fd920f085247ba5a4c33b169138a602b8e28a30705cc8584e2980724be41124df1896e02f26d4cd2f0309169602c80572305035606a8da90b49375603e95ce9b8b56e410e4dc18be608926d8c3010f7a))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c1ea83d7225644ec7429107206e17d403f8475103a1974a599145117e1efc97392eb04ae34d413584ab07521a6c100829b2cd529661ec84ff05da453a4f8c8eb142227c452c84ed05da40c61ea83d923be13fc8e74f0d814a53724f8c9f105d629661ea83d9222a13fc8874a39a7aa28de3de872e93e30f541ec90c309fe42fa4edd38713f926b6017801f028123ae1e983d713e23c3451b8a3905f223ac88d91d120a2471423a938091d727c47868a37147226b41be811f0bb6175409e85cd0bbe26e44ed88eb05f20f4c1ec8a59221a41248de8b6d807e46d253cc7bf2f6929661ea8a59206214b420c8a8f2096160423a8a7894b317d485e86ed0e364e244ae800516d923ae0f585570a5e2a3c2ba858315162a543fc875d11d526b678689f10aae28dc51c813d05f2047c1ea83d9197a429c4d689e313360cf44e949ad87aa0f6465e9111135a0e5c1ce8a590eba53ac88d511187aa0f6465e83d3238a26b43ae8397073a29664e48aa914b207aca8b50a787a6429c20c91baa14f40c41ea83d3236e443c82585f908ea4c32818c3d307aa0f5c8dc8419238d28e6017801f028260fc51c4a37a0620be451b8525187928deb908a36a063429c81883d5217a13fc88791cf008e1d74a1250bd87b253ac88a50a7a0620f541eb83d90a4a10648e3910f2396412c8e785f90dda4fd4a59503187a60f541ec91bd09fe46da786c9f127a92296452948293e313b44f882fb07a60f64adc948109fe40c48869049217a00fc7868dd1109a213c479886d099a16e47565031ab725204bd98419206253ac853503188320f5cc359031222237449cb97f0b0d71064a75548187a60f541eb91c7236e443c85f904b2f6617e4a4093971ba156e61e983d507b246f488a91cb21861064adc58698aae0f4c1ec89d914f62a0c27b81ef031e50bc08f94f0b0cf5ed4218586585fe0ea2c31c867061e4b44b8d4893820e0d54159889327494a0e97588bf296548d61728edc9ba7374c4b250f7878e26b2760c5f91d81420e17982f121ed41b69419083246a11ec8365861a7961cba8dfc2d3237d420e2399082911700e42f9888aa10712048414a0587a60f54b768a04afd30ad419583290fc65fa2502d7211409617e27684a694571ab43558a2b307629dac2ec6ad0d562a24c1d8a32aabf557c03a571b8c2e5c6ac2dc7e30f8561661ea83d72df9615e062985583f603c2aa5c1fb2a96169ac29c6ad284161460fd9420b09f160495a50c98b0e127a85dd0bb2191613696389250b4d2a161ea83d90b22164c4db983d1509612e2959292b09361245508807154d612640088031539611e14589fca233459416b9118b08b1aac66b5843a81e215c39f5841856a0c0a695c52b1a5560fe1ea83d9307b056c28b47a187121e822d7c80f0b5d3b460528ed0b0771b0c1ea83d701c6130ac1cc1d1051160de35c84bab06b53bca478fb08f97038c3e5511785e6445ac19d4052686045c98149bb831a07c440185211376247c49088a326d24d1c16a81bcaa4319f4a105041aa424102c18d15905ca484ac17c6010d3960b60ad8180a16b42d417990c8a16b60b485a82dd214d60b616d82f5223560ae3da87ab0fe92cc659885310a562cea598cd050a5e2cc2896c7ad19cd312e19b8c4aa0cf07c42ae93e0a073419c81c80412259419e01f804720cd60a604a846cb04b07dcc1255278af6549ac13c65f0cc21fd2c12c0d10d663ed2c0ad6d52cd526962fc89a4ae9f0bb4172921a8a93198c2a48601302a5e2c27987212e9d608e3ec870a8a93152424884fa9b1f363c64746f18b921bc2c10c11b2629607e26a84f2ab730baca75446181ba11828b3d5b922ce44dc2f39134b03b457c3ad9162ac0f581c58d581b82be14626a4c8111a915f6ebed9090815701fc055581987aa1014b1085e2b02f11cc94a58158dfa5e2ac09d16322420bfc8584e3b86aa38ec12a446188c221f2c08c4912ba5603e56693871585603635c9702a9eb063ca7a580ba7d610ca4a8c1f10aba169a367c9510d9d0ac637782d70561595e3a596569d073a0c6a5579387fe5e4ac04c20125e1601e3c0837ab00b05ec537580380ae57ba263c05907a2232c40d84c72b5d6006314931f0485435624090d52375597eb2f8ac4afff025c337826491a7234c537485f8ba6172c32541098212217a86ac48321aa475c27590c0a36b1bb4ace50d58906435426e91d6a1ab3fd424191d723a613a408191dd23aa05d48898ccf85ee333a85dc2e105e60bdc85d50c9a1920b7c17891b4a193435416c90c8affb4b64a7e57fb83da0294a5a57f9831a0e240df50218ac64082bfbc6b908161302a7ac1f10aba4e44a7a8544a7474e8c39757f580fe06dc23c80acae9f1244350422d91220844377810110ca206c11688fca93722e447786ab018e526c06388b9116e211c4aa80f12e9e026c33984a4a9a31664a6857f3a9920b322a4c4fb0a9213da0ccc19909b2153abf8c47507bd5fbe2898414afdb0d941664f019a5a2e6a07ac1031c360bc42dc8f0081df03bc0e080f4afd70ec40a4884aafd3075c1bb57e78ffe063c2b18efcafcb031ca1f42bd8efa0af2bf1c779031107fe0ff9402a89f0704a27894ead9b098404796ccafbb1ab471ac8071c6a5d224dad7dd212926ce4da89b300612dfebf196af16fd5f8e1a083451665) (q (ReplayFast.packedGroup 6 0xf541e983d708621b84251412587a60f541eb89c1136e26c40f88431094618ac33981090dc22712084c6ab2a69033ec1f802f004e00b400f80cf0b0226ca067c8eb0b0207ac1ea967f0fd60f5c1ec851703be130c0eb87e30aaa0ec40e787db150229ec53b8a830b1e063c3fc87690b66510453f89951456031cb0240cb8b0660fc0178027005a007c06585871365032e2c38a7d0a5e2a0200ac3d5142259fc3f583d707b2145c0ef84c303ae1f8c2aa88eb0762050cc1f8cbd0212155c1e483d308de032c06798490962140c0f58589024a2a8454d8a8912a210fc48f903912120052092c1eb08de0f5c1ec8555053e0f241e9852f15322a1c54e818f087e1aac81c80150e7224441bb8f5510b60df40928a3a819f264c50840cb87aa2844b3f83d90a2e073c3ed92fd021228441ef83d52cfe1fac1eb83d90a2e077c26181d70fc6155447583b1028660fc2ab83c907a6140c0f580cb15422a6c544843f20720054486890911da247ca6685a71466202cc2340cb82860f4c1eb852f15322a1c21f9039031e163c0f583b107920054486891111da212ca6680c7145a0a4c4cb4015831e08544b685430fa2041cad08d7511f6032c06780148a0708541e483d307ae27044e489bd136e2a1440181f1031e10fc4a89039123e242441585430196033c08388232b410f7e1ef84b1b07e12be4cd89e30a5e27821fbc3f70a5a14c455043f7b07e270429589c887bf0f541ec8517039e16ca12bc13d0601042608489d0834f0f541eb83d924fe13fc92d4109834e04242e082571472242c02085030a4a0f7c46488530caa14a42ab85810b0615d45418a7b0ff2063c1fb84ed0961069e32a81090b82149429482570cb2069c25780a50b061e344e5898f071e510440b89fc8f1b11bc1e983d72cda5f82257c5810b0612bc54146598716276a32ac1090caa1702281c503147211d448543f78ed2177c2e693d507ee1c34397879f059e25ec09688d50206151232ac52111d117064d68a10821326b40848a92895f0e3c25741098b82042412b858313a612ba2e0c10904ae140c51c890b08ea14062c08a8087ef0f541ec83f6896361a4257c88313f90fde86684ff21a104264d6855707ae0f642588109151e2a2c0f894870afa294c54a876b29061ff41c495171146047c4ba93d50e1a1e7a084c4b104ae0f541ec8a370a3e042451c81a707ee13fc81b82f305e241f4276902887ef40f417982f1213613b481641a787a60f640d384ff207a53ac83541a787a60f5483294eb206d042628f83d307aa0f5c1ec8501036204240d383f729d6112e91984ff244d0fde1ea83d707b244ec27f914a834f0f5c1ec81a709fe452c87282f309da4a020d3c3d507ae44ec86f82f309da4972084c1b10a3e0f4c1ea810909fe069c27690ab0caa435a0d3c4ff07a60f540d3912b245e0bcc5b641a780fe0f54020847507be22fc46488c525d621c44a6844f0b6e16fc0d39235228d069e9c483910e29042628f83d307aa0f6432c84ed021249ac89f922b05e653aa084c07f0362069c28f81f10b220f64282850702121ff41c883f7008211d4a7583df22b622fc9c492eb29e50fde03f83d307b244c4794924b007e1e34494959d10ce16fc975935908a104261e983d9021244c492582f3007e17dcb468928821301fc2c883c907b2010423a83df117e2314975894d089e112c2db85bf0b820fdc257871510363e8c084465983620f4c1ec90db215e195617294ea8a03147c1ea83d90a0601fc485804108ea0f7c45f88c525d623cc4a6844f0b6e16fc32a8659241207c42c8855709fe14042678f09020604140de90cd10aa13b449692010ffa1c52485c3d307aa0f644854a3787a60f541eb83d91532521c2bd857d14ae29f455183890a0628e423a890ba3e213fc8f544b191d226b45088257135a12c44858a3694730f541ec905509fe416a4ccd4f12555242e40581f10aae2a24c2c983b133228cc062890b1552161c54080a52961242e1d69501121528de1ea83d713fa2a4c29189c915120804514d79b078d27c60528ef0896326b4258858713b3176c1e983d507ae2994c3384a293a70e3c554490b917250ba258c9ad0aae12c4474c5df0b9a176c2ea8a168a070f541eb83d923fa13fc90244b1950207c40c784b111d2140c54944b1887e07c40c7880b0b4e247c4848a9311ce12c2474d847146512c62a385430fa213fc2584503887e0ecca4b86b301a223a46ba890b0a06150a4d6c25707aa0f6465e967f0a2e60fc3ed81cf21ed269e2c089d8932759fc3ed83d507b2587428b48eb87aa0f6428b81cf2cfe1f6cc1f8cbd134e29342978a470b6651042c085831492264c4e98a41149e3da4a7398471451095e1e983d911d60b3c12b983f135a27c43de84f693e3177c2e683d307b21cbc27b425791d60b3c2ef85cd147223ac276825713e228dc3ae85df059e00bc1649031066e291251bc2cf003e00bc9a4814093e30d044fe465d8ed21ffc3cf425791d627c454985df059e173451b8256853701fc32e825484af177c167802f05960d8c1a982c90772583401683d3003e0f5c1ec84f7028248e412b8a5909fe4a0484d915b23520a6c9254a5987a60f541eb925d20fa48bc8a3919d053701fc23a803f0bf2197414d932884af0b3c52c82ed04ad0a6e71b88be84af009c2e6802d0bb6) (ReplayFast.packedGroup 6 0x27ea1afc58d116e0ecc10d82172cae283c14b89fb101650f445989c514390c6e363801d005602cc4c889cd04ae085c82180a514121a54be19178854322dc4c880c5142a16340f8821b0432095c9ef89f7031a09343c3826b042e286414e8807137a2cfc4f9831b06be22248b585f30542515a1afc9bd13e6095c4088807116e1ab4062858d043608649ef89f707660c7418a88070b1a20ac0e5891f129e22a4a0186d306be155c33987650f8d0c6e45b80c50766086c10b9043208e0c6ca6e49c7938e095c45b8295052e26444e68a1514324e4c3568807111a4dc4493894f280625443698557142619cc3bb8188938f086c10c825727be271c4fd49d3916e2746135829c93971ab440394e12725271e4c7919490f3271c2b48878938f27742ad89de90f3158c54b479d91664dc445c83b3018a07e44bc83210395185619c833b138d0d861af861506c1095e12b821b13f628943ff89d1139a07bca1788b9116a21644b089cb13da0c04181811f0e1a21e4509863313ee1dac0c693e50f3a06e42ab856b0ce6026ca7b8a0893a327ec1c789cc9397178410d85cf059e5ab2367c6ad0d9d272639896be938b1cdc49646cf8ff61b3a4e0c8132c891bde37b8e990359095e12b89bd13e5095e4e08257143a0cf44cf49c193da178410d85cf2d5926f610d821713770cac19489b98fb626de0e783c68d9f1b3ca9f49b38436085c9ee4615849a18524d8c201277d095e10d8256933727b44fb8385139925b61f384a691db255410b86ab0daa23ae3158246916f279c45b828d132122de45b89e7051627ea45bc8ed13ce266c4b681fb101623aca4f943d116e28324d6c21b042e050c18d89a7865227ca4b6c9e7077a25b24cdc28f143122de45b8955117223bc2ab86ab2fca3c1cb99949b1dce1b5424183f30c5610e452f48ed91da285218ec35906360c749da4997aeaa0e7a4cac80d2f49264e88982d5215925b61be896d13f6263e4e6838113ed23b64f388ed042e08644c787dd05120744a34498fac8a23b24b6c21b04320dcc1ba81d90fca5cfa476c9e714120a3c476491183f25cca476c28d11d9243640785790eee26242a684e30f81242e1c192aa91db17742e7869d2e0e5c3c50c88ed2126264405289cc91db19f451248eb81c61b0cb9f48e98b1e063c0f68f0c913718cc1d2489585321a72449c6ab03fa576243cc5630cb9216e2b3949e8c67067c31948238e56086c18146af843608641cd93de8b8b114ca8e43fb8d7a0a221f0c7e30fb60e5ca7c8376855f08d42de82ae83231bbc20e86170bea00ec1e5805704220b5c187971b10f621e443a88d1106e231c44a85c507f629bc03983e111fa0abc3578441018e05e40b781911ae9207e1bb83730cda3b6a39ccd8717c6158c6bf4659adda1ce432c841920151e3630b93bc8f07405c21092628e73400c32cc421084e48a232ad059241a06cc8674633843608643c1837a81eb06c407a45df8bf61a622edc5f507c5150e35685428bab031c31945cd913621a22e0c7e50f89150e1138278875b0eb40c78f0a8a0720ac42a81b88a0300ecaaf44b187320a72257c7e30f89112e8529089247611ec83a443f903e01d21ecc20107b10fde1c2855d13750f661cc93be87ab203ca1343d38a7615ca1e4c1fb28110ec6121824685271ab4695419387124f8a067c193282900be6b0963e805b0a5c34d401f86e60dd40e687d9078d0056502802f07a6007c1ea83d9002a00b465e967f0a2e60fc3ed81cf09e213cc0a082ff21ed02d6b2593be805b00b405a83d9002a0f4c279813d09e2177c2e69860805b005401680cf151e21144fe85db0baa17342ef89b9068a2a4a067c0cf0a52149cb908a72819f27242929721136100b601685df0b9a176c2ea89b90a5e2a4a00ac015076202d6b908a64805b148429189c8802b00540679585005a007c2c080b4819f0ec450883d5079211bcb908fa90b065f2c1fb8525154e2aa433e8293019e106493843f787925c842c18015087e026c2ab8a6d14ea275c33e83f713b510feb9083b1142215d454d852514cd0fde0f788092d3d0f2628083b1142214942c083c887af0e3cbf343c9ae4229821d8c3d507b2145c0e7967f0fb60f4c97e843307ee60fc1e489b0824b1bdc44940cb8a6e13fc08386f72ef21332013c0d90985005600a802709fa29940928015019617342ed846f0d3a0f4c1ea8431002a049437080ca824b049401380150b0e13f44ec41a790121b52092c027002a29f42908a80804f5c8401340cb87a60f541ec80cb024a0ec423d83d720d5032e1ea83d90526069c23a909909fe41ea013c015004e032c2928500819716045304027802a009c06543d789fe41921d8c3d307aa0f5c1ec844a824b1204239812485270f4c1ea83d9249213fc91640cf87a60f54212962a804f59b401340cb8b0611bc0654027804e033a092c3d507ae0f6483b84ff2101009e0178027005a0f4c00f83d70a5214944d885830b0226ccbf083d307aa0492067c3d307aa27242938a730b06160406781258c9210c2067ca8101970f4c1eb97e0802b2844c1f80150196269c25740cb87aa59fc3f583d707b2145c0ef84c303ae1f8c2aa88eb07621cc4c1f85570196033c1fb8589024a0f241499849067a2a8454d8aa9154e61742c6876912660f7e4938950879329ac2978a728527))) (q (ReplayFast.packedGroup 6 0x9e49c986750cf2201c2c6805b11e2212407980f100ae2634359405b916e031435681fb14e60eb44468279272619d433c88070b1a0ecc10694311dce0f3c042805b0e66108c35994ef1de2210c2ad878f125a530439e873b0c751cce45b888d272650c404283cf1dce031435682790c2219d433c81fb14e6201c2c683b3041a1754540841f0ab61e3caf194c11266236439992e08d6722a4053837d116e0ecc10680351d0656ec3b5883b12665d8c1b043ad8cea07ec493884711de55cc07980f1006a50c403f9308863f27344c886b302920eb45068a250ff6164c4fb876b031a07b445b80c50d5a0ecc10d821711da229c42e87d72906050c18f89a68d6705241d686b313f65bdc50a46b383da22dc06280a706fa0ef4404943f25560e940528a0d142a28242c2949a875b22dc0a483ad0d8e029c13584b114490eb64c886b30f0e029c4f6839707591ace0a48787116e029c16783a91322539c504944b1429052646681490d6628544e688e9014e0df42ae949f13f523a64fb8633142523364c88149142a286414b8a0d014e0df445b89cd13f606344058b53287a527c7ce8b3f117222cc2ae80a1108e23bc9b88209121d1e7614b839e8d670a5c50c4209a99a52247d894190842578c47088d91072233453785232679052650c86b3116e0ecc10d802b0432007405981491322273450680c503da164c3ce82090b0a53ecabb89fb094a07344cf843d2eaa53344fb88f1031a2124425816f121d1e7601581490bba11a43ce41498056177434a84692c7622dc1d98991139a282450980c502911e76015801d016622dc1d98991139a2824062890d142605260a488e88d6726444e38297075b029c1d28633116e03141d985cf0bba284c4e68a25141a27ec2c78769031e07b4a1786b30ffe0eb44598143125a1cc43ce8a5713e5271e14b89c6952317ec34d4a8f80c63dc2546c0a526b92a2e39084d709e12a264088fc4950f44a4171910a81c303840184a858b0e1f22520d4a114812a0e26895470afa5a82540c1fb281529fe28a930b0e860b2253ec5f705da374c7044895811a012c24780b70c06198c44a4a7b8002003409644cf8206133a53bc2e5043d29d62ba85b1039e551a539c5652a4129c60f9806d0c7b5074694463babce5c6a2dac63d0b6a18ea536c0371ce91886310974294d709141444015802a5e7222fc01508bd1dee00a877a94d30054ba64a67802a5e42532c0152f3104c600a813094c70054a454a61802a36a252fc0152695296600a96d694af00547de4a55802a3ee2529c0152509294600a96f0949f005477c4a4d802a3d32525c0152b11034e00a80d2949300548394a47802a5522522c015210d290600a943a94770054a914a39802a4fb235ac0150d6928de00a9330946700549b04a2d802a4b12515c0151a5d1a8e00a86a28063005401845e3802a178a508cf431879280650a852b140126fe2f085cf0bba175c4df4a0f8dda1b247058e66940b114c06c49fd873a28924f3c9e714e229a42908a6293cf279c295851f1521279e54f85251519278e2b48e3893c31f6c97e49dd87ce16224edc1d70fc60dea485c7ff1215069e35681a693b30df485a49d780ca600246bc47511ad27463bb9236939317b4735426f8bc209ba4e3c3a9014d271631297ee937b0384bfb49a3822e5fb24cdc7772cd124a601f8928931f17e4ae541fd8bda3ab20fac1fd03e9208e04697ae856f057415b4765891a5ec23a8c49d017118561cd96088a8f15ecb4e4461811655021afc6bb08c10d6600a826b116e4f9a18ecbf309f50c6e0f893e0862b0854a7142a1877a1d42137c745264109b60f5935084af0a6450c40d981b221f2126c9a30c2a292a053c9cd04da2644137826d049a086c10c825727be27ec4c781ef0436086412b93df13ee0634a4c8a09116e173c2ee82990d3a28641508809288a284c45c87710ac223542a38efd291a029c983947c84df0a544c8826d849a220c13789fb04da09340c7858f03da095c18a81498436085c0a489f32cae283c0a5831a8293052418dc5af133d09be18d826f04da039c1268257043600ac10b801d016627cc50982a10d2a28240529047061e410a18dc9fb04da07b4126821b042e595c18d831d062a1644507431d84ae203c5098a0f0af2052c9e4899e8637095c407821b04324f7c0c697a114a90c5645b80c5076620ac45992ab100a2872150c80f297509be45b80e713a109b6136826f070227ea137c21b0432095c9ef826d131e2942136c883049b093410d821904ae4f7c4cd882304ad093650a858d139a07c410d821904ae4f7c4fb818d138e22dc1d98217049a43ec885826f04da0c5450c8807063a27cc4de82a0862b086c10c825727be27dc8858359116e085c87d826d04de0c544f987650b1a22dc1d9821b042e202ca1e88b91166072c4e4892c862b22dc136826f0b1a0ecc4e2424d942a27340f8821b0432095c9ef89f7031a271c1268315042e45d218ac58d116e0ecc136831b13e60a544fd943d11720c540e5431b916e09b414a82a18436085c2c688b7076627eca1e88b90396050c194424d942a27340f8821b0432095c9ef89f7031a271c45b824d005600744c880b305421b1c18d835f208e029450486952f8646ca1afc8b704de2644062858d07660d641af89f3138b0c744058765852e) (q (ReplayFast.packedGroup 6 0x11bc75c8ea51e7e38342fc880b9cc255ec77280e702d20b3caca47d78bee0b84a1143f580723aba106cf910fbe1f9c2ab87c11f2e1e4c7bf85950b32165c1068daf1b6a15745fd420d83ba0f9c2ca859707ea08343b6cd830aba2f9a1fac5950b36147c1fa8da68e7b07742ab97bb093d1cee2cc85971dfe3e7c7d0473385e6087c436886b129a251438e85bf271d1ace14695508d5f047c17b8043044a21b44a686af262e387470c8e328d5f155c27a46879c0605cc732463380aa10fa2eac5f527ea58c2255cb7f1ab62d6c1a18cf083bb07742ca8c8f095607742cb935e8a7b2dbc5bc44ab83ba2fa45f6859517d614847bf44478aba15a46cc4445991a156c64a44438bb2172c34e4441836a3c4a0eec1dd088a3d820eec44508f211c42ea847103ba3c9a1e7d7b909f5077623c81dd088a14f4bdd84471c5e3d246fd8f7f00b21a7c74783cf052a5daa1e7c41703c61fb41228fb7065e2cb40bd872b2b023e5a0eec4451ec211c479384ab088a3d8423c853d0b32166c30181dd1c5e3d2434e85d12d8610520eec4ab088a3d8423c83cf1f1616842cb859b1c5e3cd420b8f7f03ba3e5c2f487590c663ddc27293171cbe3bb410a86ef1c32257443284410886368a319c5990b2e18ca0eec07103ba138c7bb853b020613fc674933c8c6714ec71f4579906e29b2222cf73088914f62bc859b0b2e14f42328f608baf015c02c8e568bab111c7938f351c5d15e623c8e2f0a7f0a6405c453d895614fc23c8e2f08e23c9c02585d10bb2177451c85990b2e0a6468f80b709b600847bb938b1e9214f47bf453f8956198c7b0453d8b2a16642cb853b09fe36bc2b28daa8a0f17a42f68ea48a0b4c5c76f44ab888a111e7c884771ec111162cb859b26e63e442418e2e87fb15e4a1343e596a22bcc1c18af4877f0f84b63832d0fb226da1b0c6e32f110cc634686930bc508361f38d86837b043cb4d41b98bea11f43c98d0b07c9057e53f815f0a2d03b624980b8800300044c8402d90ce3702000c20d13da2734106802d014e0cc40de837d0bc2173c2ee85d7000222e495588051441000635789f7031a029c1ce83610056007405988b7000209ac14e8927014e0df42f085cf0bba175c35c80ed142e202c59f8a09132a192450e8a012ad903b640680ed014a527450440ed908e216445b80c5014e0df41d981bf037203b47168557039616c40b58203133d0d860fc81ed13a90cc60168a24837b029c4f689fd13f500b64c88331052e0d841068001014e00b44f68397037a284c2bb88b70bc2173c2ee82170bae286450b86ad11d638e20dec8b7018a029c1be83b30b1e1da450c89cd13ee1ab40f6818f077e4d1c0de9371105626b44bc41bd814e0df410d885503790efe053837d043622a44518859037b25d40de93ad023e0ff2016c02b003a02cc3c380010b9e17742ab884510f2114c01684a486631e1c05389d306620efc1d2863310f10efe4e98331014e0df42f085cf0bba175c4fd949f142d0cc6363836108de000425580a706fa15dc4fd89cd142607e43ff83bf07ae158c3b488b9116a529c46a896128be4cd419843fd8e1a0c1a1b0c78700025c1c50483fd06c2274cbeb80a70b9e00ac2ee801d10264df432483f124f6226c23543fd852e22dc50c94e713990d864fd80a706fa28542b2949e8663339496c932c86431fec33e9592863f20ecadd420d943a0cdc1a1821b042e27cc9ee899e8353201c36a4149818a2a0202dc1d125f9000645b8149063e016c4c88001010b07ec06288070b1a1ab447888e7111e212448f894f272609e407980f12e92169cac986d500ae00d424186530bce10ac343894112924b9c9688837107e352c67d80752b760634bf540018292016c4c88a0d063e07ec45b88070b1a1ab4a188ee7010a525c000942119ae14f429f8330800322dc2838445088e0f3c062820d0002500c5408ef11bae247c01a80590bce183c4848687266625043b69763098e1512000c8b70a0e07ec2ae853d0a7e0004a7781a9258e2494b1e4001879e07ec45b80c5100e163435680a706fa0ecc00097dd2c7a17542f3891f006a01649b888a3125a3a0c1b0827880030fcc403858d116e1ab41d9821b042e000436a92ef12b2253c398850513524dc40a1832104f100062f3860f083e4bfc4a089491286232c41f92df2b7618e4000852107f9141e22381fb018a201c3569393306a22349b88927108e253c2d3895101e6564c36a80350bce3a42198c3f3116e1ab41d9821b042e240436994d912b21cc428289a902860c8619083310a36290a0d4c1fb116e0314403858d0d5a0ecca7794dd1086537c2839371125a09e4190863a810b26440a4805b141a50c418f88b7100e1ab40d4888d12b24e4cac986d50bce021423b847b1de10eb62b389f0835322dc50681fb018a211c07880f3100e249c2d397490b1a0ecca188ee700fe11e421083ad0a0e072c0d4857312264baca7e95e313950eb606286ad075a253c9b8939304f2578c972933c875b1ab4ac986d529fa4b94ad7420989a2145a042d5e325d64b3202dc991063e07ec0a48807116e016ca5a80c50d5a1b4c4ac884701e600d44a7937111de029c1be946b19ae29cc45b82091419016e506805b100e503c476892480b722dc35681fb14e603144038a0d075a513445b80c50d5a07ec53983ad111a) (ReplayFast.packedGroup 6 0x4b637f8dd88253500401f95cc822334142908d0080e304447c2812900e204b46f740718252380c0888f8507b601c4706875d03c6138420c40719d1e011c0948e0303aa01c40888f8509be37fca1c88c910a63744220412d89d204a470181d5025a38320f1c1291c1a07546ff86ed0999075620b812903c616542cc81d5030a269a094c1291efe05ec3438f971d1e175cac041299efe04447c284df1d1e00e40388687025213a4a7580711e5a141c7278835109e3742283d803300a167a266cde31bde011c2cd44199bc61c3420c812d1bde011ca1c88c5129a22fc4488ddf09ee13142c594e90ba904b66f185f700e204447c284eb09ba377c6ff80430dda040c09684cd09fe37ccbdd85a0825b040c376807102223e142ca859711f623cc429895d025a1c6ca0f8db30f0e277220cc1111f0a078c2ca859903aa105c20c8def09d605fc5c4441987b6106428347ed831e419a2d0cf8b0b421d64713473d8072389a39dc49921451abe2908c3c8d0f105c21584211f1623347a445d58bea26522cdc0711bde4e24706458b8b32165c6f58f9f1bfd141e20b85071f1623346f984271e39141e21288a88a0b12045b2444189da377a1e7c04107c5077621087de82a3005ca8f407182a2077403885fd02223e1416781290b361ef41e78e4105a63acc72343cf83ba01c409481111f0a166c3de85fd059e0bac16a8eb31cf107760ee868703ba166c0888f85079e1ef41678e4105aa39e422085fd1d6511060ee8e41079e04447c282cf0b361ef43f681e3044e0cbc16a8e7909d23a040228e9703aa06047c585a10ec22d0ca158db9052e5f3475043cf879e3a941778e40879f0bac1768e7083bb04a40a8c1dd02a1083644d88cf0a6d07760f185950b3207540c29322825304442768f848223078c2ca85990fda08342208129022201c4113832f03ba0cd41a18d3b1a7a148c4c641dd8fda078c106811100e2089c197812909de11044c6817b0a090446220816903ba155c2ca8599079e044427883e7171205467d982ed1d2d04461068129079e25d4167811f02a211040b4931702225a6c70e43cf841a3e2c75d8507088205a42d085570b2a16642c583cf0baa1ba45c484170c7208347c5850703ba11bc49e893b118e25341ee8e091e7d162e220816903ba16542cc83e710f114161068f8b03ba11bc6f78de30bd63b92094c4410252397a220c7ed03c608342828071044e0cbc7c58e8f0b42077423784411cbe13bc960890d0ec2162c61e82d31dbe011c6dc458b8a0a16542cb872b027a2bea220c7ed03c608342828071044e0cbc7c58e8f0bda3ab417595ab10de03f4428858b135e110437f873c8a0b08347c58e8f0bda077423785570d5e1cec08f82eb1c0213e477285048e771abc74785570b32165c72f880b05da0b4c39d8f02901708347c58e8f0d5e17b40ee846f0b2a165c7728f3f0eb630f409e8b01172215745cb473b9f3e13c20dec2f903791abe106880b1cbe07741f38f8b1d1e17b417581fd1c0256ac437886d020621444a6812b03663e5c357875b1e6a1c7c3c9873a901707741f3820d1d1e3e2c2ca85991d76202c61e813d10f1269e5c48e02932b0b8c9f948f1885253aa476c10105aa04b2474c6ef1c1121e65c48f7e90bb089c1234849a5d623cc74d47158f0e1c52405c2ed1f2d1cf66d280fd135e0bec164459b8b360bac1728e4a8b3739041738e7c888336940958103088108360ee846f03c616643f6859b041a105c1f388f1132a23b49f589a7065e014442e873d09ce202c43c88e9008e4fbc45f8891135237fc6f588491bc926b61879760935357bc4c648e99e6237bc0bd803900e921e64178839112223249f7859f1dbe3cb4424c30f05a65d8239ec20d11e207741f384170e7a202e0ee846f1d2e3a047378ebf1bc51cf647689a70aae077410683e709e223a439e83cf0bb226543f681e30b32166c9f5832f10ba014443c88f1082e21244058f311cf637ba42ec5570b32165c42e499591e2077410683e7082e11bc2ab85990b2e142427980fd00464c5c4d38f1d1ca63b8c16a89951ea1269e2cc859b0fcd26560bb804519b222f24bac2d705a63a92478c3f311db0774a3a820c90bb3e7c96084f08fcf187420a47df89fe226c72895a0841b08340f185950b3207540c28b888d0f0bac72f420d83c616540ea8597041a06043ef868715f51f7e74b87ed041a39940ea81e30302091475a88cd1ea20cbc3ef804305d61f9c390872b165a0f1c1cc87bb058e3ebc77a98631b811f9e2ab87e70fbe1f047d984fb0bee2172106c2450fda078c19788f11d2e08344ba878711da3ecc32582ed0ba6380c73680391d5e3e6a106c245119a3d443f681e3065e07742378e9712ea3ecc17685f71dca3cc410689918dc25e524c6ce9712eb13bc960890d83ba11bc798890d1de9243e2fc82eb1dc924362fc82d31dc923c62fe85570b9617fc1e748ed83ba155c3f387df2d451bde1aa86f691d316642cb859b0042008ca31846c919b16642cd97a291533cc42158dee914f190c2f1489b89fe4cf243cc1dd07ce155c2cb859b0c3a4e2c01097d48bab155c1e786e903ba11bc7d98f310baa3a5a42ec55709ea4c5c0ee83e71e6a38bc72f8eed0366396a405c1dd08de17d41ee88c5129a21746f5880b1c2d21763eb87872f6921262ab84fb03ba)))) (q (q (ReplayFast.packedGroup 6 0x56d4b9195609e9f319c5a98c809c3f5b6470f458b813e162a357cc390d5e30d270fd4770d692a3e6438c6717560f5c63f476d891a387a39cc739151e1db27a6c20701f52dc60ed8b709e97075c04c8a2c86e70ad41b94f4986f2065c54e83749e870ad4a424d718ac215746b84f3f88725b9a798ca591dad3ca601084149ae711fc7c04d6d9ada3ca46b94f2da82640ea794c5211ae13c9e1db81e69e3f00e4abe4f0b9e160ea278ec7e10fe61b9a439c61110e633ea77bc7db1ded3c4e1d283a9056a0dea786c2fb1d653c2e17c8e329e132a1c1d24f03a27a45442108fe09e03123c8514eff87ce046277ec04b07ce02ea77dc6a3145a3ae277cc407006101c607c8cbd00e2271277ac5f10f263bea776c05900ae45ca3c6c3cd0f193b9637791589dc730f4599852f1a19341668293d319dd3afe75f90569dbf13b44c44ebf88f64af275dcb892dce58dcb2b4d539ae2527c6a94eb98c361d3275ac3e516052d6611f8ea0968b5a045b98b4506762d62752c70706053a8634586911466385a6acc7ad0cc21a825a3c227013e090c8968ce494333eec50c8b4716b5286650c8d589a5b34b4177c2ef05da43ba74dc7f526553a66331887c9d2f378c1964e918cc21e12747c0932b813a161b182c70bb23ada741c8031faa55b2740c5fb1ca539f61f384f69cf317ec34e4dc790061fe46e34deb8bfa1ea4405477d86f61df46f54e758bfa1a1c3974e718bf65d4cb9787b70f5a202a737c0492bc939b612d83a49ccf0ad41d248bd884e22f2732c74b14a13986c10931e9be7141c6f94a678ce2299a72fc1370061396e94a901b084e4912728c7e31ca136a66d488cc9caf1d6c9234e5392ea1a6a71bc66d1c6d39463388de29c9f1804378869a9c971fd405d4e478d2e1a3c6f14e418d0e551271fc5dd0b9e1a6a6d9c0211b6538de1b582629c670dec1d24cf38d2a02e2597ccf3197e60945974e2f80e2104a70ec58b0ba93866345880d0d221eb470bcde30959383640b94069c170eec256874b1bc9380e375969a9c0340eca75906882bf4cfc0af4dff823a00c26fdc6611be71df42f14defa9a21d1c2f149cb93963612558c1f7156137ae3c085e29bcb0eec310937a9a4b4a8c3ad929e99c7338c7df81771f91286650c833d1a49378e3a487450bc5377e53285528cd719ac2564dd98e9a12b26e9c6650bc536e61f3869e9a430bb46904db38052059a6d7c4ad06f616643a64da986d2079a6d3c26b116e0eec3db868f0d2e1c142f14da38f5a1edc2564d3b8e0e1e12691cd23066e355a506c1d103be28340be4d399a7605ec69c4a4380c6290a664ccc924461d7490b4cc98eb61d8490d433999920ce45954d998eb647ea6c3c6a10ee6178a6c1c87d2c6e3d9a158c75b0bd20ac26bfc975121a1a826bac17321711a26344927a9abb0ba461e4ce999d2417a680c03b1a0134f60bd817321e934ee7e881771ff934e60b990d29a6f089c04f8599064a25d42f14d139a2647ba698c227013e079c51685d49a5f16f431b48bd82ea22f49bf80769a5b0bbc8564d2785d656aa68fc60f1a0129fe997875914fe2302550caa12425344e90684712405342e3d786869a0317ac7a54cf1ad622932674c75b20c533962c5824299b33574693833d16b9333e0878030997b03e407b81e6991b063c3b49518980728cc3e04bfb8d56358a5f9c4e30a2d2cc66218c29185a0cec61e4a5b8752585c1834a3d966230f24d5ca650aa109361268a5b13560cf451e4bed8ef61532177c2eb05de45625f4d5eb04392e4669696f91e012e1e6ae83391a712dfe197861b0c952de63cc879725452dc63f4855296df1a8c28b4b518cca5982055c03f01552d0e483853295e700fcab296709553044461e4aa78ca24c6a551d35508d92a8617b90ce953f0bdc90d4a9ba52e439c944908d252a2a6c8a84a9d8b320b221b8c37104cd21368ab91530f32447a097c77b0aa500f608181b3007a2124426812e825301fc0944a99a68651247cf41119532044254dc103199d2a6629585251a252a5e17582d321812a5622d854e952759dc6428c7d0a423202547c5690ab62f82543c19b032e00c253fd2df0b69290e289950288d702542354a258bf66042510c5ad0b56073cac34a1986720d1469b4a1781a603ea50ac3b902b2079a509c29515792836099813906b1282685d8a8721510efe15a8397077d2806290852f170d27f626896c093ef13442bd957893e70d8c9a149f18bf258c24f6c3590511277613d97fe935b0b5c4d6406180c201740f349d5912222624e9c5f527f9272e698833d16e1271e3bc83990f8926de3b583892a6126be6418c790cfa321a4d4c2f729d5269e23484670cd615424cac99502f605dc7e64995a3063f924c6c5f3043d01c60388a8e8c4301c4310436180e20d824c1c071302925d60389826921b01c4c1548cd80e25b32454c0712fe521e603897a68a3b01c428e485380e23c7a405c0712e811fd603896d48e0b01c4382468780e25d5a2ebc0712e89175603891428b4301c4965459f80e24e6a2cdc0711e9d166603894c8822b01c408a459780e2532a2cac0711305162e03893c28a0f01c49a244cd80e24ba2256c0710fe9079e03881e6824f0044093444580e22a3c208444180e2085c3d287af0d1e4f0c2f144198bd212b438d41e3980611120eac5eb07c5) (q (ReplayFast.packedGroup 6 0x2bac7548b1685430a845e68af5067a2f6a5e8cbd11aad02de123920123be0a6400086c70dc202dc14b86450c823354a95902914ba1964b088e5b0826005c0108a630c9a1036be1888b1f9102de36e920105320a5c3228641081a02dc32c8a5c881b0a5c66a40b7aa56000420684132eee005c05b8eb514c53d2e19583291bc6077c3318f4aa407077c7a54d6595862e5e56883451559024604881e696772cec6b28b9716c135961a1833f1ac933d65d480a515852cee61e8cf5068a2cea5cbc341172d4806324843a956b07b455a51ff83f607c455551fd8ac636f28f8c6e1048d47ae3df945aa3bf091c3248f509f5f3ebc18551d1a77618da8e7c7210e4e178a8e5c2cd2baa606a711c5f31c4608928e3d10d05ae44e26e7c3031b9e0c2a269c72509a613da75ac4132f46017c22a887c9a875cb4bd14bd3a02a4a54445915096cf4a54846848325212d5eae8822087cb2f4c1f2852f17a90f961f28eb516ce0e045ab4bd597aa350a80fd01f20450186011806085471d7415151c58f721a7a2e6c3510b9a08928dec80f0d3d46e640787bf0b551e163368784a36b58dc20651b38b061f228d6c201102a0f1a8d4c4ef30bd469635c82992eee4caa8ced26309fe4a2a8cac2cf0751460e0e981e1030945e60e89410a2e7187471749fd85f24c3a12ec25d05111f2e36187cb01c65cf239fc73f13f937969f58de507f545ae2d085e29f4f378c197440daa5610347d38625065d456e76c968f0511271619589c50651452e361914a94870cac5218328a2833f942119140a297038c144514787ce02e289fd4bf0bc538de05c84ed227e4caa4dcc5151372145a030c021034201826d4cde306550c9e0ec8288850b0f0c1e08e37054a5aec14284ad064e36a28a2c5111979450e7e282cc8177022c05d4b43918a1d645a1513f811a127a38fc08b1dad1c6638f85b90e3117162bd85c49cbf04fc72f44cd81ee133289dc27f2d9d44b63569030a253293c06c511b89ce4c5288ac6ad19ad035e06b94daa223045c1bc510fae9e44841749162a1bf3f141654a9995325ffc7ae4d51870a0e446a84d6b949e12ea6a1d0df1a860e246b550738bb241ca883d3e90f8943de8d682df219d4346179971695432a8488f4fcd9f9a42ae86890aaa1eb5bbc89950f1976a063462f4ee5a29211ec8ab4bbd9dca444a504c6ad0d562ef2092d28b234a49dc09291d693b3276450450e58b0212a286fcbd517b5436e3d787a51c2d435e22b84bea1a311fcb1c4401880211542f1454b89f6152c27b50cd87723f14a9e4e518fd63942861c5c727f126de65b904b136d3f160898fc4a0af415c34f50bf893e1304c1450bd88b2068263ed65d160d2c5663e8b152c522c7258ac5250a622c5285dc60112ea1e9434d50b98bda531411050b5adfe1bfc793c11702263c9c163454b8a96136a857d12f2fa240ea853d0a722a13e464088f908cd75ac434346678cce19aa855d06908f248c284cd243213249e2854c3452d5d3bfe77f8b88a14f2d9491f50a5821e5c7a851c7b91c9d37a62e38de898fb31f4587852919094276846927508f24a427c2cf8518cd385e1dc8e16a137483484781b121d1426623a9090a04f3b74813821ca11342740d890f0a10f0354486508190025fea18ed6750639399e1858e67060d409e01f8043204d41f6a2483a4a0f72c441a28c68a0ef439c84681b1241541d66498b110a52322a839c5cb0d3541aebc584a0a0cf48fca499150807b439c8469275252200f49445065949e130282bc6010f5e25d434e4a639bc6298a828c4fb09ee15d426d504bac0e32d2824cba3187e0e246154a7f884a29fa220c69708810fd617683f4a08f1084c024cf18db233c27d4c5f32f79111e2b3844694d71b0c5354a8b8afa2a2a52ac74b14a91c1e3838fa89b8f20046e349fd83e24d6a3bfc77f13f92a560ce8a94938f20444e343fd901e0ff2198d039066140f62499782938b018c4e25039853200024ccc6910d160a6400085e28b17089c2c545c383da2662263c5c3098d40de109976281eb010c07a50318ace3e62524d697149140b67cd8c748d1311bc3445029a6ea4a527fecf5d1f3d11b6251846d1fab15ec2544fd1a70248fa4d1c30713460c2a44bcebd112e5d8274bce97042e0ca22aac55509ba154a7e6d277211e11d49204d338aaa13840974d2386520cbc10d8de294c75a5c5314b63867e2dca199cd23066634ca5a5cb4b16c53f1608b81e69f7f17643368eb909593ef63828bec9f771a8c28c412988f604a208ac4f3022a14223cdc7fd0f353ee66338c85068230ba50ecc8518ce0cec62249fb8e9654ca4cfc99f143a0d144fd4fb7acc62c74b578c7494731a444068a39146653427d9cb1919620d146384b59901a089c04f821716b137be6f784ac9f2f30fc7cb8c2c9c1f54a4707438d871a5a2463b4fb1809202ea7d7c30707360b327d4c367058d119e04a846695472a8c2f14fa38bf61a82285cc39187a142c5834fa1a2424e048f94f8b9f162c327cec2b527093e6e5dc838f1971336e1c08cda9f2f0e3c5d14f918eee12b27c5cb1f071e2baa7c2cc87071e2eaa1c6c38d07162eea7bfd71d0f85299e9089059090247ba09cc7e314cd04ce09c813300613dde6478b5318d13dce7fd920b084247fa7b8d36515253d8650a960d27b9265e4cb83a89ea3) (ReplayFast.packedGroup 6 0x1a7c07289b1166203948bc84c281cb039434f867322b65bdc61e828b198a200c2358c3aa2b74cc4072c69f01ca26c48ad40e581ca110c34f91ff22b54c6ead492b6a517180c2759232a3ff0a2c9df92b7039a398c6e693b3003251b28adc0e508861a7c95b8e63021e56a49a285fb1db24c6c9d987db03ae55fc14e4ee39832323c64886ad1986335a048c0911b665f62261c29d046e091c2fd915a81cb060c072446b957a30c460797fb17450396339869f08d62a8426180e4998707dc8ff4cbb85920b1c08b93b281cb30f49df888303d20a2c66280e525160cf465d40e5987a33144018ee301ca14bc5778b3d2ff62c82261caa10d3e11ac14593bf110607a40e884c31983180c66044c3987a19cc66288030d3e20441da869d2d1e198c4ba8f910e962f142d38923124a23fc4aa84c2998317ec21d44c3987a200c5088cc3251658fc1f98c3b308a335c88a86a5098633029a2c247267b08dc14e531b9db25a3c703844300020b2c69b859703b24c6a99cc37f185911ae5509330850f0a1ca6d409188d60244bec533593da0a72999c24526114cc661e8b07068a30b2990c2372a554c6e8ad829ca40b2c1c61d8c39240a30ca605d159212a49f46059246a59b4b3461e4b938ab22e4a98bd12305da48827a1c7db1e854c36c1882e905da447a945cb3d222a2c825b6d153253a423c5b6928a9b7b301c2b08dbc95e32bc41665309a6125c52768c5671da14c263ae8761254137ee2b38559180133866fd8378997732ec88a8ce09caf395c92152ff82b24ba66f18a56a5cb480c19452e1848a54aa96cc643047e091a966cb25068a2c825e0cbc1068a2bba858c435210757f41234d959f8a0b1254fca9f210659e48584aaf9b2a2aba965c4050a294b16a8d94bea57b0764a5f4dbfa1ce4a240818dbe9f7b433c9058ffb02ea3ef26dfd151211a36fc9494b278d561ab4593502388564a427decaa120452f1e2e98b711f792f165e38bc4a047447c7fd9213204645d254fd0d3153e44825e3c5590ace2f1a942c70902364a02383c7072da23872940c0dd24df293c43e522ba272137451051398a2a145c3ed961ca26b203c51997188cab47f432a50238bee3d4a6cfd26f2045363698a8b889ab758dc25f8d4695cb2b946ad8d9f1222363218ed0a50639263e915898f227217a489a51f5a3ea4e04891526b81ba130292dc3b705893b068f78ec1223d3f467e89150a19749ac8a84ff3a23e06dc81d4e1babb6087a6dfc5ed1c35106e20d8ff29b3b13c487b84da95af432c0ba8ff8955f36742b08dbe81cb30f456b852f155d017e02f80e49a2b12dc2194cc39986564c68a51fd836a06dc81551258f4a1ebc40550f7ae1613ea66eccdd0061420687b82f105b243026e4c7d12841346e8fe8dc89a1b20043694cc5987a33145e48d1b1a1a420456b4f91876a3e442be84aea067160427d4ddba24253ac8f9451d844e027c2e996350a39351e7ab93152bf9342667d803510ef21dcadd4be7add62f9c212842b20052f9e921842720310e1e6848d47070e2f9a6a3c391070a351a1e7d03324b6449487d911d1fb633ec6ed83cea4b709a4915925a85b70b6c856527fa5824cfc279523ba1b226948564dcb9b8e1ff44038dca81c348ec25640dd81ba038293bd5990e31017602e84c0a4d7269491f525da542491c214901ca4b708844d2886723ee45c4b808ff8a4af49044d291528b831f742e04ffd9ffa4d0a819d033134a414a257c7db095d492e7a18518a477162c36252398c36243291bc0990d4548d62fb95db04490f2e1e583d1247948ce51987c4a45f47bc4d2911ea457263c2fb85ed24ad489e7ff91f508524872911d123134a47d28f3c7db23cd48160fb9844a3cf1f8c3f58deea22f0eccbd450d1814a03ba1e7c98f079d0b7686891e705ba445a8f3d1e705b2458a868d21b235e0b848904f438fc61fac3f78dee845708ac791446b8cc611aa793cf27059132fe31085e295432a84868915905ea42b21bac2b51e861f8c1ba4b25997e33341a18b2496132c2419ac3350686313a8e8cc3119260d0c588437181260dc27bfc80d1efd469602b861123a1366e56680a5176902de05b82469b23366c2928d90a27f28cc3e14cdd9456019a547cde328dd02de05b86e5280e2a3a199c33319ba30f2506ca0d05113ad679194931d152a3e9028649052e1b8414c8a8f01724692547c0b703060a5c9028a8f07520e7c3bc86e1053253b471b85872671337666e833b19dd165e2cb913e951f481432080b70c920a5c3708a8f1d6a46968d290291862324c1a08c68a34b2a4ca958b309d6b02dc14b86490c8a190490286dd053200047dc8b310cb254aca378eb51bc52a3e0c186e10532026c05c933b234a4cac208808d0cb238dc24f8a850af62a3a90bc685266e26325c6cb8d10d54816b5980b6a403043c42951dfa0b23f26b2f8c789c5f104c7178021034114fe237853e9e530d7c79440b7848e1b8405b4ea9857236a25b4c131267102de14b8fb71d52192429f8fc9016e2c5481440b79d52192432282970a7e0a6405b881325fa073c167864100021b1c50c8b692cf6396cb0885e304d219347114fc9852e54ac66a4ea9938202da62ad7ff09411e161b7878497572eac1c48c549d4b3a946e74bd197a22d8eb708b6318792c265848b1d066e2c1a5e6cb19163a))) (q (ReplayFast.packedGroup 6 0x48724eccf9713b2316291bc30f2315338610b80650061236641888d898b34f7c99c4baf814e3382070c227013e25d4070438198d62ebc1c08c5897f72ed46388caf17f63262070c7b70f5a368c14180e0a40f0bec3be52058bea3caa86fccaf0c6232c2787c65515422e8a049c09306da3c3c86f4f61a7ba51bc3ed87031ec20f1a820d3b720813e5e1c68f96a4072f9c836d5a50cb1410614a8183027a2cc26b8d01d1fc20b847fa4d6f8e4241926a9c4a324f630c25d5ccc51c85129e5d58c8688b715ec22d84a688970a541d442a3a0da112c151904098a715343d6960e97bb34fc6a98bdd1ae235ba1c2cc53070a2ea28f0c7db0fc65184a6b50bb9eae0a248a596e49d7f3afc9034c29851a5ffa515c7e30fb242ea0a9cc33186a30a40a98c0e830328ac5238180a2bb4f641d4515b852a2cc28a0c5d30b96192c1d850819eae091a739cca922b6323a16cc65305b137ee8f092a705c245726dac69f1c0e48ca578c69f08863b645784dad8c063b626d5d1410856107c7ef4d7d8eb24542645cc8b192631e464881c71911279e0ad89e70a4a2a5451544c3aace130a16dd08122260b6c88f4d77a41a43a417891528a4b1ce42ad8d7d0a4a36d47398daa97f31ab46b14bdf97f214ac2908bde97f335dc734855d17f135de6c0851f1b592f7e5ef855d1aed36ee2b08dba96c315846544ab18b3a37ec6cb41f583ea2ac256ec1f516c207cc56e411d83be047406e4ab583d62ad26ecc4d10ef6376254ccf9f15324d0a83acbad20ea5b2a5b0c1f515622d828ffc7fd0b5147de0f99116a2cb2ed4659838918bd135601484d51f75057e985815e9897312c658509b87fe35aa6b9cd731c5530ae81d909505ee40aa558c1fb15612a7692d8a9c8e831d045e2cbc518711d066198c31181e30dc3a08c2a997f25d465f504f8b0e13ea7dfc5870179034606280d115913c563a4887896bb51e46544993952e264a5a4cb4916b930269d0917901312fae850904f05c240fa2afc58b0485111e78a81e3888e078c5f58c090abe2ff27ced309261a30f25e0cbc118793dc63f384329b7f36fc9054ef5a2460b4c8d84ea1a62e0ba41729164980b3e4428b4bd997fe30125ebcbd90ab22f5a741c837001a01d26f2c2450875374e2f694c30c712f3e1dc8de4970f2f3c5c346f78f2a1bda6e5cf43250d2abeaa98aa0888f111c5574d498e8e4b2a12ec59d1b95036e06d825c94d70e646a4466981c629aa143c669050d333e10d8cce9b5f08646e9425784ae0002171c3b71b5d08b6171822c9a671dec6994e0b9ee23d426c1c4171b0504e63f581389bd719a47df4de5901a3a8269bc7b31bd532362b18c8c9a63085c6984733843634da37bc5ef0e650b6616c86f6802b180400a4cf387363e72038c7ef00e1301e23e8ef497030a646794a378a563a0a454c6a70d52219236bd30d1b85130e6598ca90ac62ed20b3c0bd07ce059c05e84c317020c2c181810f115241cc000813f0dae12549e6933b229a0c2c181810f087610cc2fd824518024a04a5f87e72a56373a36bc4c3170202f40b3830b0606043c45484a10cc65ed421d416797020c0c18584c3017a043c278813f2bae1c2460384a126760a741ac8167039e082c2d587db0fb255fc51b4167a79a3a6c0b385110865059e09f914d02ce1b5c3f29558980f1c240008663087630062fd88a6970302f4237841717024c34ad1909a9703443c7e848a98d1e1a5c454455b9702301c606855b1801333661e8c390a5e2c1a261c0bd0b0e379483980bd092e130c9c3846f082e000421d84330bf60914bda8e43214e0c2c991952b080e397c6e7819b297d302e5508dcd256d130e6f280bd092e10ec21982450b0e17ec05e9387093a125c24884170ce641ccbda96991c86382c9c38417098654ac66691f7187a1d746054e0b9c1628448654e0b95424adc0a88e63258a1f9a6f2c0bd0b0202f424b8e0b09220a7425f8001087610cc3218587048a17ec83988192f6a5c9cb4c8e431bca47fc1fd92bd1b9d382e05e8581017a125c21d84330bf6091470585871c85382e14e85870bf62064bda97272d320fec7058b2ca3ef4c6c5504ccda21e48125e7c345179d0ce619c8ccc8807100c93551118fba5392855d115308a306a84dd24729264562825d2412926454a454d3bf039e20441da89c70b8212bc52b88a89f23075c0ef923682cf4cec09b81671d353b8e2e0969897d300fc5f44e01876a17044e3881110a5370e8f79493223d366eabf81df2ab1346e61f8ba30ad230e23afc0190ebd2e0668d85690aba370a514c66315211f361649111058d1b5e24a8e932e55195632a909a89871f341ff81d1145103961c2839118c902f607296b30d3e03945c093bf03a2073c0f4828b0172000470384c310224a2c9c382cf082e19cc70090cb2646363c82586d71b3602f460590ab0eba50843558c9c817b3dbc05e8f9097031a7cb8784c30d3e19cc5c084af23ee180c02684e50d3a3b643318cd50172000498a9203264655fc84e8ee2a3ef1a7c5c084af01ca0b3c20b80b924ae432c9178e012646363c54191f69703130c27580e5059e138405c8417219638049918d8f19ea4c545c051ffa63e34dca9551f79b3606dc2ac8bb29b3336648fb515b8ac22ed2662c665270a52a2289c51303cd130e18580e488d705dc0bd8fd281cb) (q (ReplayFast.packedGroup 6 0x3b64b47890d060a27647de490d9f3e575c287890ca7c34c249e7524ba49607846f753db840a0f1a9ecd0730b0e110a9eac655005d2eee3318bbaa77307ac0f78b0ca6ef13ac5da830b26332a8461e52cf86024b362778302820b30f461c8105186947fe54393b2a3cf178c52280daa34317cc01f82e5107a21ac112516ba3ce14526c3c6611b0d3c2e5c08f0aa2d3003403493189fdb0bc49054e6b8bee4a5a12cc029003209644f64d9793ae3d5a6bac1b1005d34263cb871897d717dc01c8e6a9777180c246869c97731334aca4bb78ea212743df94fe976b1efc24b869e97634ee45374ba9891e4c1241ec07d259e20f44a28d4b015a0e24bde4b2b8ca619448d04b25a59a2c941a0833f16552e9ea1b9392974b20343734ba381e2615456e4ba1ace62d5e26a8ef895d700c411e82cc95731f6cc2d47b18f621e9c343916a9563015c49c4a818be62d5a509c23b05111e3611c829c8de70a74327c281048d142e522829c89fb00fcaf694ce820b2a0461d8fb7160e0a2c60786ad0766052c39b84fd0a5e07dc401859d0b1a580c285850d123e24949b8892d258e255450986f30d5a0ecc0fb9593018a5f749c980f330aa09e432793db0bce01f403581050f192a065838345052e30b24e7cc3d160e30ec6178c0f14e22af24e6c3970341242e9f5824691a31d843ae9168917735d47f648b1864a090a1c5c38b005d21de5588d968ab31f843f487c489673e5c6644321a11200ba139c80d0bfa1e9434586d91a1645aa02dc32100b500be2598aeb0ab22ee41398bb909662bac9c38bb5005e4d9c5d8437589da2112017c521005d0cee276898a84e70d045d440a3848a02da017c02f176e028c5d2829717520cec5dc40a39772028c5d484b315d6410455c81fb10ee2eec8ff892b1176247c9b8802f176e16741a08ba311620a3c5d080c512162e9c1ba97e90492089c13948b186fa22c2051c02f014521de5dc84b315d600bc5db829717521674458837d06820cec5d18ba510ee1ca4ac14877901a27342598aeb02b221dc97485d10e5644fa43bc68b0d224ba2017cbb911a22e8c1a08ba9051612cc5758bb920822ae40fd963d11a22e8c1a08ba9005e21dc49292c7123e4dc45d089cf0d5a4e4c06297dd12f2342407848d189665acc5754877977212cc57583370ab35acc5d144b397722a044688bb509662edc2ac8ab92c060d145d4802f124a4b1c48f93710a5e07dc186828b1742273c356939312f20314bee806b19f621dc07844b389662ee25d9c35d272529c606286ad14e123464688bb880b70ffc9bb805b09812a0619e8ba4939f2d3c5d048d1a70e0d145d4432187fe0c822accbb9068a0a545d444b3868a0a5c5d443218fba1facb0f402f805e028e14b8bb6805f0ed4237802f15d6410410080b906422eec97680a313622e8c2ab855907322ecc3bb936522f24e840c19349176236542a8852109ce13945f5402f867a0a2c5d0802f052a2ae2017d603124a4b1c0fb80c501e601a4c2a8ba512aa247c4739371124623fc29788032b261ab4bee847b096609e43168227046a54ac43d8bb111a200ba051c8030b1a273c0b4904104022ae40fd85a7123e24949b88955052e2edc14593bf17420e641d980c51de24e4cac986ad2e722e9c54080a304f238e4308805726ca01d45d8882f0e6e3b2c3b7892c86432ae42b287fd03f6169c492895506420a2c5d053d38cc660ba7b8cf7108754f0e8209441264529e62ee8a79014d4ef63298254a7770a6427684a10952198c6ee48a5914a50ba0d3d693034d256e0d3895b2879386e2fb8e1aa76f17dc10f93ad90da253438d95970dda474a584c2cf16114936b298b18805b4b440164c7d961231f284fc34518ed371684f924c815300fc6e280a8a7375694840509fa13e59949275379a6f24a5284fc47f08fa427a53ac57509a229d42d887e32c9128de5638c79192628dc6474939807224e29cbc587138d49ce24b8ee280bb57f402e8242a20f5ae48534309a20e0c2208ec1d90239403e5758ba5067a2ee20ddc1ed014a06ea6fdcdfb083e10ac80750f5ae4a2f92812c3eb009d14c62988c929bf749cc2109024899b41042664beb97d637ec23f90f4a7171f6cc11537f90064dfa869c04d26e93b0e3018ec294032d349e785591401422686995692111434e869905d036648529bfc80719694dd62ff83f0a6b71ab4aec53478d3a198c89450fb931e4d1c9ad949321f6015c7ed536188724c129add2f9268e558ca498fdaa68f4d1c88e53598b124d460f1920c9c5346248a88e29202934a66948c92a6975cbc7218baea58b101c9625347a2e238a47fc531b8f6e1eb43478deea62f5cbc3018e3f1c861df283dc3d71955355e5f28d571b020f5c6c54d29a08241ea458cbb516a62ea2216c6311a5222c421645318a6231e2049d65702ca024c0f34dbd87d629a26ddcc2518ea324c65a8bb92f9a51f25ffd68b18e52ac65588dbc97b32f645ff8dbaa597159c73952c58d465bea1c2c37f070a4ce25b0c56716c11e162cc878509592c86590948916694af6aee8c768a6314c458852a78c2208d2380c50f0c4a1c043a6528ba0820a6458d9287996a496e1a28c72a4af1f743f287c2a44317cca2a9670a43b188420942d1a95e44ba092d1d705a204928d8c07f29f93166b28830a856346c48bb92210562) (ReplayFast.packedGroup 6 0x13e43f98b81053200044cd87e30fde3d0c2eb8f6693371a5436d859b13360d846d189bf8f4a3a94598499b9e4635ccbe047f38db61fca27cc7e90db60a5c27c87f396b202da27ccb45066604f43958307061613e41cd95d48fd31b8414786db08721b841238b592bf91c2e0178e7325964d7a2f8d31f0e6654aa29ed1fd005d103e7ab914b081e42ea280c18f18b9085610a8df4888f4fac19543e582c20ca20f2c3870e7248520edc53d0aca2e4a0b8c4270be2140208cce8b13363e4c04d811902e23ba417081191e4617e40238e1310da2534acb875d1ef5046604f8227048e17fc27581e103a606143f092fd1ef628044cd87e90fe607940ed87ef09ca14642a88b89137e190c1f3842f09824dcc1f2870b0232178a1f2c99b0fd20edc3f083b5037a1f141f2844682331fa43f995c71d0e19c408c94fe9403027c11381e10fc2074c3f78a010c9202dc7bd92fd030a139428c8b8894030a6404d8f1d14025dac0b84a019e3a266c1db83b9140256fc55795fa9403571c4cd87e903b60ed4785830293b3028c743499b9ef607843f081d30fde139c27684ef0a3216c47918e8b13360b3c09e94eb082e2e224cdc1e103a60614478c3b9076a2cb23b7c85d013d16e621585bd0b723b821c9c7fb10120e4a155c76f0556543a414c23f151d1c7e020882884e7180413991248b4f1fcc3ee87eb0db23a02289d32d00fe56f2143c4bb050e12f226ac27b048d0b7628984ac828304340a041518bc2054482087c915722a148d984d509c2380c478810526460b7226ad0411336410414a931f165905462f087c902a213ac26a41518bc246cc8208151020a4c8c88741518bc22ae43e4925702a24104bc985a709c2380c47845a782be0fcc3e485572366410427b933f26861de453587c31a9a1fdc550952b046e30f461c85a7123e239c5908345165d13562f091b3014e2ae43e483eb09ba276498a8fbb0a321354162819b0e3e4eca4ecd041133704149918a9e921b20449ed419f833e067457545e180e20ac67a080d282a30f9c2f08a8481a7034c013885b02a212bc05380710532528c6a78e07088636d434e8ed9226a24344088663297e50a421c841727d6105476b93e1065e008c66482cd0561034e013885b02a2170425780a700e20a64bc98a832946353c7b78ed908760fac7c884d501a6146c04c8ef891e33b5c28c485b80e2054414c87ad0f6e042c9b7828d2946353c21c8443197e216c3a5908290b70544a518d4f02160a64221890d0ab3242c21c40e1a532405c8a988f1248101c62f083e70532156422186030d3a177448683eb2bca1edc0a8824701c201c421c45e182a210ea2acc151004e1564a5185e08ab303e49df80270ab203dc0a885c1014e0a643ec828d2aa2216c4cd844313b210ec21c83eb13ae544c18249d9851a55444ec80d92eee5f647ae962d06162a8461e9339199127669f5843893370544a51485b82a2091a158c8770561178605382991a9e36d2182cfc522862bac19187f482a317ec820830510221edc05381190d1e054476b82451f4e33520a8c11901620c143db80a70d1e0f9c2fd8027208251d427881510c3a3004b3e971282330c143db88110fc21f643ed85fb004e0a64221934d1db2266c08c842f09f613c47378553228a367208cc673004e0c143ed87d910221edc407829908864d342fd8ed9014e24344cd809b0c56105c21983db07d6544c122828d0232154cb618a648233046498585e08233410414c80e7261a27645c581190da235344ac88e50912280442d49d9a2a239ac714499b9e823b5c12293b3065e17866e78b4c877713c42878d9c860b0a642f08305088617ec73c85dd121a009c6da934d288219cc5b8862b07720eec1da837d20820a646a68f811432216e5ec8b6114125aac5eb4305852a009c2fd82990bc2381c221934d2d1e39e42ee830513b2266c6da837d121a51043158673208235345fd8b6116962e44084885b19b12fee8208305054127666ec8ef2860b17ec2f082991cf217744ba8027051a36d41be8443121a510431586730e960a5482093232082353414c830517f5266e2f082951a511786a3a85e10162276434783e708de17ec0139041082e187427881510bc60b3c06a8eb50e0917864ec82450bc21a3c1f385fb004e3d04250936f28ea13c430e967d1466178c3e2870513360354148827f132d266e1f38027053251d42788df113352766053801d048a17841f3846f004e410420b947509e2054416780d51d6a266e3808da28bc30f9c01389d904361784b2b8d5f03ae3b5c24a899b1b39357e10d832893b31a3c2fd8f311f4d0546b62904e804f05441228026921b0a649a34151853210ec9849376804f161c14c8151004e199473c8438804f05443df80272766075cb7d80a7032e066c01883eb0865009e486815105324f643df80a7149a161c9a680270c56160c2ab867320820a546a6838113b12d368208b2c93b3105c21984eb1f7924360a8843887032d346af810907010c16855928a82a315f42c387bf0f6a4f6c1828151027e13ac14c93d9087613ac3df87b5014e0a642fd934d22523b6420b890d0fce5b0c9e19106921b029c203952b23fe373a0a8c4eb014e410414c875f02a25f649ec82470bf644a47b8952b16590c162c387bf0f6a4f6c2be8247085e13dc2fd8299082e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13b427487b90dc2060c33985fd0c56155c3868e432e5e1a6c32690a30c960b3c20b802f11a22654671902716ca219c45d92e700fa42146ea825306a626dc8b28caf19521b3c65949b783fe26da468cb19163607fc556438191a229e47a0858101261ee43708a250bfa18ac27485572e5e1a6cb4c829501b2428cbe38417070223c690383a4870341046a6867326960e0491748d18f725782453c4ed24811fbe1f684f0850f555cbff82868fc3358456f40f1a91e03c2294c0051a850ee62f895fc876f56bc56c852919d90ed60268dcc83c31ae4453983682ff2344c0e417d9c2a5c6a04fc17d02fe027a0e9c1fd10da2534175875b0f261c62064c75b21dd027e8c1809f019207841db87e103a60ee43f783b51ef616c45c496a50a32472c27184e5060e28f41cf8aae845343d4ab5822915f9221e17b8c008edf0c1c59646778f260fd20bfc4eb019105f60f081d302fa0ee41da8cd482332e1c5a48b84813f3a2c443811903c2074c0bf88f11bee074c064876f110e04640f0817f1ef61fbc217851b0cee027c3248a1107ce3e346208b210d3d027e7bd8417013e05ec6afc5f31ea523c616788f0910f4dbc4438e8693b301743b648878c921dba33bc7e103a64bf2064c0c91abd17ae2f595068193276433b8f230192027c0208f7b1e8a10944434d5f93b23e1a064c0c91c55353e3ae87188bf317e4023822110de231c4c349d99a9e4dbc4ec4d4f8136032608c80c89a873954ad64d2985f25832682c15f1ff933ce7a18fba99cb11ec9964cd9a0d206c48f74a65879a183c765403794ca42b401b8fe0998b1ab413c4cbf8c1e107c31c4c5d8bc628cc4ba87c6989f126405c4c49a122312424184e92531312684884832542312487584eb253131262418c4925264554614c5ef1851312694c84dd251923ee2f995f111f50b662f982d897af0beca024473a4f211cc921929317ae13a495091550be613ac26e90eb251a30a647c89569803010c4ab95ab1d0621ba5fdc75d0e352f66186824297af49e423b929897734c4447d887112ad23e6436894d10de010c17b86ed11f221fa5d5d0410532556a5d1c0a723fd2e4e01591e6842b0f4410a459b8be6166a013c7b9004d2e2e2f58db6936726cc97f4add84023d82201c02508052ad61cc97e283eb2b742ce81f48d7b07c455a40db8d7a036a049c29901252dc608c8bb8969b076485f4597814e165a5a3c3b71e91100e00b8402967f086c942451dabfa1472510c1191d35229e30e8d428ebf029c89f46b38c02436a2a5c29901264bdc9ef869a89f746d4985440b838a2cfa1e7cc4f0a4231221d8c647114d0a4640087fb1b1505466d59154812f527404b40fb8d2e202a04bc5810cca2a442d587d9012e549426a947a812f160472185ab0fb219945488d4f270e51a43018be71f0a024c5c0860120e6073410c84fb21ee36749e68a2109425ffc04b97470816397c1d4837705920c3411b83ce8127024cac686b281af36a459640938cca035c359846f168e039c04982cf02a20a442e386030bf61a5c21d8be701f63e1487d8ed304f62604010984104850a463328e4302a20a3404994a919e624340cbd04119a9054635986651d1e024c167846f20820a3413294a92cc200847aa8a911c865cbc98b8d4f048e090c98f8b891fa1024e14686b30126054434b844a82a3554476b80930d661994b3094a91c865ffc3df95c304ca0084aa88e97169a12841f38e7081270a34332809304ca00840a88a912e5e0ec20a8c66504ca00a401094a901262d1c66282c92572091c0a8885e81271acc10c80930d2e3cc43328219051a0994a548cc5004200a45b88fa681271acc5a386651522390c8398d4f0c062f9c9f880fb1f0a024c2ab828d208209943af8aa1147a341207dc291040a554407d409397020864798809318521282049c66527e2570c07c8e21197a133404981970a951ace82086650d3e381c73c8ed91a9e180c5f393f10d6603ec7a08205048e0a3476989810042090cb218bd097035d44b5a4b71a572178c11f82c896c319541504b59a2820b225a6c7790f6e33941234b479d6218043328219168e5ed4ae187a50f5e16842f186ff051a33125a3cb4d0c02390cae18ed91a162d1a5a6ceb10c02390c76c95c304fe2eac37f8b478882091a597d65511052c86395807095d7180c5dd9128954f1a5c5198dee8d8b197c3624a9f8fc61f6c3478d668edb180c3b64a8381e64e7c0d44a658072010c7e94a09a1ce3fb48a84a01885640424dfc1fb29222e8a4cdcfc921191fce3f991550bd644ba3f9c5ed0bf2490a3f4d3870539175e300869a88bf4d5422f459b88f601fcb388aa70ca211ec27e8563244113e63b092be861305ec49c422b85a64772048c5fb2dba192c91c8de880bb1b8414c80010d2a203434586910fd201741f88017051e1b6c04887ab1c2e1eac123876f19c9024634a87e90d2201741f8828f0db6006c00b9341170220343708247044e2d6404f8ce5168e1e941848f0e80bb01743df822b0afa160c3d587b90fd22e04348868b101a1a5414c80010db60a5c70b830b2b061384105924b17123dec04896b9143108ae02e87bf0f721b847ce405d852e1b8427c87f30db6175c02e859b04561eb44df422b84560d8202ec80d0fe61b6c14787e3016e162c02e45d78fd21b84406868b0d22) (ReplayFast.packedGroup 6 0x3c9207ac3f91f2a03d47c781c31c5a3a340de8f7509c239744d48df9084e3df20dec0470b1e5dfc29a94c708de2ee447d8f5f1cba0b84179808d28fe3bac788904103790fe67ca80f51f1e3e0c1fc8f2508fa5df4224c917118a22ea1fccf8301ea3e3c7ca81c31c5a14cc72e84490f260fe42ff8f891efa11e46fc444988de123c22443f9a60a0fe46fc8f890f2611e47be43f9882e164c2c8858d085e3df46fc8f4702ea0fe2299c1c31c5a012c7c180f51f1e3e542728f751e2e11bc23b942d1ebd11262248f5e88f31d642c8858d085614cc48389051276257c96e41c39f2a03d47c7863f1f063a3423c8f750386246c48b891910e2251c4b1940112521b243eb82cf1e223b244f98eea8c7f3e5407a8f8f1d1a18fc79280410bde120499488c910e211e47ba895709c2397231fc47909ba3dd223cc4791e4a18fc7c18f7d09d639746148e8c8c7f120c78b44798082120429a42f580fe164c2c784792ede23720e1c4832ef903d67ca81c301ea1c5479285f5082e38b402088d7282e3d7c7ba866305ea12447c188e10f0e2d0c7c485fb1522169c81c863f0dbe1c142f142f58bea105c46b8f5f0cc60104a0b8f750db23e2417a8f7c8db339e47d1863f101a266436c87048e2b03d41f38f7d038638b430180f51f2a20847af807f0eba105c2c9858f0b2216342998903120a4bac4af978708a23b242db85bf0e2a3bba410cf7d1f2a2eec3708f890eb21db42c6970f196103d607a8ae7038620847ca42f58b22163417a48dd8b1e163423c9772904338b47af8f250bea208207acae703863e542c788f916ee38b47af8f8911ba3e0c26e8f750dc23a3407a8bb51e212dde7168b77092e3d7c46e8f8296ef180c9a08e5c91f32b9c0e18f950bd238b47af8df911ba3e0c27584dd1cba3dd47468f7d11f25e0246ec58f0b1a11e446e977495cf070c7ca8e2d15ce3c944ecc9d917752b9e5738f891d1a01045bb886d13912dde2c8858d120e3df43ac84250a652d0e02092e3119221c44e48e8c95cf198cbda86630f0e23847c184910dc239e2470c58f0b1a4b8c23f964091bb237447b89172efe15bc7ba81b309ca3972410c47525065dd23eac5f50bb620849c447cf9e864a921fece2d1f0611fc79242f5884a2d0c2ed41c98bee23e20e1cf9503861f3c3ea81c900e20bd424a934d16ee15b42c8858d1e4a0ff47c48e8d008e37e421494171af213447ba42f583861f3c3ea878711c207242b68f5f05ea3c922b6c0711e690bd60e18ec92f0e4bac45f88dd122e23dc4a68f950f9e1f543c3977f1eea15b47c18bb709c23c4472e82f513a61c6420b80910eb63e222b6c58f0b1a11c42b648e18b1e1634237849d1b411f5634f846f092a126c7648f5f11c23c920e4c7cf0386163c2c681c90faa2b9c3c380b90ea211bc6d0cec91f063d7cbc3976d0ad92b9e34f846f1d923d7c470d78725d622fc45dc9f11d191f56bb58f248f9f0a64bb58e8d1e4a1b847c481c31d923e5402387cf1ebe5e1c470887113911f3e14c81c9892a02e20e1d5510126026c33987d50b26163c0e181c90f9e395445d8495097e394c57393a91b41395614795509ca75d44049875128910abe18782d3055d392ead98c3a8faf1e4c3eb4e419bc60d82717c473253d38aeaab829c854f1d6c15389c89a0f1b8404845a58b4a01d24bec7bb014e09ca16fc2df12f933be2f9945504412b56141829c8d831b0414e4a1395aa33bc68397e519fd1b063608a129c534b5cbde4e1d9b360a7270cc02f03de07b4561450382de05cc2814aa7affa1a1204fc09f154d03ee04f80fa98bb027c62e4e15813e450a16ec09f05b90c1604f830484e7027c1394091813e02423d8c09f0f6137de04f916a850b027c1424df5813e4c6a266c09f09991c1e04f87069be7027c90e4785813e1e126cac09f1b2937c604f8e189bdf027c7174deb813e45ca030c09f00c1376604f8fc49b6f027c7294a2b813e28aa333c09f0ccd36d604f90868cd7027c3354dab813e415a08ac09f022928e604f8a389b47027c6d14d7f813e37aa6b9c09f1bdd34de04f8d369ac3027c73a4d43813e3902685c09f1c9533b604f8e7099b7027c70e4cbd813e342a654c09f1afd31ee04f8cbc888b027c2224441813e1102310c09f0c410d8604f83609307027c4c14975813e25d2466c09f1199214e04f88529017027c40547f5813e1fd2382c09f0e091a1e04f86868bab027c2ea45a1813e16822cfc09f0b3d166604f85988b2b027c2ca44ad813e12b20f3c09f03cd31062159264986b551c26896469803027c12185d501f24cea4dfc0c7137d0816103820510312f4e2b481f1281e4dacbfc4b8798f6254c60b4b85963a18c458d4b4985a60bac8634b21987a30bc61d8c33038e30d256fcc8506862c3a53cc02f146f336c95e446b88d65ba2508c7e31be526de89389a523f1265639187290bc51cc6274864909de5da446885ff132a13a4277809f06420df4bb482990002192432086e10e1a18ac14b86dd0dca1a1c2f189b70e62199cbe78f76936f2d9c51b4995813e0a6400086410dc21b1c2ff846f132a1b7437286870bc619345e9499589d25da432484ef11a3060c7a84401880249ba1d5c09f0fb61f8c3f5837924010bc61788043075522ee04980b88d9f57f498a93ea87031ee4370869f093a0e042c0857b08de)) (q (ReplayFast.packedGroup 6 0x4d040c1406780ce0784b5982970c9246d459841e181465acc3248645052e59b432084551552078424584530a4a060c277851e88ab0a640008dcb137a0d7c22a8a4728e25e5a033c731039e019a398c183014619242729179274204f402684eb0c8a4d0414b966d030a28544f387830665019e0c180a30c9204f432282972cda1394c1e8aa909de13ac9a08245053200040e88067148e2a54292851f87523a82267cd6d1b22147c2958d9280671914324846f00664d040514033899e00cc32488d0899f5da4019864901460a5c26e966d162a4c5466a403380665da4019846f0c8a192414c84cf048a028c14b88c526821374b3688dd005e33d40528b96899f11bc3228649099d00ce23786450c9200cc267d305014500ce23786450c921b84051937526821cc45b3803308de137494b928922a217dc110886711e6133c87348dda14240fc84b8ce312ee40ba1fccad107f22afa46dc17505bd235e3c98a80917711f48a9482590da16fc41244cf85ee1bb42678eaf0a723a9a3facb0f190a0cf4622479d88b22fb235ac049047a059498f87f5199d17d656f8c2e8b3f34cc7d5450985a63c6c4c644b18bea4ca215fc50905f61ef415f927f2e120d8c1cc859f096214d43a587eb064a02dc14e95592296037e06f8f708b3f1ef417d82bf2e120e6428542bf85f61eec15f82950a15142637f82fb0a120b2401187bd0f661eec3d4927f057e0a6469b8247051a157a284c727096214d419287bb0a120afc14c8d37048d142625885350f661ea41928509048d12c639387bb0b3e0afc17d87bd0dfe086c35a8a4509625c222cfc29505f6142e8208fb68a13028c40542bf8dfe0bec15f82c70a1214d4192850b048d14263de85090c0a1bfc17d82bf0596006c10d8a4f306600a47d2859f058e4d0c98a80232e06142c21c46b796022bd41a08aee8b3f12941f8450b8dfe0bec15f82c70a161ef4c198ec51a6e0f9c0c1970f26864c541be859f26462f340178b11014a2ab22cfd3232dd1142e17d82bf0f391126123828f0abd0afe17d8449057e0e6459844498dfe0bec16486050a121ef43d9821b0b3e129428586b50e621122285c6ff0732181410d850b0dfe0bec164859f07320d8c29a832507de4cd22cfc59f05f60e641b186050a121bfcb0687bd0f661ea410d86b711760a7478a914b103a178c33884e3134d22ee30286ff04361ad43988ba48d6f0e6435b459f873218142cf86b7864a0c8c45d459f8dfe18143d487b30b3e0e6428488c50539167e78a8b928a130bec3d987a90dfe235c1cc8e930592141c99e829d1e2a14243028b932da5142646b83990dfe0bec74982c90a0e4cf41b1829d0f661ea478a80b90f7a086c39391cf14962e4c29a867126561d2c22c85088a0f235c3d9821b0b3e14d428386b7239d167e3d488d71d263bdc37f82fb05920d8c10d85fd0b3e0c9472893d7016d235e37f82fb1d260b2a462c2470e6202da13ec27d04c122ee37f821b0a6a0cbc35a8ad481df03bc425d2c92e9120ae32c8b4490430a6400086b4903b09ac45b8a448a0709fcb5d401d803a140a3ebc01d23ed1ca600e91168e4700749da4715803a536236fc01d25dd1b6600e97ea8c7f00744974593803a56420e5c01d0395164600e882a8b1f0074425458d803a25fa2b8c01d126515be00e892c8a6b1ecc3d484ac8a671c8c3948a4e899714ec55344798dc22da223ac6e12f8e39e2224c29900021b9c6f8876c87fb1dfc7a143f9867a2ab217acacd20822c62139cc81005e15a464341d58df60d820dec5fd0d0e178a07ac793190e2b4c0368b1e803b3df47468df903aa0074213817504e5007679281d501ea007420b8478803b03d400e84e91f0618142c98f35175206f47c78f5f25b652e20eace5d03aa37e40bd82f5084e37e217ace8d04e716442c68e3d2b4d070e4be8de92ea506f61fc80f4825b18043d7868f0c42178a02dca750fb614d200ec0f500b63974276805b1cba00741ed80f50b1e16441fe812d1f1e06f478882ff09ce3a347ba89f1117e23cc26486e9273106f67c1801d07b60ff4716858f0b1a06dc0de412d803a0f6c7c183fd00b6397471680f5130e231448b81c31e2204b42738f74825b00747168987117e23cc07a858f0b22132c75e80fd1dd62f5c0968353103a3b2202dc0f500b63dd426f8e2d003a0f6c2c7858d07fa3e0c0d981bd889215ba02dce2d003a010407a977111ee23144c38f8f0c02016c3dc88bb08ea3d7cc0886e11f1206f47be405b803a5dc447a891507b638b42c7858d07fa5dcc7c1401d80b600747be8df908563e2200ec05b082e3c9471682f501ea13a400e80f509de39747c18f8f0366120c2c7858d0ade03d42998912803b12349ba86e1003a09cc3b242f59e4a38b407a84ef1cba3d7c27482f51f0514d63ec8c3480b7075471680f50b1e16347928e5d0a6a3e0c0d9805b17c65e7c5f0405b9c5a3e0c0d980f50b26163c2b8805b2f3e2fba02dce2d1f0606cc07a858f0b22016cbcf8bf48ae306cc07a86050b26163c2c8858d17e2277c5fe8bf707fe36f223cc4791bf114d627480f48a6723ccbb883f888f35dec1fcc4e31ee9075607a84ef1e49070e2c7858d036e1e642b841bd884a075207ac3f9038638b47ca80f51e4a012c24c81bd1eea5dfc47a88db01763b24bc393d71ebd06f61fc80f509ba) (q (ReplayFast.packedGroup 6 0x19062c383ab06721efc3dc816701223e721d5c7bf014e1b9440589e70f7e26c42c383391db20eac4d9865f053a4cf450643ab8b0e279c4ef87bf13620ce43da87b91db21a74b47829d267a25d41fd864122964f740ec83ab15422c824f3c9df0b0e341c3df89b106721a449a249df8dca161c19c87bf014e1ee405e880b8db62f3a2c2c3250abd160e0b98b068673160c2c28299004e5f1c3da897520821efc48680930f720ce43a58b8924164a5c98482e9279e185461e45858f7e24343dc85850bf652dc4058db51f39202e19c8f9d06060c941234585804e0a643df890d014e1ed43d5880b0d3a16144ef8de306730a3419c49df892e009c3df890d208236d44e0cbe717a10ce68208d4d0532155c3398b911696614c19c49bd9332009c4cc89a98f7e1ee47df49998f6a1eac4cc49a78bf615b24ccc5fb1205261e1159118829b0534ba4497f9eb60c1c61e4947892a4d32499c04500865722497c5ad09be4bf43ed93ab262a4e1c66a405b8aea016a496c5d10b9215b248bc15b297924566078c39157a5f7461d4907a72a1682482cb1b155a2c14bee8b18920716842b648fbac4a309247ccde712ad23de5dd95cf0975214e256836710a5238621190ea8b53017434e425d84ba16a246ec2f92b51204e51587af0d0e04b2115c2ed045518862d08621086d19c6123828d0ce11ceebf48cd489672a8418584b31879192634f972f20e641aa2d9c73b0876192402e873b0872330421d86492ed2125c2d981d10db6204c654828f0eda5e5c468c671048d1cee39d958d0e761604370873b293a17ec34d8e43270e16b40e88799853a09141fd473b8e7616ac39d94410dc2192a39dc6e1237919c69f5850f0d9d192e34f91c50f7e02f22b6c0330c9503d614c856c81771cec07c80f507ce410414c842f009617fc05d879910e60a54af28efd1a164f5c6aa8643048a234451980d50ce20ec4b378ea91b6523462ff83a50efa0ad40cb479981ea0f9c39d82990f3215b62b6869e8f331cec468939d0f312346275830a8f3303d477e808907ce1cec9eb85ff0f92029c3218295025e066c9a842bd857a52fc1d8473ba28e03d20d7c033053903d678080f500661e6207ac03311a217fc98288f700961cec79a87e311f25b4c4708397073a4e1c0108f19005206bc325885f272a237462c98092dce4a5494880f52029238601988e10c9523e614c9041015e5f4c528829519a923de46885ff260a012c01995551016192c3ed83c311c2294447ad6b319a92386057808b010e1b0246ec4e5152a4caa468c73b1e6a1f240d785ff260a11bc462861f0c3a2374468901b231a4a549338057084239ea46ec84d1e0645443ae8d8a91a31bdc7fd8eed1ee639ec90548c5806617fc325488f8f2648323ccc5ff2c26519c32541af9e6a3c0439d927d25464a748ac81af09ca4a3c80e80390be60b3c11295f510ce1e6447992131d9a0be48ee41afa2b23cd495185f31e0249f4328873b253a17fc982846f01360b3c877830b00860df41128e232bea219c43787fb25d6214480e85f302e656ac0958011035e3234a7e4887a36a294a439c49b0d3e15b405c482983f62a0a3e3d02b21b2120487647c1a9a64c9a27ec5f309f915e6ad5886f001a15e23b7c42111351cc6447858c8c935c3c6dc425f8c52180c331825f0c92378cafe47058f5e12b2372d0410002171c2e888288cef3b6402e8eee82bb0d8c75b8e850bb20b2cb06801b02ba31ec98045e58a6a430a199c0b91f920ea47c28fc320be417436385e520c617a43ac85b50cee0ccc82a45e581723f241d48f851f86417c82e86c70bca415430786770c6e179c36e90608cef016449b893d119620dcbdb867720b51b7675195448bcb02e47e483a91f0a3f0c36386f1066617942f386a120c10cce82e8333061a21cc8218f572a221d846ab467794da433c27384e520c629fc829431d87ce0c72020c0410076011c7e04649891a180c5dd8d8706c1097e1478bba833729e47cb819b057a178c12f94be8c8b3274589834518d51906a95823f0be11896a0c8b12888f4c7c20a8625088d168e94d879525390f9611e83e486730ce45918cc68b33017470f803300ba2e92298c5832ed1149629097488a3f17a444345078eb2010c17b89571c4e21b42de894d1e7906a62d181a8891732bc5a98c72881b13c43828d9c814714d49d1406797125b9cb1a8b5e8067028c019864900ce122c322840d2681122e01986e10146115627284eb09de04c694a9151252240549448677252d00ce033813100661924298813100ce1924206c9c11ea104c687386e50dba0a5c051824500ce00cc32286410c921b8414c86c702621cec27484550c9a103222ac0010bc616646d4876e881b4a54206915082631b9436e82450066191432086e1053200043638131118a13d438285e30c9a115494844798bee3c7a098d2912dd2028c32286e50dba00cc32086e105320004363813109c61c142f1864d08ab4a548a88455252d04c632280a30c924c14247804b0dca1b7414b82450c820a6400084f5037a19145f6976900ce1b8457d81310e561f1c2838671165a0ca40458a2c88ab17cc4ab87931719019e051818305320004b5984eb09de11e4033829707523e5c905406781461b8414c800100ce04c440681e1830613ac27787c080cf028c324864500ce) (ReplayFast.packedGroup 6 0x2c062ab92b495eb50bcb0d945e95d725e4a85827688171ff4205954c930b0dec4c2899695cf41040e681d714424e9a572c5d11e512b8ea9c946e913322641974abfa7421752333c5d91d72199a554c42b16e529267b68a488373301c2df81b882ab0b5c0aa44fd88f613f24bfc7af12fd28462f99326850b1f64508427d84f60a12047c08f04f92a9e15f8f0c840b0a6410244038046100a541c66b0bc529fe8168dba860b489c911421b84360c1204fc68f013d29d614c8aea833f086c0cf485b8f76216a536c0172589153e629854e94d316745ef47b18bfa1ec2522c6971be9290620b9202946737ec6cf46f9856a0ca22e2ca9d064a214a2a3c5ed0b99075637c81d48333114c0cc8547149e4a042e283ef0ef65cbc24f4a2d8d0e5e2a50bcc47066e324a4ffc68b15a127ce3458abc93e32b4419b8abe93db161c52049e78eee15f454449df8ffa5032470d30917a903d607a86e113be13bc9848c929127238487040f58c0619cc6d680f50d3e110c4f389ed26820fc4982970f27aa006c3dd837d030611ac6968b33073a3ebc30a933d2e96224a4f6c4430c065a3c34f80f51c0e277c27780bd1b4636b44f9874d017201345dd800113da0e749a48dcd13e209147a549ed80020a7499e89ed021e4b924f9cdad01ea1a7c30189df09de02f405c837d09ca01345dd8443000219cc84d8c05085e091c984806115c9277e0c189de93e336b407a869f1c0e180cb478da308861d3421c89f1053a0e748e849f1a6f655624f3c6030d3e03d43dc87bf09d6192c982970f005e41dc5508f512d6630c207ad4ff01ea41044efc46b162103d627789df01ea3d02449cb7d16ea2d6c4498b7a93bf180c06993409367022cb694599853200042cc49a985d60b94867499b8cca54341314999a2fa5c6c9144543818a5f74ba4862b0a86247a475c0c503f2202495581a7116618ac2a1d3710a86091a421c6ad1086211c9b88959198a1b5411388ea913f33dc8548b3d06822e6a44cd3dd0e8a398a44ac98b2ba63f323c8cb01067e2f6a2f5c03f1f8d010602082691fba00d481a409581ba00c404a887c8b9f3bd48fa45498c1e17aa24ac08d092a58b444a85cf053201740008ce70a91173e24a86630d3a173c70388952c5a02342a445a98cc616a43504095812a079a35fc1b7005d0a2614e828903b223c232ecfe9134a4022253c805100231ca24cc7ff0d7e19721c3c85f27fd0b56bb593d4854b183c85c41e58616332498c415591224b4418788fd001a4a9a0a9d0cf05d60b54885414d8402220c705814d04020f1c3ee818322f206149b393490516055c0aa95a509823dcc781813d05ca054a0aad36721025bd20a6c155029a08041e387d9235a220c4d890410516060c8bc93a1030a4d240ab914122420a941bc8e15235e0b4c1c38049016602e4046846f292647cc27784990606154c0f24387a24246bc169905d2cbe30bc96696ca854b0a94123892d070e098a152c38705490556100936511062a4a0a6c9b1094e0a2c10091ad1106410464289ff14062b146408c83182e05540a6878b952604f4c16438793fe280c5628c811906053460b4155840226c41c3818504020f1c3ec91ad03ae05640aa83772dfe0b2442f93088d8b1d8490746b38ec258ca28fc1750856147a003c17b0eba0c3c1a68899113e224441b8007300517764368869129a4b7c96e85b50c721e443c585dc8cbf17dc176875d2b362faa2eec60b0c1a1c522c5c75b0fa9157e30e856c88d31eec34b80011c564efc0e88d6e824b157c23493bf039a26c4441881100020a2c3218cf102ce06f465e87b90cca198c34794bf002a02e4017870b0caa48342738ec50249157e23493bf03a226c440880010c86059c2af865f239d157e43e8663037911a62fd8245277e073c5bf89b110220a2c4cc897d1335111e2ee85cf0d39009600b802500465b0c50b4061852a0a2c03086230d8901861458245088e57f403085c70b92180434b86030486008423490b101723d9c63c8fc91e5a4264b27909520f2348483440618516111c122821710221acc03089b1277e19040e889a90f4a1a1c4bf858b0abe5e2c00b83f11b061fd24d4c9b11022266e4e387c5261a3a944e7497f8d0e1102030c6b30516111cafe824510221eec1cc87bf0f5a0f042c5855f002e018499d897f07e2266a4bfc227042e204434785e3178e10f45dd8f67170d1ace14584472bfa091410b88110d660e643df87ad1b460f042c5855f002e01844bf868f0bc62f1c5dd843492ff110c534874c8d670a2c2238245102226c49df81cd135257f40b387a50b163004807843509de1952223c245102208f411f83ab088e1724331868f0be21ccc20a843901721acc3dd899b26824c244bf46b393622c5484e8c8a888f1b1410b86b3088e1eb451989b10d2e180c0b380b92c6e266a223c2170d6620442568e17064a391c3018447017210d44cdcf671f92593c64247058f4a1c123dacfcb005d1a46100980928e242d2320c3390ea20eac2c387bf0f72266432086911f922d1414b8883051631e4b278be515c6334c6c283ad1b111a462758be68c830eac320468b814a00ba320d5f318f90eae3df80a70f560eac348868b1c810eae1d5858706721efc3dc816701224d14320858707560ce43df87b902ce220c0488751061613ac7a88be71335)))) (q (q (ReplayFast.packedGroup 6 0x547558e4f024a0a740008a4b006600547558e4f024a1ebc00086430bfa32f40de8daf0f3245e47db403d9dfe00f21b9c42111a6226a1b8c7530c1a389a0bac5f302ea15e46e041398272394475c40918c9602420b7d04d21aa476a079c16f01e50b1e2e485d90cc635aa158ca5b061509c6217825682a719b41b8411794ce3b0208ac18d0ed61c8a06ac5f3255d009e6e782c6802b0054a51802681a70a0cafe407194f20dcc7cb4027804e005421d4027804e005414c8443088e36ac53a86710871009e14c85e10d3d005608b801500e2045c3d787a50b4209c44869041004e0a6400a8947014e03540498721239e293434786eb2d86380c069838527662e8c7ae8b47039a07641f592e10229034e0698ba307d6344c25540d3a19e50140a985831ff5005608b827101aa024c76b8f412766005406982451d8a0ca48ad4015822e0ac43d787a50b4209c401383d501263d049d980d5014e17ec39091cf2f1644a400a868f051a1c2c6bb874085630ac408b427190b6045e08b80d50895045e14c85fb2e4e0a3406a8a91022e41cc34f809304e24d2c2a581cd03b23d043e68aa5048a1334a958a992add09c614c85fb0d3e09c46db82952b1a2062138c7db27b6035414c8a91022e383c34f846f082e0f9c36b41178bb2551206ac1170e56035408b802710b612ba06ac11701aa1c142f041a1814e48ca08bc29505321a7c2fd81a12b1a045c17d972f04e202bc05890731c7e024c47888191e1236dc1f2824514da3ae20d0c29504e216cc14c85fb0d3e126c08b8bb7145241cc1d28819289206846db4271822e09c47a085a7053217ec548829505325c9cb97869f012656341f383a51e262064c0382e31b6e0be427b850f28e909c67a082990bf65c9c04982fb052a261208bc29914521a7c08b82711b720e0425042718bf6024c14c972f022e3d045d7869f08de105c14a8a7928ea10bc36b4117853228a434f849d093602c4057811706160c0c66782990d3e11bc839841708660a542038d9d289229e436b41a1877610ca08bc2990d3e12749ce80af016241cc71f8a91145217ec1228295103236dc77d8c7b022e00c45368eb906520ad414c8e3f0d3e02bc058803100a2126c24e846f2e5e105c04980e714f2068429c879d09ce433c4998271121e448445e8fda84e33fe48f6919300e62364af14117826e045c180426d80423b5420742578c3a269a04fc75d1ab9016e017819500b6328c04f8b1b0296095c5678b5b196a0d141a1833d18e630ec62683bf05163184611818d0fad095e65a809f16360d143b84195880231cc12b8cb7032a32bc65a880300b6328c39b809f1636148c0a58343067a30ec62683bf0516318461183af005e09b42b4818d123e4c4c451859304e252aa12bccb5013e2c6c12b8587080231cc1a1833d187631341ce8a892de6391c9df87750d2e073c52b4401996a027c1a28b1a832b027c58d944b250d027e0ca8c73013e16bc65b802f20822b3cc2792b516b615d483d42098ad62a320cec40120c9027e0c1809f032b2dd465a409f827a32bc61d8c730716016c6518b730915016e2a28b1b00b60654017962109ca13ac09a813d09de4eac98a82c918761f6c9e48caf013e261a0cac54503062c6a051d84d21a1027e02d85451636095c2b3855d192232ac1f683fd2ccd016e2a28b1b20822b3c04f8caf005e07b42d7805b196e32ac0c78563014631cc5ff87ff07ae12642e18b5b0e1a047c81940a3813e4e1c657409f8a8a2c6c5bb9041159e00bc04f857d0b0e32ac6488b5b031e4dfcb5b811f0305027e0178b7b0a8a2c6c5bb819d1956063c104809f27561314051904f023e116434b87c906fa28fc42a9369121222d40ca943d18c20e6463944598a8a2c6c0ad809f0a362ddc8208acf04ae1164c0c8c8309a232d222cc2570ba21a3c60187c90fee20441be85c318e5028e2a28b1b02b6146c1f993ab16f658845bb904104ae1c9c39584e7196a30ec05184590e0a1d2c3ba8189068231ca3a5cb77196a1c9c2a28b1b04ae606464184d18a564a4222cd3c51a81028e9bf872b0e4e2b3c0fd8257014622dc3528a4f1846326c0628fb4813f2ddc12b87db0fc61fac3a58747013e313465a8d67066e30ea104cb7b0a8a2c6c8208acf01722d6c847419d8a8a2c6c8208acf02b6095c48b966709a208240ce87db0fd61d1c77984f109e64cac8e78a2d148e11648f0840716b634dcb268c8296f7151458d8b7704ae00bc2b3855d192232acb33877f2c161d1c8e74b77996e2ddc2b4802e96ef2ddc6398bff293d2dde2a2936716351dc614a8c728a8b32d492d93870a8a32dc657802f0ee232d4136891f11462ddc19e8c4c96ef2ddc98f477196f630ea2a2c5452e1e32ba2a2ccb516f630ec017833d189a580c48f8909068a31cc1df89e718c232ac0c687710aba1514262931496f70d0c65a4b77853e0ad4a418c6096eb5acc9a48c3b066e31325b9c5211969102e1c8840a96b71a2c64849f393e630c247bc22b2c011efe47b87bf0cc62d6a3dfc8f709761aec3df8b5b952210c23dfc4bb0d762d6c25e81df03a223dc3df91eb1442128473c843496d311bc05c8fcc91ef0f9c47b4b5b96b6180c93995ce96b700045ad8a4d08612d6e2e590730886161c7714b43af9a324a599c74d1b6d2c8e0bd8b72916f09ac45b8a4b0a69) (q (ReplayFast.packedGroup 6 0x1b345ca43f38ba200ac2318bec823304645a58b9114321aac81882a0879f07dc0fa84332456052a0fbc1f7270e0f3c0a541f783ea00ac0cc808d011e07dc32c8f5121950f3e04681f500564c2c0fb882a86ef1ddc2bf41f78bfa24b42718df683eb17f430e8377011a00ac1af82450bc61bfc6d481f703e90dde01087e725c207dc195c08d19a907de019861d033217f42b6841708020fcc010808d0e1a18ac9c3828b052a0cac3f392e100b6493458481f7199a1cac1978b05162603449b1432f82f614bc32e90031fc255745b241f780b624140fb84b684c74e1c2f18a830df61bfc1e1950d04c60b6637f86fd16120b643928ccc865718740cc85fd0ada0ffc04741f58e4a2cb20a5c199011f00cc02d808d0e1a18ac0388249011e4c8c1958fb719aa3ecc122837711f60a346b281f512d638d458e8c75194a1f4c3558b53029614341978c9c86ef201c35686d5289e35a2197c37d07e65fa43e5432b811e0a2c0abc033011a1c3431582950a69023e046808f270e3eda047c32f270e13b41978071043200cc04685fd19aa09140478da906560c046d887db288239b414e408f811a33541978071056a140c04793b102ae1f6c7b6887d09d229047b88a5c82af01c40468cd5056a140c197857502ae12b43d3878482af01c40468cd5056a4ec404785fd065e2a9c16782190fc6378c4818157082e5104b2280b909d21a2483a432f811a211466a824504df16ac2d687db2e0901c6019808d0bfa09bc038828d079e4e1c66a9685103a556470e81d113c101c613780330fd20914137808d0bfa0a547db8cd5059e0ddc9e18b150fb6203c20b832f06564e740eb8aa709da13a4038854a86ef51049ce87db1eda13a452090ca84df0234991803300b61c343158377013609bc146866905163ecc6b28807137e25ac64e426f86ee0234991803300b61c343158535048a039c14a8fb719aa23ec7d9899f0d5a09bcbe4929522a240548c48d690cf605e4795426f81f2091407b90cd0bfa02bc0588a5914c629441378c7b0df242f409c4535a646016c482829d077a12dc1d986ad03ee32c4926980f194220041a181f3018a1cdc0a581050c7e1d8c1df896f12d2317c0e59371176507de35681f71ad112de55d8c2112d630921bbc08d26460ddc1359295211a45448d1938d059e0f3e1458fb686ef023499180330bfa18ac1228377079e24142359295202a2d9c84691512346462427392d300ae3a7403e91a12512219c9058215154e47521e7c2951dae3edc66a8329154e0bf419043778066023402d862b06ee0a5447d86ad011a0a547d985570066016c3158d4d1ed50dde991890509da11aa13fd18b2522498c8ce863a837b0b4c86241718d5a031441441578d7621f208bccc301ca270c55b8aff173a610c5aa40e5964e3daa046c183011a066427790411c6d02362fe80e5011a157a072c18301ca13bc0cc82450cb245f482291010a0a4632072c08d044e410400085fd03064e8427780b70cb203944969691151e066496084e7022e34dc3d8814d2782262c254930317b9045e09e838681cb13b495a408d830613bc046824501c902360c1808d26920a2c0cc9041279a5ffc76f84ed027a25b450b8c3081cb060c046934925824d9c9d086430332410400085fd0efa045c072904108de02e420b84ed027a21146e2872f074e4d540f1802f2446459435783cf066e3542072d34925824104000877d09da04f4422872f26aa130c1d385cf005e039482441178e42060c0468201277e13b440893c925da4d24960936709ce06140ab91792742190c14581990066105c820800102d217f431583b10e9a28ec33385350132293cb8180b908de09fc08b817121fa0b4c8b64171934a3f5c881910521fe05c208bc1172af626947f18fd91fbe1f7c7f24117822e3f748869131037a44ca08bd1bf022e17cc1698ab11fe109fe82086af122906f60ee912a822f49248e187df2459023682080010bfa02343219179048a066401993a1030606f427691e10e42473ca3792c127821e649e693d1095226245d68116837b4e84820818305fe02343d987a90b4206f42fe8aa7132d06f600081af073e09fc12d81bc811b060cc3285fd030615e49d08643033200cc820800106ee155c09e872f0de24d542c1881903c6358421984a9093e12dc0468aa28b07060c2fe857916020dda2bcc2fd1d650dde0c183770af213b477a457983060ddc1228199082e05a42768fff22ee487c6af912286ef4e842fe813d0e5e383c37d83768a9726dc2a594eb223d152e56b8ff9223a357c8b8454595da2bf457c983515550b668ea91a325124a5490582d922a114ae27383008a474b0c80d451ba00605cc86c44d18d5a200436a402da00644bc8be91bb00720c3c169802d13311316abb80b889574cdc11244998ace552a245cbc30a562f2222cd1551c2244f2223d24322fa3914801441da62e0e9220dc1f910124ea2200c5ff085e157a1eac76d097d0eee5af8fd083871b840e143818702106c7fb4381883a10a48e64199806617f41ea80150702100422383bb0c86116434f85d7033216cc2378417059e130c8254199a67600040cc877f1ee1116600089950d1e02e2223c3d500660eec1c08401002a00043958648880300cc1ea83bb0e5636e21eac03312fa5e521ddc033077625f41c343bb8066) (ReplayFast.packedGroup 6 0x20fc10290d90ce601f40d187bd0ca6219c973825304d60e9c17d91bb03560c3418782a922fa57f45329228835746ec897850903550816066924706a647bc1aa91bb1d8a08120d5c4df2479068e897803f013649044c5931c819b068c8dd80cd21b244bc01f83530ca617cc79082ed044a4e34436886b129a25140d591ef06ae1e54bae86ad0e3208563a787570eb61b7a0d5c10f225e0be416586e9247e197c80141a380fa44bc01f86530be6083c17086ef044a4e34433887104d622440d183cb247a218c10a89ad2ec218240288bd922f9068e89782e1019a436401f85f3044a21ac4a286c909c24902066c11f0a3644bc2f98653007e01f417b938d04c6068c0d580cd04d6255c436889d129a08b491f875d054a1c62116d12f12ae21c4437886705ee047c386829f045a0c1c4f7422da25e0bdc448810111fa0c34377820f104e218c11680510c12090c8be42a586a646ec45295d5061a0d2a066d12f12ae21b44a6886711e621c443782f7041e3c841e5923d0dda25dc081931110fe218c413941f0ed21fe439a86b1028e0334391427f8a3625da131d12f05ee255c4378851023e098628d812a849b01f4a849356840b35d486c41f79d8a46ea0fad22924863d9c152417980da2b4200ec1790039078ea18953b2805047608e926e83ab16ac2d687db2d7906668208bab162105be4d786311685055e26f851882a3554462a414b8eb232e209cc2f9076904660008533102611a208bc30b060e0e5caea40e581ca3d5cb108183026a5acc16480d681cb054451982ed2d6630f206bd30911ee30f2053d54503aa393a047cffb1fc2407437b901a811b11ac583407197821adc1a1879080bf176437d86ff2a1900ae08b829500be066408b938700560914046808f0e5654ac5848ccc80bf045c1458199270e00cc122808d0e1a18ac047805b2a5612dc92697dd07f100ae05385fd154e0914046805f0056086412696970652276c1d2402b80560394038402b8bfa029c02f816f011a00cc12280d70e4a0ec4072864300564f441d2825b053a44a408c8d7f056e1be40b080311dae012c7b84119903208149ce946909d200947b840e58bfa029c553805f02de00ac0198245011a54ac1d4824d05fe1c941d883a501ca1e041b4913b04b6046414e8efd01f203dc219892f10320b72072c08d00660914a95824d07521c941d880e503b2065c3cc4119a04a1a8c5d08119080e143c6ff411997e610ca072c5fd0c8623c202fc14b0802029c145816f0c860a5400083c1270e066420b85fd005600cc122808d0c56055ca958119080e098c37882ff00be02e4749846f0efe27344c1851109e6155c072405f814e00ac14585fd011a00cc14a8001048a055ca95816f082e190c0cc814b0802046413186f1072e098417f805f078619ac20383c1270e2a9c315804f16ae1a8c018850f0272079cbd5981f08ce155c23780e580b600bc92690a70d7a0cbc072415785164e1c0ab414b852a00040b7802b0866138c0a583eb16dd05be05380330bfa15b41c3861b0c3a05bc1e18397120e4a940a5416f814e00cc2fe97d3048a2a9c4968da90655046630e83ff0ad9036e33e856503fd029e08b811902de24b4219828b270e029c1ff8156814f045c019811901b600ac14a932b08d61bc416780b908de24b420b816f06024cec749828b033217649c3809b014e02342fe862b1ee24b843bf82cd15f6412c26f849303c6092415e81392f1d078e2a286bd00b603949264119822e4e1c0b780db014e00cc2fe8295017211bc08c84330cb2052c1c38df70f9e0b3c26f81db8e72412a08cc02b022e0a2c132819902324e1c053808d0bfa187416c85e28233066408c416f8056138c20080a701b6012c5b7814a82334b8404740db81b6045e046814b25c23352038c19900e1035e75986f101ad036e019808d0e1a18ac9c38295051614d4019811901b613b402785fd09be155c1458295270e029c015808d0c5626e4679892d0de2105c20383ff060200c415d83cb245e11ac08b916481b704641458245033200cc06d8295270e02342fe870d0c562254588853502de139c190817b0f6905be053802b006602342fe84f30af226ec4dc861d0ada101c1ff82631cbe1bc208cd3870231036e01980db0516066423793870232016c2fe84a909be155c14a808d0e1a18ac29a92e113724934584861d0ada105c1ff9067065e330c0724119852a0a2c019808d0e1a18ac20084e3137214d206dc5fd01b615e4053802b011a091408c83e707de13a44968a6316c104660cc85fd01b63acc2bc86ff014e00ac019804f21ca128c7ea8819023224b42b69691120611b469d861d057649aa08cc199014e02342fe864327a201c47328cd481b704641f384ef01b504660cc803321ca12a440c84ed01b60c04251802b0de2358468a846c81b700cc1808386805702340fa81f708660f9c27780db052a00cc015835f08d62c4412285fd09d2138c1f983cf0332105c31580b9011e26e4553899302de2c1c39581db03c648da015c1f703ea10cc271802b0bfa37dc0a540db83ee00ac04685fd01b609141d886ff0e4a035a06dc3cf03ea02340fb843307ce138c27784e9082e00cc2fe862b06be091406d83f308d62c4408c872b1676227c592912d0d6d046608c830d03b72c4423181db04fd118e5cc8b83171e))) (q (ReplayFast.packedGroup 6 0x1eac3bc8b8081070864363828f054e52a430482848087054c332808b2ea211847998779269500b63f287d90fc6004c8cc86010e0a1a1caa28a2b1b5e0b3c3638609005a388405b402d803a490c89787f30082088c43492df0105007600e802b248e010c2e8861d0c3e00b2037d247248a47bc3ca912f05e61c62021c0430b9201bc1359003048a45f402b912f0056491c5f5923f10ce4b4411985bd0cbd01be00e92450056491c0099199225e3c84bff8edb2462128c93d90690ca24884be18789183201bc649402da2fa400c8978beb10d6251443392d1248a004c8cc9229005a0a1c79c826b2ffe598476d923123de1a24328938e808744bc801802b248e15b4122841722fa015c73d923e803b44bc01592470bee004c8cc86650dc217ecbda869d048a0bb43c3858722fa0544135900317d6015c433886d25a2253411985bd0e39004e8978013248a00748f7804300561b8492385f705da06ac4d38245082e45f48018f5302f648fa0d5c61b0c32368cb9741a385161752040d637097e365a021c013248a44bc921801d23de010c3008aa723760b4c0408c3d05fe436480180cd820257e2040c2632485010e923912f2486400c17696e310d24b7c436894d1c12490c2dc923e803b44bc172801d248e010c3c380812486395c93b97de8103010c00e912f05ca02043c39247225e400c93b8bea8103004c92286e1008602044de9240810344bc00e92470bee004c92286e114ee21bc41f886725ce3c8402d80812462251c9a69069008211bca524081a74a25c41ab806f8d5a0852021c01d248e004c922804320d201bc370869f093a49043cb81ab197101be0099245008641a400e92471cae01bc237869f053232e43cb8751248101be8978013248a0b9492197df10da253400e8e57008641a49238c93093a34249204043a25e007492385f700260b94790803f00fa24a4433886f10da21a4973883f129a227496f806f210a4e9412785bb0b7e195c32d80432486395c38b86350ff61e5c38a86d312b2253c4729371090a02b46a2838f12f20c5c1a44043a25e0074923892910ce4b9c03793a524624214326804310de20fc01f8013248a177c512808080df0d4c021912f003a491c494886f107e219c975807d007e0df400992450d3e016c23780ad294a351451b9241110612448b2923130a21aac69a4043a25e0074923892910d24b7c436894d10ce4b9c2fb8013248a0b9436386e12486395c31a85bb0b7a421438b8383052e31d200ed12f05ca00ac92187f32fbe219c43492e725be00748348043210a16ec03786c70107098c31a406f80264914897801d20d2010c03782e50056490cbef886725ce4214326829b24620104437883f0c021a64c08808188de5294920406fa25e0b9401592432fbe21b445787870f720e540db9240808700741a9835523763b1486c837d19b200ba00ec013225e0b94015809b225e400c01c92432fbe21a496f886f106e219c3f9820f247e10ec5f3876102f616e4baf8a03061201dc2e688a900a6106a009d00300860334329912f0be63c8401c81fd20d20884433886f25ce20dc12a800b00f602040418013265600bc073801d00dd004e89780cd007217cc110886725ce4e940d1865304a21ab412a808100f6004c005886d115e224496888cb008607f483480491e420b941c9827f2376043c13082a50b7a08d48be895304f233849b887e124510a9689780390be60884436894d10ce4b44024820f10ca0a94921802b24a6491a152d2a70c1e45f4670922884c30c34960826084ff0b9412a80810022002c1288e3b055a0abc18986f50e6209e2130d12f007217cc110886d129a098492341fda25e00e406685f31e5d068e89780390086033432985f30442222c433846f25ce352c12a906900f651fc088c29900b5010e0668653225e17cc86c804305d6146c112886725ce09540088d26819b44bc2f98353022207f406681a3247a5754186912f248e43644ab886d113a0bb413f851b069909fe186912f248e43644ab886725a21d7472b90030a360914019917d00b6550cb8d8613085a2ac20d1d12f248e09fc86c40cd83fa491c89782ed02220d4c32985f3041e3c8408780cd2a6e575416682f907961ba48f783570f2a263470d886710d625140d1975c819b044408780cd20d201240fe9247225e0d4c1528e630dd237340ac8ae314fa091492142a5a48e44bc176898d10da253417c91ef04c31e54923923f225e0bb46a742538eba05ec1a641fda25e04441a98ec521b2010c015924305d607f4437885104a609840da924109be0a9491e426182220d4c76290d90056490c89781fd10de21441758260854b374491f425386a647bc17d822d857e0e9a088d12f2376044486c851b05bd04468978111040b00e4801411186aa47bc1a9912f02220e941cf8787059e0bfc92386ef246a06ae3ae923e82230334834835523de44bc1a985f305a60894436894d0222491c3778bfb247d068e454821482230ef4897802b05fe2dc426683a702d24d9c262843b0b9a044491f40cd86a6194c897803f00fa0334923802b248659c4433886d10d64b9c44e894504a609ac10281a31d8a46ec169822d077a06ac131c761247d08b617f809b0ce60cec1d18fa8835744bc1a481f5061a0c3cafe917c834744bc1a980cd248e00ac921967110de) (q (ReplayFast.packedGroup 6 0x467453485692606362a04cc04d09d6054c272824509de035c087809913b2356c2a7815f1b0235ec8ce8dcd256a39a204cc4e50c06085c0268439002a097c67083e70cee02e4604814101320a0406e86ce82a7091417c82ff059e19cc1be815502a645548ec90190dde197a0a9c2f905fe0b3c339837d0bd205745de91131fc205ecacb841925f601dc4b2895f0c16228496f815306a105762f482f9059e057431c873d12763fd44a688e882bb0b3c0b786c7053216d4bb5815d127d05be17f82cf10e63a244b2815d90e25b8c2f589c882ab40749509159007205ec39e96e30bda1734305886f10d220dc96f807702a75cec2da4107a3ae0b849db40cb8bce455a055c013048e01be03782cf05fe0be405d80ab2312405494b91d522a24b4c1878f37020e139494440ab8156100406541518bee4eb411240cb81963fac7fa900b1fc23f1c187803f2e36069470940cb8eba4b4c065910122263c0c00340cb8bee089443788370196411c8c040cb8bee0894436889d10de20dc0bd90471cfe4722055d01d231e4774969830f080249a40be904680df100402684e500de13ac27780ab22f204d495a8033208200040b48cdd019646249449015252e4a44930805707a21bb40a888dd10be105cac0915082a3185c1089041000217fc1868a8f0dca5c6c32683f30ada20b443183e7178a1c4c43b40cb80de13bc8bc9041000204d427284eb015600cc2ff80cb151e2b740ac8ae306c61e62065c06f09de139427580ab006605a446e86e9019640747f5901320161d74106841710bd032e0a881530842032a0a9d2690cbe44f2065c0cb231e197c8804151a51e197c8a740cb89fe185c294837281574ad40b493dd015610040a88feb231e45bc8c091870eba1084065415182a2404c92f928f23a6108416b800682a3054c3ae81511fea47242108537119e1dba0a9d01d23ba07749344151861e1d7416b89ad13aa0d32055d18925124a5c94891d505ae0c3c44b8cdf0aba2efa037c0ab00dd033680d901d202e404c7e38fef0eba283a055c02b09d6139420080ab26464e1cbc283a8815744e40af88f71999020e6e688f680df13940269189251200ac94b901522a22fac4338891135a37348ea404389d61f22016c4ef027a3e7200ec81522761b9a009c083005a491489780cd20d20104b38886710de4bac41f80132462128c93d86510156166c03f844f19de039c92085390f0e16243f4912f005a491406690692ce2219c968804280270074009919927620d8c0a991ba803b00b4922912f019a41a4b38886f107e219c968808300b600743f99243002646648f7806f21b2336427e92312ffe27749d8826b22fa0d4c7b182f1001619f4be2406f805a491489780cd20d201bc0a891bb02a648c42cd88a682a700b4922912f019a41a4b38886725a20074921801323325ffc4ee826b22fa1844118415182a200b4066801d0026466417e8d5309aa5ffa037c02d248a44bc06690692ce221b44a6801d1cae01ba0a8d12f02a20bac86c4151a25e0bb4169815103ee491a021c01d0026010c8cc40cd8026466489780cd059e054c8f7815d05a646ea0a9c2e5225d03360169245003a44bc8018039019a05d40099199225e007492190032dc6219c96881530cde0554066924702de06ac86c93cd1cae410421d923f17ce2c8a0d5c11f0b0e44bc8018039003a1fcc00991991cae296c28d83bd0b9905be009919901160074921912f1f62436428f923e819b004c8cc912f003a490c80196e310ce4b440a9866f011600b49229241093e3ec486c80cd03a6491a066c0132332022c897801d2486400cb71886725a2054c3378155005a127c7d890d9225e0074921900302de0afc066416fa006020c0169245003a490c8978e4b05f6033606691ba82ab44bc016924523de400c01c923102aa39dc9204155805a4914918865123de00740d5846f02de0554395843b17ce30ba0aad1ef005a491491886510356055433e912f003a490c80196e310da25340fa416f805a491400e924302aa020c0b741f5a48e0074921875b0e3105be21d816e835744bc0169245003a490c80196e310d6251401c938f248e05d627690d9247e2f9c0ba4153803a004c8cc8edb123a054a0aad12f0026466400e87f32486400c26a95b102a25b8c43492df2ebe48fa0a9c26b088d020e016801323321b1c8979003051e5ffc04192452462194414c8ded1115020e016924524621944897906924f65f0a016c01d2486098c016404384d609ec223402d82a600b400e912f002646640218151187a020c0fa84d5048e266c15a95fc82a7081489740838086054400e912f0026466404987f301063ab411290d9279a0102041c0132332010c1b191bb02a230f41cb801d24861fcc433886925be054c36380830c1218d20a9c0132332024c00e92431d620a74923827b02aa45f20a8c013233244bc17282d323de0d8c8dd4043803a004c8cc84d5295100b600e8013233244bc01692471cae0bb461e81512ea20074897802d1cae004c8cc924705da30f40a894a90516010c5ea83a523dd05461b7836b0605020e33286c71e660a3c2da8021278e105c2088f66808744bc00e9243005a491c1768041044621bc41f9069002646643f980430fca1f8c3d58da30d2e1ddc92091ef1c9a5fd49184043808601040418ed92e4e) (ReplayFast.packedGroup 6 0x596447091de83ef0a6419941e586165cd40f2411d851e047437082471eae07dc6a3411d998204740ea91f0823b3304370843b048e0f6c0fa85a905320004314806527d6603425f95fd1be21b8c3998099023907deb1b86b90a1e368c14781d506c257f46cb83672a2224c20fac3e7016e0f9c6f240e581ca027a0eac6290db61b8c14783b883a758dc0cac257048d0236038830703aa060c046411d823a01c418386e101ad047603883070d3e125c24d811d08963c3a08ec69f092e1d94301972700e20c1c24d81d5023a2114787961906fa19cc0ca8c3f186e2af461c802f0ed241ba08ec3a927a901c6038811d1b7201c400a87b90f760b5208ec07107ce0a3c36d86e30d0e01c437080150002180c27183eb00ba276408e86a112ea234421c407183ba1eec3b680710dc61b6c34386e109d2180cbb481d30d1a0cc427182990002060c1238297010208fc6fb8b892dea2d120e9c07109d25da40ee87bb0eda1b8437186db1e6a180c07a83f119ce35640c18247002e074c2248ebb213907762748f3527a901c627184e91e6a075401580712bee1eec61e970f1b7e195424540718056138c03884e91c9e4b3c0fa92cf03ba180c000876520e61a7c1f7811d08de5cbc7218f3503aa0f0c1e08db703ee1114602874d25e200f20fbc3c1274e0a2c1238155007907d634f83ef0c065a64b978e4300020a7420e828904723c220eec8450b5a073420e407183aa01c496795f7052a3cd47a0841c80e313a49ce90411e6a07743dd890d147a422403841dd89d23cd422593d483ab264c27792b700cf0f6c03341d3ae6e12ec25f89d68303410400080290046060206ac5f701a906aebff91a6828f0f6c0164145828a051c41341a5831a072a0bec429002505e681d91570906454a0bad381002505be6e4879a8283005c0a0415f80760f8a0aed6930da105566a38515262a145c3a381d70ba9054e40484a718e9052e19c869e826f061c01591668263004c055802d0106010c04fc4ef013e005427583e70b3202f204fc4ef002a0f9c05e86e1013d041e2f392f31501020e083802d0156004c072813109de020c447921281cb1e1c27784e507ce1a7c3708297261240b40724131a42213bc041410789d6004a067c653233d0136328860f079a179c4328059079a4bac40d84c7019e53f2016c0ab00260016016800508de434c1234005800a13bc275804d020e04c490690590f263cd4908413181061e5c79a908e820f0134275800509de026c986808f0f2e4a44272875d16d9023e2778106809b13ac00284ef24264a740418f3501ea425424681b724fa01fc9868be922b1001627584ef009a023c3018f3507e21394237848d0262484c94e9095251e49f40db853b0ae6244c48d884910820014bfa4131811e013430183f1091a11bc2728f350262482c948908d251249d417481b70a7615cc489891925d6258c1ad85b7283d04c6047804d0c060fc4246846f09ca3cd427780e505d21d7438c896312ca2464438813117d624a47e34131a29e454c8a48ff307a5023e277808f020f1394072408f89de1f24047809fa61232e2047c4ef011e4a7494b87c9203a05ec04f930d187d027e27780bb027a42540db8b02811f13bc04784e50261023e3ae804d09de00b43e4814b013e13949ba846f011e4c3409b871912ba2594465887117d6453c3b784012279027e27793092532362c174809f0e32139409e895d251a2e7c60688f30dda149c2648561020d054617996a8826f463c8c686f72201041e95091550dee4a7a041cb790b4500b6277808309d61394083802d01ca04c409b901d254205ec5544137826e3f8480c90130dda29f209bc17b163904c694b9291251240548a8879707e903967fd911f2416484c90486ed0cbd02ae00980678156019c04c84ef09d6139404180e51e6a04c2072c067211a019c94b915105da00fc61e82f902a103363ad9018813302ac009824500ce3de49498417202a026433984eb252245442f684ef252e4c242ee8bea8133004c055806708a9020e083930880cf13bc9998099082e039427284eb010630f417c8067019a07546c64067987a085c03383e51cbd019e20b8c3d02a6085c02684eb09ca04dc72f8ce1048208e45b7874d00ce4e1c9ce97690f190336272809901ca020c61e841709de041c17c8153019a05547ab8a33276e3c0a066c41709de041c27580210b8e180c12184d5051a0fb405c80cd02f22c720aac417042e01341f884eb02aa17443148df682ab2a5420b82170bc60d7cb1b96830f0644e454f855a82a713bc10b804d0ba617642e583f109ca13ac9c585ab17125a1c3a1968319e6435c28e408389de0134167808281cb026420b80e5020f17fc30f856c81cb039420b84ef09ca04f46a38c3d1e060bb451940e5882e08ec462823709de039204ccc85009a085c27584e502a6019431483e902ba0f9c04c815509de04e443b810682bb1dec4d541558c52019427284eb042e01349c385ab0b5a5e143ed87d9039a073c09c832d13561464afe841327d612fc1f38e4d1c65054e12284391909041e94e810722a5026604c813d09ca13ac277824502a605549d5936722b9055609a804d19c218a403284ef09d64ad49d0821708264fac57283e907ce117c2f188770dd24a7480b865f22a5054e95a93a1307a10e45f28d851af6))))) (q (q (q (ReplayFast.packedGroup 6 0x231cad3862b17cd000e14c80190c565c740258823019e13a40bc9769000505e6000933b1bbd000e1ed80cf0c0a13a414c8823008a007408080190c56032c3638003010600dc110886b10d2251496f84e302f211bcbd6958b26c2021c20b97972f7e1b3c8c28477231505e69968a11233d000e27482991046007408086c702f2138c001417989d20a64411846f2f5a021c2cc8cad2f2e32ccab88c9e80071a144a588711d9e52540019011202e132c80940cf82f2011406740fd934a004a067c62b019e00dc00c801d01961b1c11080fd10d1033e00e81010032032c14c86c70362004c04180ab1046023c0dc8651019d06e654086810072252c80e887105e65f7a0d8c01d053237b45b24179808a0a640bc8823189e105c1ed802d006e007408086c7036206e493e929d203a2cac23b888a837306e4811901683730bdc46b85bf11f106c601b801d02021b1c87790e321d2194446b4179803a18ac03d8013084a0a6405c810388de3f4203dc2ed24b901163158299008a01ec4d98be680f718ac022801901163bdc76d85950b920a6403d89b3003a0a64009949326560b3c6968eb3152d01ee29f8045803a040400c862b01961b1c04f81510026533c4358869128a4b7c6728045007e18dc04185bb0d065ffc871810720210116bff801d0d8e00640658101013e533c435894519ca280493a401d803a3f8402280ab215a05cc8a881830ec22c7200ec01d1fc2027c00c80cb0d8e5f44214897300f62302022cfe1040a447c00e809f008a42b40d880191fc200d408080cb0d8e041c0b987c10a264694884914913ba4402022c019003a011485784eb02f1011608086c7008a00b404184170d0a250c03dd2df03ee16d2022d11f00323f8408080cb0d8e10a44b988c3128a4c94342915909da213200ec62b041a0074856804501560f6c0814045803a42b402281b903fa01ea0dcc20d003a42b40228fe10202006406586c703721a1434180830b7634020dcc949118e150403dc4ef00250116315911f003245647bf875b052e40b200ec045003a0a6462740458c560834081401d841a007400980450032032c1f188c125be006406586c71fc25d7c8a8401da2a606e4271862b22a6040414c8823229211dc32881b90c0a047c106801901961b1c8a782110cfe1e1c426801d126e3a54bdf913d22022a9c8a89769051e275c0c18efe803b14ec00c92eb11e6578c2278ecd221201ec889801d05f60e82108c941128623cc96f8d2f16d506e610681010032032c14c86c722b206e40098823042245220dcd159023e011469681b884231e4c32884770cfe250c96f8d7d0b6908367f08205885645420fec3db0202006414c82d1207a22ea080c01922ae006494a8151002617b4363901b2ebe24fc43896e302020b94055808e820f047c235809f006a041c49e8851106e01d403b800d19d5041e00c86c70b6a041c0fbc76122a1041e065809f1272389405282eb22d100fe04f967110d24b7c4358945007e041c624868483cb1814553415180660f6c5f3810388760a5c0f240cb8bda032a080d1571d5a43b207ed2df261216d204fcfc7211a004421389a520750046846809f205605dc8468103212a1d740089093013e40ac08190952076255c615908d10da25340e4908b20d21c643c984dd211d004604f902b211a040c84a903b12ae0724845886f10a230ac6d28101209a1c2407e8011025621b444e894d10ce4bac2fb9069256219cc00c86030eba17341a687190e3607bc3ff830d0f0e0e3c2df82c90eca40844d1907f089e11bc5784103a076027c81581032076027c175902a8207040c0fb409fa0d213bc84a80ab20b242343ae808320d200b404f90930bde054481d4103820641a20fbc1f702ee42320fbd5ab0bda00ac84841038206138c845410d80321a7a018c04918f603e407b80891cde04347328a4900621fac3a4823d14a6221c50286f91bdd07d67dc96b314b907960fa8a1d14ba07947dc81f715263d3a0fbcc6f1f0a590c69f41f5acda29720f2ca5d27ee319c50e803303ca3e14139949f1901079600c880d26fa46d44fd4095a2aa162c8ac4019812a00cc00c81d5adea3104805841f2031066e20b8f3b005a224c7e94095812a066c0fa83db005a02da0cdc033012a0064761811d887202de2358183161d02563708013016e006436386e30db604742378695012a0b3c6a182cf1a5a23dc986810f0b8905962e9823f2b510256a498fe122aa00ec04a411d853202e400c843500260a643638041023a05a47e490791f8e42445d88b8a823b0a5c52e4095a926347c89e405d9d8e0874bef803f20e1006604a86e1121600640fa805d19ce0a6436d85b3023a1b8400086e3198210ec14b8eef1b0e1db4bcb81d90b2e155453c9358812b006414c8001080a025436d8a38812b025400c81f50dc216cc08e8299017207540b28601052e0794984902c82cb006404a811d03ea16cc20281d5053202e420386e102ca0a640008e5f052e00040cd81e5a416416436289ff1b1d0756370813d02cb1b747ce409583060a5c00c8cc1080a07d475188210dc617c466a401980323d5c8f84019a3e21b8414786e30db6047414b8299000218a403281d52c6e57f46a3880b0d26180c30081651cc22f9c0f284e10b5607dc00c809504165acc19941f797ce079414c947f03ee) (q (ReplayFast.packedGroup 6 0x4c14c846b22a2133402482cf18ae49d49c0981708de052a018c063048e00ac0188073003a004c14c8fe1202e4e04237852308e24d34808407380c6091c015803100e6007400984272522018c123802b006201cc00e8013084e4a5c0318247005600c400e801300e600ec03f8edd10de231c2138299096211bc2389379269a49d203fc01d2c2101ce00e801301ce005401d807f00ae01cc41c8831119221a476e85db22b101fea75910080c70a3414a801d048a018c03f843503e901fe122801d08760a34afe80f9007e3d5c35a846a80c703e407b84171ece01946cb80af0162018a032cf67004a57f201fc295007e007421d8be703e900fe315811120820a3414a803f1f16019458281a71619019682093b9005d00fe01f809f052a0a343158111208252dc5828065005e2c6435681b71f3100fe01f802b00620a54122801d002641045868b0700fe00bc39d972880ff039c8ba8ffb2426481488f403f86fa00fa032cb05161a256c58c403f852a0a343158111208200bc5828bf916190076032803f003a022c01582451a5a01fa045c01d006e019401f862b02224104073808b05d6024c14682950196027c5828b0d043a2c1c356886f061621441be8d63024e02a2065c2eb208202ec5834093805600fa045c03f005645448ac875d003a34b47f08065007e18ac088904101ce0a3412291011bc220d44a6884f113a1c640958351071e07bc0d38b0480ff039c7e990ad216e43bc02b847880cb0074235403f803a11ac01f40639bb2338201fc28d20822c1401f8247044e0a5400e806300ca19cc08886ad20822c3440487f11112256405f81c1124e3d349ad8b190a7a4e42032c09f208201fc586809f02224104073802f1aea0194a2382f51166589c9b8862480c70a6401f809f048e089c14a801d02224104073843d1776254c5868b132706589c01781e91632018c0328fd321d642b45c296de80cb35d40d9949e80c71ab4876947d036a508201fc28d019a4f5c07c804b013600fc1238227052a042c08890410d5a018c45c88b310b24dc4a0c8279038207145868b1301b25bf43ee87e500ca00bc04581bf0aae16c46ef8b190aba2c5a045c37d2e522e8c7c54063807e0a540889041161a00bca23838b1f165ca45838615032d00fe1238227052a0a3400e81112082092404989dd019e1ab413a888d26e2235447788b3129e018c02580f701f2022c76d95b10ba234c40eb803f06d2264c1808b0680c700dc04f80ed00fe35d4031407f81ce42b48768af321c5018e08886ad00c6455c94f8d0d0fe20bac2a34063813e410407e915522923b940658b11094a155c03f904101ce267498380631c925224026883a81fb044482080e705d617cc78f8b0d0016511c05440ed81ce3f4c7f0901b20220bac09440cf851a03368208b04803b0a5400e40639c9211ec32894d4803b0f6c04180ab011e018c1ed801c80c7410458f8c77068a3e6a018d041059e2dc46964025882e2f9c018820725c2018c01295a480c72f9c14c841700620a54088828d08ea410480697c9296e19f453f909f033100c614c841717ce11d4be9904101ce004c015829525c204dc5c48e5b1482584432c9711202a142c02880631e3e11ac01885f9013d00762778130802b033c1ed801d002a00b4820846b161d0076067801d203203b480e80cd01fa3f4c7f08507202903f61ed80ab01063fec1748fe11ba616f470d40ed819e0a3400e90192036091c2778fe10bce3f4c1758ead10da21a444e92df08d640543b08cbf069a402c18695fc803b033c146901b01ce00ac80e8fe105da03b404f9671025221ac80889452ffe3fbc364901709d600747e940ed9fc200ac80e82ed0176568c80a40cf81fa3f82022c2cf29263f8201fc36d1199007680e901509ba30a4809400380660a3c00c8003253e007401f80cf0006455400c929f0d8e222c80c403f8032000c94f84730032000c94f8299090611f48488823002500760019155008a0a5c00e82cf05ca0ea4907401d80060a5c00e8019253e45544c685f310d6251401f92792ffe469c3638a1100064a6400c829901da13a4bed401d8006455400c929f0be6007436392a105da26344358945007e49e4bff91a70ca65d74a4f930918e9011600e800300321b1c3c3880d00660a3c14b929f22aa4a649be81011efe4a841be82ed293e485c60a8c6b08e610f40224101800600cc8aa8019253e17cc406937d0dce0a3c14c80010f7a297c9078a7705ca21ac6078c33128a00fc02240cf8ca2194c0d59278803b0a5c00e880d0f0e000c00c86c700660a3c94f915526fa14c46388c21193232c40228341087a38bc90b401d852e0a3c00e966d053206bc00c97670006455494f85f30c8a3edc167898d10d6251401f88fb008b21744a9403f8032000c94f86c7087a38bc996401d9f6632cc0a880830305000e147801d020218ac363800302a2004c022802d0106105c01f4045803a000c04f80190196533c43492df0d8e01147e9975f21cd0116001809f020201142418019019600740a894cf0026033c80b84dd202613a480a81c92039033e02280cf0856000c02281510032004c5b3846b09ba13a454d40cf8006041a022c01d0006027c00c80cb008a533c43492df10d6251408086c72f864c9c2dd8fef0c6e10ac8d140038006004c00e8ec710de) (ReplayFast.packedGroup 6 0xb24b7f933f003241cc2c394728047008c087802903060a2c5964023805202d407a8023003204a412195b70ba60724b9740f5821e00442d98183021a1904bc240b5803602d407a846f2eb2044a07ac10f00524cfc08980f5092e009427a4113848e00ac85240b5805202d42d9801100320f9c851927e816b16cc008810f00524cfc73e4029805216cc00881b3046a02d4089801926920c94660942b1b6e0f0c0b34113805216cc0d99349022654ac1da84172646432a089c0290b6600440d98235016a50aca95831c816b1a5c34780ed047e348c0e78113016908d601481b3269216cc008801920e61bfc38482338b0e04e20e4c5870882271a0d9c0290b66004400c8251025208cc0e48183274251bc0ac86e5198222643a281b31b5e2eba119c01904a200920e4c0190b6604a4008816703670e7c1d482c10ef21a5c34781b30f6e21e4076402983920434014880f075616aa0e4c029270e160405ec0bd04dd04e627883b509e9049e2c0826e817f006470394fb152100a601480110c0200ac37f8eb30882091a014c0bf027200a414581268053199400c8265004200a45ac41278cca4fc400c812909aa217cad48f270306049a09cc0bf0cca006409c8129261e094426a85fb03924c3499841398cca00641458b511f3a049454840bf8022006405f907310be1dcc38187090b0e091c09c8233049e09d411c8da3046a4e840c183792a6d08d60938d9517460fbc27842338516271cadb4139803202fc42f8247002241cc2c3870904a20a2c16193491a8e380411a85f51ece04e469640bf802202fc119814d054a161c65d829b1c010a9605f80192e5e269c7ce429b803639846058104846702fc0088019025208ccb9789a7048e12cc12895a884671a5c2c38cbb103a12bc6cd40bf80220064b068ced048e02fc127839f04a20ea413a82ad0ef21edc11982e2817f089c00c8ced2c1a004433983c107860a2c383823f06460c940f38975017e03b4301869717ce320c1488889182d0a1600c8eaa850300640e880e3277e04a2120c3c92e9104ee12380bd80320942008c10d017204ec00885fb013e4c2414d8c928023006434e86631c0e0904b478443002204ec1528de5017a0a146d1843309e247ac28787011b3a0a04a8e8d2913890a9623a930904e32f9c6424011821a0a241ed813b026200441388d2d2be60a5a138c13b07b6004409884f507b604c407a80191b5a180c046870902360a6c9848271054a33b4b25869d02520fac1ac828e854b0c2c682413b8c0200ac09a810d0f761ee405c82a52682138c32a813b1b7d0a9608687b9054a043439581350f761ee4165809f27aa133c273931524fe4aec14b42cb813e482c35f929084533fcc8a9413b830608a209ac13500321a7c3dd80b9238a4f4c9ea84ef054d04d607a80190d3e1cac05c93d30c023b6401591d1030604ec09a8c09048e338421b42a58172006404f82a705364f4c9a6930880030a9400085d6838b4bd40e2954a858f006434d96991d310af61d980c50b1d0aee61c8ef1181d005600a83f8855f0054acf42ad802a1b0208cc0150231000600082c68123005404842a980022652153c01516d10a9600a87be853b00544f8429b802a27fa14cc00113d90a5e00a89f2852b000415e428f802a1e62146c01508d1049600a812485130054bb541af802a06ba142c0150c950a06000859e84ff0054509427b802a386213ac01515a909ce00083fc825b0004096419d80020672131c001076109860008c5c84bf0054627425580022a1a128c0152679093e00a86f28267000409942418002361a11cc0150f1908d600a89ce8467000452240d1802a0342118c0152a09088e0008da8843300049744167802a059a05ec0150179085e000928081bb000406e421180023d0a106c0011cbd082e00a965e840f00547494205802a28820fec015198507de00a8d6483df00048e741c980022a3a0dfc0011ad506e600a933a836b00046b941b38002391a097c001025d06c600a898283570004bc541a7802a5d2a0d2c00114c1066600a914c832f00045264179802a4caa0a8c0012a4d052e0008a3a826f00549e6412b80021a8a059c015016502e600a80b88253005414e4127802a082a088c01515a5042e00a8abc820f00545664101802a2ab207ec015158503e600a8ad081ef005456040ed8002178a073c0151575038600a8ac881b3005456d40cf802a2ba2066c0151565032e00a8ac48163005457040af802a2b2a054c015158d000600a8000812712ac7d4408b875e069203fc605154e0232039c003190501961c091c1236e108c7f840638af6245a01fd3af295900c60f783d715ea0e3c23d8f58804b00ac123401d88564a5200ac01d002600540129381007e3f840bd9150804b009404f801d00261204018803f203605ec8144031803a004c14c8025013e11fc23780150d3e0ce47e6934d01c1005601f846b007e00540bd9151007e00540bd82ed006200ac94b403185da00fc00a817b252e091c172803f067e0094146801d006210ec14a8c6680634be49dd8064802b0094146801d1fc2005417582ed05ca3f4c80e8ffb00564eec0328246804b00c47f08025059e0bac2668fd2804b009401880631fc1009600e8031002a0a54820846f004a3352018c03f02f600c2031c01d02e900c6018803f003a))) (q (ReplayFast.packedGroup 6 0x3d2039c023007a0064b9782cf005200442378495093612740dc84bf134e03d45f382432a22076a030c0192e5e077c0308495093a0b1c25e860100f21fba030c16303ae514c058820d2a5900f600c80730052004401e87790d1e1a5c0118a55042204a403087ad1d4901ce04a8023027a01ca04ac09500321edc01180110d1e00a434b8211007a04a4030830a812b008c008868f00521a5c1088019007a04a40308587036a1f1443c827501ea00f40118011003204a434b881d0052025417c9686812b00441f3802309a600a2039c02900221a3c34b8023007a295466a40618f5e1e9443c82a8807b008c3958023073a4efc0e880110032049440886970b0e00a40d0840900c2091a000c3ff000100a60148022806f212cc2a402980520044b5983e7059e4c8c081801080535acc01e89911712091c7ab8029051600f40ea80a680530064094803d0032206401b802920e65cbc0158601103a390c6db874d0c9e556201bc03d0032206401b8f5720e65cbc12889a70e9a36dc3018f67143900de01e80192e5e03d2014c073003200f4b979073103200a4c0582510c062cca014c019007a41cc40c8029012a3a4401b8ed500325cbc83982470bf65ed42d38db7051e28343a681d91e26059a01bc073003200f4b979073006e2e4a04ac073003200f4839809504b2065c1234095803200f4b979073103202543a68db7006f180c01b4095807a1be47338161041901ce00c803d20e60044071819d0bf6091c00880e3007a0064839819d0c06379201ec0730f5a1edc01e80110032008c1ce839b0252038c3618095098209b46f94095803204a436180e310fa069c2468de480e700f4008858700320a0401181190b8201cc0b38183080621f422b813280e700f400882810032008c08c85870b8213047ab8194807b00f4b598022807b00442c3802300e60b3c014846f0032025425785c102ce02fc0948cd52d0a08dcb6482b71b36367426d97512836001401e40bf803201840928246812b1cac01140738032016c1be8023073a00a400c8673005e09ec0a980732bb2511435588b9192e0f7c64c40738ce631c46368c6b18ea1484c2240378bf622b2014c029006e008c01d8029002201c61f3807080770064b598166806f00a405f8011006e00ea022c0132c5e524c04a403b87ce10cc00c803b19825c9a01dc3e719820064b9796990d36198c250951d0372105201bc0290022006401b8023073a04a4a288558806f008c00c839d0252004434783770736099c122802904c61eec05f803709ae1ddc2a88935064d00de05f801105f21c24ab74029806e006467680370bf600ac008846f0032095c496869b024a008c167830b005a001401481f4806f035c01b814d003202fc06b802313ce5cbc83982cf051600442378b89007601140d5854d09c62f9c0534045802202fc23780d7006e008c16789e717120064145803b2a4a41cca2e82471b9e0c2c11e820c80770064b9386031fa100de06b8037073a008a01bc011003202fc072866320e619842a9978d09b2091c01b83ef033e034a01bc2471eae008c167801108de19cc3f9803b1ece128400982ff00e60114a49829101360f7401b845881cb008c00c869b1bba180c1238f5700770b3c008846f00263d9c0229493007644f48aa817f0a91035e05f801901ae03941238f5702261a6c3018f6703e9044e331907c81cb004434b868f01ae1ddc00c8129017e091c7ab825104ea08ec6d38da301da008c2a887032bee02ac6378f3b1689035e00c80bf0022035c1bb82471eae094411c827512fe008c185811f0266066c5a240d7803241ccb978023003204a412384d504a23d746e78a2b03561534aea852a817f15ec00840b183ae514c09540a78032320c148972f0ce6305c07a86ad044e1b4c444890112b20704058892704b902361e1885280df21142c0810c80534e04aef4023804600a405380bf002211bc06b8417048a0394003806f0119039605f80a701ae00a4122801108de008c00c81670306105c072800681f700a401188f681af029c12b8023017e0044069824508de00a432c800791ee004ca49911322a245647f080072201034e1ed802d011902fe05380978bf600642d98245270e04a44d39691125a11d405f8097307102d612181410ba9029e014802301ad01c6015843a80530a1405a93870056004430080230032029c408868f277e073c1458e97005232f4335828d01a6091a014c601004602d49c38011014e1a3c9df81cf1d2e01c414581e9005600a43d2814d003219cc076812d2eb60a347b396151712334466b89ca80e3008c03880191c9e02d49c38019002200ac5158721025a10c205ac023016a01c62778070816b029c05a81350d1e1e943d7862103dd02d605387b9016a00440e193cb02762cb205ac019014e1eec01180290f4a1ebc07d80b5070a4be40fa40b58d1e4f7c26a9384805313bc0ee4023803200a401182c920e606cc05a802900460b242e9880f02262a741018283157d06ce05a802900460b2438196ff058a006400881b304ea41cc6d182451f3906ce00c939720e502d605a802900460b2400c9073022700a401182c92dfe044c99f82328227006422140b58052008c1648019016a080c08794fb0885043e00c9072816b00a401182c90ba602d407ac9a7048d02d600880290046) (q (ReplayFast.packedGroup 6 0x33fc35580c7017e05a45e19735285e3da46b18911036622e4050809d108e2354477936d28ca12d4537882f25d601342b18118817f2d8c05ec0a700060ef41a280bd166a071c59684fb166d02f603f80a727ee067a058c0a7000601fcb878c871a220d140e38b4127ee345a053c0a700fe5c3c61f40a7800602c405e83450c622c1c03f810b000607e40ae970f014e069a05ec10b000601fc5e18f6919fa16042bb8d0315ea10f409940b1877a01fcb878f96814f613c03f40918122048418d4091a80624849b481fb01ea048c0c9407f80fe2c1c61e965b000630e4085807f020a0244a01891f26e2029c616828b2a565454607407f80fe30f405881691872042c0018091280624944aa891f11464dc44f589ef181e0aec3568149272625e426897390c22015c317868b022501fe053807e816330e408580030122500c4928955014e30b440395930161025e33e8675012e201c43188611072237c05e954f2a96030422640bda8062494963891f11ce07ec0508e9f1bae3b9c56c936c81630a2c60740918aae029c6168c39000200bc68d85670aba30dc3bb818918620ddc04880a7185a08040a540918002029c6168811186227444f589ef0216000c61c8b07199a04140348091181d029e1de933102160ef461c8001014e50d40c7837d181e3e5c598957523c24aca053cc39014e30dc2ae802e814f155c68d8001014e535c1de8c392cce1abc0178b530ace2cc41bf8c312aea5172053c3bd18720df45a986af005e0e7c2b3855d186227dc61b40978c5a1aa47cc4095814a1262048c8b70e4e09ca03ec76b031a0ebc03e83190626072cb53407d8ed60ebc2c6807d11560c44a41407f851630b203ec1ed022901e675287c280cb01947f3407383e615c4391884701e501be35689e280c30e74542405ba1de03243ae90f2807719a40814019800216cc00080192f0a16bc32040198032008401d807300561fcc5f384df09da11ac02d403b803200ec0008581012100ee984807304e1006603980230002008444185ad0b5607343ec803b00320de405e83032baa13c201dc0010b561f643ed85ad039e073495a807300c2008c01088830056180405f8379007638c41538a7917ce370a01dc7f3002600ec03782fd065a0a841148be7292501be04f8655270201ba039c023000200841ed8289019e1db4016846b03060c2c01584e9026619540e981d515ed01be38f807d221100860008021019a01ba010c0010b66040c1be80010ce6025c03c80212612000c63a8c8501f224445f383d519390086000809700f201cc08780230206180417f8021004a06ac03f80b108d6193c6c18b0e80f346e40004021804601143dd809500f2029c17f83a5274e0dea00bc017004206920c7c26b020504960928cc48257201c4a8892512aa4b1c48f88a326e224ac0c7855d03f60ecc35683ad018a0af4662939330ae0524ac98e3900aa184403e80a10bce04ac08941bf94123f420d6d137238606b4924405b802648ec4d2922f229e0b9c9fd40038006016a01dc003007506d6001937e8367000c13f41a78006392a0d0c0031709067e0018b20833b000c128419b8006437a0cbc00310bd065600191408317000c6e3418180065b6a0bfc0031795059e0018b2882c7000c59e41618006332a0a9c0031a3905160018a308283000c517413b8006343a09ac0031a3104ce2d691110b5504b63c98cf90b7e386a054c00300b6323c60c80a9140e01a458840eb81d6545a051c567014504a653d80748033006400080450252025c26a411988f646c2032c2d300c901ae2ba92b480d31ab406283b303f658f412091152fba00dc48f892b00d201ac9b8939312f2194c03e812b206e046418f412b8db2164467d814510f504660628118824b015c0894119831a062c57541138ca601f401a8075087e20bc41992e710ca20f415593bc821310f486440ed81da0b041114103800604a207ac569280624844b09369123e228c49587fd075e1e84a41818d2ff21dac9a7809d0f3e1bbc18a82bd01ea164207dc427205103d6061824c81cb02e404f40e381720366345809e81af201c0e240318ac200c200dc01b0301034e3638152819f5c3c000409180320242066cb2f000102fe00c8e4281630064b4c40a785f6008a04ac019145501e600c8eb080e70064b974061859e03ea022d387000100f601182a2807711bc44a403380660a3a014c5f328022094a2c40118b660002003c1f103da041a000c03d005200640228001000e0044a518044800f0114039802b004600f4014803b25c20064b5985fb048a00441f3841708de01840038b4a80c30114011802900565acc00883e72c160b3c237807900c23f4203cc62b00520114015801107ce008c01e80192d664b840fe8073007617ec122841708de19cc03c8b91000f0f0c6db850f09ee0be4003407983fe042406680d9067a033a039c04528ea0042030c03d15f614bc2ad4045807a0064b9789a7008a00a427d80232d66091cb1b81d50fe9011601e80230052011433297b5050e091c26a95fd2cb22602022c023007a0064b9782cf00520044237806100e6124424b84bf134e03d45f3807909c2137c0224073807a006401182cf002211bc039848d1452114c5f381da80f3351c28b407380e600f400c972f20e60044250860301a60fbc0df8b3f1ab6) (ReplayFast.packedGroup 6 0x13bc0214009984a040c0048c270b3a0004041803125da00fc0308070807f020c01880e70a5e4bb42ce8001005e000c01f9749077e24846099369031a01844f380a90e163b440b981ba81070d0c0178803160a08044d883d906fa020c6098c1f0fda0fdc08f982d1839020e3bb881104021674000857d01e6078405c800113163062004c0e7005e040c00480312d6600240188083184a023c58289e913ca304c048c3890121023e0a0814502ce0584297873e81070efc612803f81c62c12004c009000630941a18b0510ae304c0fd8569072200fc3b387a30cf21c44a9783430b3a000402f8c1913d2279460f809703c60cdc60d8c1108a660248d4927c8013000c3fe80a32a9a002406180c1014a553c2b481c5081607ec4ef892111c6248c47f867d01b661440b78489090e02fc3e886a713a622fc46487d511964bac47988390e1e259c22880752c7e588ca7a403ba21e00c2014c3db0052060c01580ab0266560c0184029816e0f6c315802b026600c405d809f0076020c05581311972023c2758111000600bc58f8cb304521a2c0db852f12d600a40ff403b80760f9c07840b7807610bc9c381af2aae5c3c31580e107ce00bc05c80d9000631a46448c950d5602da070c03b085e4e1c0d795570c56038400186ab270e03f4b878111005e02de1c78d628077051c0c1803b161e051c235403b828e11ac05b802b028e033c053818307b618ac099803100760a2c1ce8b1f0202000c58c8b0500de00ba01dc37d035e03ac01d8f05097d02de0158147019e0df40c183db2e1e4e1c05b813308d600c407582b1007503ae0018b0d02a60402049c5f7044a21ac4a2886f107e219c97380931baa352cadd86c901d5054e7838b12826704cc986415198a22c7c19e8cb8827b2c2c1c48b1e82770d0c65840a9941602a209bc2d323c504d63c5803081ff03fc0674133815634b2091cc77068a32e2090c19d19a902c63fd867d0ad602c2051c1fb014503feb9880c881d303a42c8816b01fe18ca048c18d0ff615a442b809082332e9cba4411383da07ac0804059887e015402c850c821f0e74018410d8456471a085d01b02fa4a7a082c303256e00c207ad6b300610186395806081e70ddc0a540e588de082c07240f188d601c2077c20d0061035e081839704f9033631186270bc902061f3808081930c0416d8030814f0c1c7ad803081134e1c081407380025c3c086407180d62c42024c08916e208041028159011202e402f8071040208140ad8049016602e4022881106ee161c053802b00e637f420640a78172161c02480b306ee080410289b110220a2c0ad81590332091c0538cdb0ba61ea40398d9c80e300c41d3814d00e22aba053c24705163002044c005027a0e7402480b9270e066408f805f01360f041458205028600bc00380a71842041c878872880e70f6c1f3802c800b011405c938700be0a2c002813d017211bc0248199059e047c04d800301125bcc0538c21163232c40838cb318be459487883b314e21ab4062818b0ed65b2c3aa8072814f00bc053811117a603da053c003100e00bc23781c5098615a40a88a271446309c58f932300d102260178003017211bc08f809b0aae0abc760916501ae08c2002c3e70009017e00f83970732017c5b88179040202240438a15014e430c0d18024814f007c1cb805f006223dc5b8820102f202240438a1501724e1c10380310372237499f8703014e51cc1f385570876023431586a500060a7471c8c4a814f0a2c0ca405f803e0e5c02f8d2d0061017e00f81b9040e02e41cb805f06ca079455396ff0bfa0a2c348824706460c941e0808d0362079ca2584b91ece3cfc865405f803e0e5c4c98030803f02e410381b908de220c02f8179026e022400f83790fc61f643f283c7039e0804b4d82cf05fa029c05d82952eee3c641dd40a780be081c09b817901120de43ec83c704025a6c1df81e90516091c11380a680bf033c015824711060a2c067805f019a03243ec83c7040203c40f480ee81e3033c01580b900621cbc1f6843b1ea22822077c227077e029e04d8003014e005407780c501e23312077cc2501c70cf460840cf95420c2c01840c991060a2c0dc80cd0056032476d80e3048e1bc43ed858507c103260dc802b01720324a2e8001019a0de40e681d704aa091c1e3820500961f6c3ee80cf01de00c4b6395fd169903be2618d76819302e423780cd09d203243ed828b0056038c1bc84ed03ae2b9c0ab843b171206fa071c1b91db6091c067c5d10de25b1c12140c9837202e406683c700560a2c0e6881f06f25a5476d82470af603243c240cdae1e00041cc8779055e0622064c5d11161031e1df8030814f0ef404d8b05014e0404001859d30ae3bc400092c70aae2ad44928b1f281e00ba05fc425085203ba05ed6f3006102c6104895912f6510a053cb19270e2c32026c04d19a901fe0d08b0e80d7040423780e2809b0674bf44031806230b49c3807e806342a461e83bd00fe5c3c011803100d62d02018c03100fe01340118805021607e40538aef285e3da4588858107ce526c24f8b35087a114c57a8b38814f01fc01183bd00d7080ca3480a6806301fcb87815302c605fc1019469027600c40358134814f01fcb878f970752069c14b80b920c1013661e810b000607e41de807f2e1e029c05880bd146a)))) (q (q (ReplayFast.packedGroup 6 0x220c02793231992416490c921b025a4852010c021002200a417d82f9059e035410f886d113a060c014824700060df41678121077a0f041cb839d051600bc00481130d5a008c1868117004e006c19e80f918c632e406287fb00f9009e0048029048e055458a93870029008e1a3834900b605cc0bb901e802b000c926854300290046008803b005600f41228022802300f401d802b2b060044013804785163352008c03b007a00acac1803b25c20ad415c8245004e0a2c01e802b0616011c52e801125b2191c0c38b9300a204fc53c8ab9149101461858ffb059e08346ed80510611011e20b892d0cb24e6ca19840e808b446c991403b804e00f41238237007600c403d92c100bd00ee01d82fd004e091c11b828b007a560c66a403b804e091c11b828b17ce060c12395c51bca2c3a013c04700e600ec960803d02060114013816900c300d40a64027910618ac004802714d60184124862b00060054356939326e2253c96a815080c33d74001801509861ab471c924c804f220c3158009004e174c2e58197011a006c001802f002a05440379652808f00ec12395fd007a040c7b38437029a1fd201dc03d00c200ac122808b004700c404780470046061c01d822110de0b9446388371ff64cbc213980322f5022e03092e1048a00ac039811f001200f414f82cf3082040c0028883008a4d240458093009f4c8c0274093a77e2ae4b82408b9ff609a404593232ffe486c82e921923e6465c24080928117061c10f886d113a0c3475f8ffb27023e8412991fa80c301cc01e806105fa3b1401880230206220c27684e72af22ad426182e506090186123832300e600f40818097048e08fc0228607011a00bc00193490092220c1de823d061a002416798410432022c027823122ca4c8c7a880c5100e0254106931500c2138422e896c8117263c134822110da22740458002812f00c402fc05f134a023e17282ed23f50236408875e8117483c1a48ce91b3218c43ad8505244901ce01e80cf005601ec03982cf004a57f40c18f67086e2c3c07294930a3502260658543190101ee4d4803080e70ad4167803d019e00ac00481031106602403d872b00e501ee97c8d3900eb006c5874073805e000c09e804f0462459428d852d075a524a027c0030462150c8b2403d80e60914015804f05f200c401e83c1051601d446e8197066a006a03ac04f05f200c4a95934900ea105c4d2938726460bb49284075809e0be401881972c1a0bb46f58b152e1a17d201ec0730056013c17c89fd00ea237499f85d9032e13c420b81af0cd20ea454582af0b0e119401e8b65013101d6027807313fa091403a807b0c8e190c02786692a560be41cf80ed01be0fea03dc1af00e501d6039804f05f2065c7318363035e3edc8bc95750fd65562039c43b048e013c17c8073258208dc27380752692022a03ac04f00e6091c0ce92c080e7013c17c805f048e059403996d1143a0f040d14073809e0be402f8031048e06749a48ade80bf01ec018404f80e60bec027807500be08b2027c08907860f0402780730056060c17d86ff2c1a0094145870706460c9455381e7011a046c21d808a811b023406e81808117351c7b385f4811301cc015843b00e60bec0158183138101d615f82fb075101ce03a807300260b3c9c0846f017101ce1778089000240cc0394089802602249c080fb29d502269a99380810b0b94905407585de00c2026c003005e07dc0268123146e02c2030cd8f0151016616781748087503c4928955258e247c9b885690ff61ab4037814930ae03149c9959304f2179c3088d4b110221d496f976519f501061458008806f1cac01840358206006e0218001006e00d497683d900624d2410088110036060c162804107ce13ac277898713a21c2a020c037040206140a18183009200d41ec92ed2692006c1628043000200bc00380311022105c004804100b200ac858405980061ab41d989d1021a35c40c3815f119220e403b8075018a015c4bc888d011614040e54037806a010c004810100061e1c58c8085134226740388001082e00bc0958b1705320f9c5898109286100d60218417001200dc080800316322c7c4ce89a103fa00bc2b48059071200d202cc807018a0ecc2b4940f006a0524aa5891f031a028404e80e9063500de001804300b200dc659802f020e017c004820129ce323c08381ed196200040c1814b2d660f9c08f803108b62d7201bc05906a64d9c20b800900c200dc0178569006a03e429080ae806b1ab4062985102923bc4a018675006a247c9b88cc504ee015c84295e900e900de1a98009082e022406281fb2e9200dc08c8241222a247c3299085006a4dc44428cc5106e3812044d349053a03d2030d36706a6329c65c81110a4203140fd97dd006e046488a85e70ca642143458e2880b3002435693670086105c1d98083100e01846328ca7144632e451381110e6e148406281fb0a4a00dc08c8241123e092c01a856f00b20d740a7859080c300240218083100e1ab49b38417076602244fa8c5b13f203dc63185210a4a03140fd80370e6e247c53991150ade1e3c0304089805e201c2b48389031a060c08f831a81074d2462580f480c3031435694031c72052448f85e70c5a4dc445181252725010e0218e0d00d5010e40b944b280e2c42004c0890012308201fd70f0002) (q (ReplayFast.packedGroup 6 0xc00581070196007407c400b801201040108201026a0064007800a8043000c7a880232fba01fc00181190426008450180e500d1008e0018c81163229c4658402183e601b400186ad0042041c69580f88043000c35680c5048218f4658401f8012000c35683b3020e32cc658924d018a1d4c063811518bd003e001819b0c62150c07c400b8112000a004c02100125c3c0054009804200240c7800f048a060c8bc80230c8e310c0ac8d23008e007c0194023801e00ac010930d0006034c0078009005e060c08f93a100520df40118c8101ca3d3c63c87ed1526018c63f400ba32a002a010c0f500110076318984a801300e4010803d0c86091401586470052063c025970f19aa00ec013802d0012049c00e807100625f2200ed05101de00741f2403d8242091a010c18f03ea048466a8247005224b432c803b14864e6c01e80212865012e66a818f00764c8c006401382ee1d840094031809a00c200dc26b003500d61358034809301e40184047859e226201fd5ff006100265c98008807b103c004403ba642002201cc2cf1f6d00160188005302500b615b8030804f0024b428030804b1cb40184023800a5842010c2b50061007e12d8008803b0be40184019800a457a00ac00522c5004e00290b2802300148b0400f848e040c11b88f5166100360029150801700141c6911e800b001405c800a800b003c00580050052123c123808100520072005c019001a00a40059353001a00a4013400f88de009a006c019001e105c00882cf001a017443788c700164d4c9f78012801b00141ed800d09de041404c800f803e091c0088005002a365a006c0050192003c0c1800d00420a2c235801a8043002c00882cf020609ac7b2400d803e091c002800c803f002c00882cf003a09a402e8f6710de231c00f935327dd007e7b3800b00220b3c80290010d66401a00ec01d07b610e4016401d83aa0472007c2470022135406b400b80320084015800f0042004400e801f059e53ac00780390022002c010801d05fe0094273803c8043008c23780b900720044167800f030e089443788c700460084007801d007e00e400882cf030e0894436889d000a091401d403f803a003c123810b1a4a37946424025804a00ac012801d001e403401c8011059e00140c3822510de20dc01f82450b4a05ec8f28fad255a49b40c89190807f48b4823924e804b0074007900d007200441679167044a21bc41b802529d648b427c924e807b00441679167044a219c4488247000a470c8fc81ad24920d54bb0919b061a1354afe403ba38645fc9279259061e094a012d2a9208e49c200ec01d00220b3ca75800f00250076007800b0076091400e826b007200441678dc110ce4b440028013084e462401291d4803b040c024801c8077003c5f3402780b20042012c057061e08ba011c011001e016200ec09f0bf2004a007c00b0022001403392ce8017060c0058d3d00d600441678005014e002c00e801f001e524c0159254803f00ac085401d801634f401c8011059e001410e886f10a200a400791e911da43e2007c00b1a7a003c00882cf0072087443788370016007400f400fa1da002e005800f02e600e400882cf000a029c10e886f106e2144011812900562f9a011c029000a4a4c46d91d8803f2144094400f801600e400882cf043a21bc41b885108d604a43158183000a029c012841703aa00367ab8d97263e011a005c00b07b6008cac790e68017002c00f8005014e009412290dc8017002c237818301e1002e01c8011059e009c1b885f3000a087443492df10de20fc41b8867112203241be820f21ce11ac8608e5906121d842dc975f00ee002c007800d00a6015485c85cd11520acc36585bb03f250fc67781150159009e21590e6804711bc05c87c6804326d49979028803f00a4875401180620014008802300620044025801f051600141e08021005600941ba80cd00a2013c09b4011803e0a2c01880050022032495b803f09de00f2008c62b048e007c14580310782009c01d8011004203340289349087617d2028cabf0169013e9a48044804f00c400884ef004100460138183002210ac0bd807480474adc0158022803f00c4010801f0049012e0028f5b00562d2201fc2e51ff500f604282d3007218ac123949510ce232c43788370bda21a496f83b710da227401d8009000a0b943b0817b2ebe46ac71288eb2bfa0c341a7403b800a105c6cb8064804f0b4c00282eb1f9d008e172920e8043001447b4011800a0bac0de40058042001400884ef006226a401081e500210086010800500220a2c01380cf09ca008c2758138804f008414580050062004401483c10786091c3838d2d26920ed2010c011000a00a4123801f833a2cc2002c011000a00a41238015ad66009a002c0150022012c05980870332097c10393d70136008401480090206220c00f8005048e008c07f830b044e0ae4192823f0c0a000c0178217043604bc35680d1078a09e42358261111a040409e84c326b9008e0b4806102050056008802900425acc123802f002a0bf427490891f9605ec0908071163a220c1f395b4802b00640088021019e139401496b3048e008c0138009020657f444189b926460052013c28b0241008e16780110052091c06a821f10d6251401080cf09d600fc27296b3056a08dc0ce93150012) (ReplayFast.packedGroup 3 0x4002802b048a002c02080030d5a18ac0088015001a041c0888793035100360048001000a00ac122800b002a004402080030d5a18ac1d98e3519661e2410a8cb0801700240878811012629ac024400580120104005801b000a041c07c852f0019001600480410016006c0b48005001e4c8c29780091436287c0008025002632e40878037017a00fc04684e11a91004e00480030036105c01780910085003e0048003000a150c020400580120104005801b000a05a4658930900260114926400580120104005801b001232c40f9804100325c5401b8009005e32c43ad8169249a031c001880122ca007c0b680048017))) (q (ReplayFast.packedGroup 2 0xc2a180830011003600480210081002e421817b169d00160048041000600042a1813a800300249c38001000a002c07a81008017041c29780f8800b002400080050082000c315800b02e205ec00d8f510402382a005c00900520104005801b16323204100801726ce41b2005c16926464b8492640018012) (q (ReplayFast.packedGroup 1 0xba002c009001a010400d81f3018a000c002800f036a002a007c009001a010400d813b00010036004800f029a0032007c0090782382c004800d0082) (ReplayFast.packedGroup 0 0x9270e002400281070006000402080f9068600d40658293000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37721 : (runProg 6 (evenMask 217) (s37721,get4 s37721 0) p37721).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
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
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h68 h78 h82 h84 h86 h88 h92 h104 h106 h108 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37721 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3269 63),(R Z6839 u68 68),(R u1 Z3 1)⟩,⟨(R u79 Z790 79),(R (R Z4274 u22 22) u86 86),Z7704,(R u79 Z790 79)⟩,⟨Z1797,(R (R Z5185 u78 78) u124 124),Z1797,Z1797⟩,⟨(R u113 Z2572 113),(R (R Z6010 u68 68) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3519,Z7010,(R u1 Z206 1)⟩,⟨(R u88 Z1161 88),(R Z4616 u124 124),Z7807,(R u88 Z1161 88)⟩,⟨Z1943,(R (R Z5378 u22 22) u86 86),Z1943,Z1943⟩,⟨(R Z2775 u22 22),(R Z6196 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z414 1),Z3722,(R (R (R Z7181 u40 40) u82 82) u104 104),(R u1 Z414 1)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z4919 u78 78) u124 124),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2192,Z5545,Z2192,Z2192⟩,⟨(R u113 Z2952 113),Z6446,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z3881,(R (R Z7363 u40 40) u104 104),(R (R Z614 u92 92) u108 108)⟩,⟨Z1503,Z5028,Z1503,Z1503⟩,⟨(R u106 Z2385 106),(R Z5781 u124 124),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3165 127),(R (R Z6638 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3320,(R (R Z6876 u68 68) u108 108),(R u65 Z24 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R (R (R Z4308 u22 22) u86 86) u124 124),Z7729,(R (R Z887 u20 20) u22 22)⟩,⟨Z1827,(R (R Z5323 u22 22) u86 86),Z1827,Z1827⟩,⟨(R u113 Z2632 113),Z6064,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z258,Z3587,(R Z7030 u108 108),Z258⟩,⟨Z1236,(R Z4716 u124 124),(R (R Z7831 u40 40) u104 104),Z1236⟩,⟨(R Z1972 u104 104),(R (R Z5404 u22 22) u86 86),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2804 u86 86),(R Z6228 u82 82),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨Z460,Z3759,(R (R Z7243 u82 82) u108 108),Z460⟩,⟨Z1361,Z4952,Z1361,Z1361⟩,⟨Z2248,Z5589,Z2248,Z2248⟩,⟨(R u106 Z2997 106),(R (R Z6541 u40 40) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4059 u22 22) u86 86),Z7467,(R Z669 u78 78)⟩,⟨(R Z1548 u86 86),(R (R (R Z5073 u22 22) u78 78) u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2467,Z5829,Z2467,Z2467⟩,⟨Z3201,Z6668,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3380,(R Z6915 u82 82),(R u1 Z42 1)⟩,⟨(R u84 Z953 84),Z4436,(R (R Z7750 u40 40) u104 104),(R u84 Z953 84)⟩,⟨Z1874,(R (R Z5340 u22 22) u86 86),Z1874,Z1874⟩,⟨(R u84 Z2680 84),(R Z6104 u82 82),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u15 Z302 15),Z3633,(R (R Z7100 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1274,(R (R Z4787 u22 22) u86 86),Z1274,Z1274⟩,⟨(R Z2028 u104 104),Z5423,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2850 127),Z6314,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z506 u78 78),Z3810,(R (R Z7260 u82 82) u108 108),(R Z506 u78 78)⟩,⟨(R u28 Z1407 28),Z4978,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2313,Z5659,Z2313,Z2313⟩,⟨(R u63 Z3037 63),Z6570,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4108,Z7594,(R u15 Z728 15)⟩,⟨(R u88 Z1646 88),(R Z5104 u78 78),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2520 49),(R Z5866 u124 124),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3224,(R (R Z6714 u68 68) u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3464,Z6990,(R u65 Z128 65)⟩,⟨(R Z1070 u86 86),Z4556,(R (R (R Z7777 u40 40) u104 104) u108 108),(R Z1070 u86 86)⟩,⟨Z1913,(R (R Z5360 u22 22) u86 86),Z1913,Z1913⟩,⟨(R u113 Z2731 113),Z6146,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3670,(R (R Z7138 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1297,Z4864,Z1297,Z1297⟩,⟨(R u106 Z2169 106),Z5518,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u88 Z2898 88),Z6414,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z555 79),Z3847,(R (R Z7285 u82 82) u108 108),(R u79 Z555 79)⟩,⟨Z1471,Z5008,Z1471,Z1471⟩,⟨Z2357,Z5742,Z2357,Z2357⟩,⟨(R u28 Z3091 28),(R (R Z6604 u40 40) u104 104),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4176 u78 78),(R Z7623 u108 108),(R u79 Z752 79)⟩,⟨Z1735,(R Z5152 u78 78),Z1735,Z1735⟩,⟨(R u113 Z2538 113),(R (R Z5962 u68 68) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3252 127),(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3273 63),(R Z6846 u68 68),(R u1 Z7 1)⟩,⟨(R u79 Z794 79),(R (R Z4278 u22 22) u86 86),(R (R Z7712 u40 40) u104 104),(R u79 Z794 79)⟩,⟨Z1808,(R Z5189 u78 78),Z1808,Z1808⟩,⟨Z2594,(R Z6022 u68 68),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z225 65),Z3536,Z7015,(R u65 Z225 65)⟩,⟨Z1181,(R Z4644 u124 124),(R (R (R Z7818 u40 40) u104 104) u108 108),Z1181⟩,⟨(R Z1950 u40 40),(R (R Z5382 u22 22) u86 86),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2779 u22 22),(R Z6204 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z429,Z3733,(R (R (R Z7195 u40 40) u82 82) u104 104),Z429⟩,⟨(R Z1339 u82 82),(R (R Z4939 u22 22) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2204,Z5550,Z2204,Z2204⟩,⟨(R u113 Z2958 113),Z6497,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z618,Z3885,(R (R (R Z7378 u40 40) u104 104) u108 108),Z618⟩,⟨Z1510,Z5043,Z1510,Z1510⟩,⟨(R Z2398 u78 78),(R Z5786 u124 124),(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3182,(R (R Z6643 u40 40) u104 104),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3326,Z6892,(R u65 Z28 65)⟩,⟨Z934,Z4320,(R (R Z7734 u40 40) u104 104),Z934⟩,⟨Z1834,(R (R Z5327 u22 22) u86 86),Z1834,Z1834⟩,⟨(R u113 Z2636 113),Z6072,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3595,(R Z7042 u82 82),(R Z268 u22 22)⟩,⟨Z1248,(R Z4732 u124 124),(R Z7846 u108 108),Z1248⟩,⟨(R Z1976 u104 104),(R (R Z5408 u22 22) u86 86),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u63 Z2811 63),Z6256,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3763,(R Z7247 u82 82),(R Z481 u42 42)⟩,⟨(R Z1388 u92 92),Z4963,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2252,Z5603,Z2252,Z2252⟩,⟨Z3009,Z6545,Z3009,Z3009⟩⟩,⟨⟨Z680,Z4075,Z7478,Z680⟩,⟨(R (R Z1552 u78 78) u86 86),(R (R (R Z5077 u22 22) u78 78) u86 86),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R Z2479 u40 40),(R Z5835 u124 124),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3210,(R Z6676 u108 108),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3399,Z6961,(R u65 Z66 65)⟩,⟨Z1023,Z4460,Z7757,Z1023⟩,⟨Z1892,(R (R Z5346 u22 22) u86 86),Z1892,Z1892⟩,⟨(R u84 Z2692 84),Z6126,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u15 Z314 15),Z3641,Z7106,(R u15 Z314 15)⟩,⟨Z1285,(R (R Z4791 u22 22) u86 86),Z1285,Z1285⟩,⟨(R Z2104 u42 42),(R Z5441 u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2860,(R (R Z6323 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u15 Z518 15),Z3816,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u15 Z518 15)⟩,⟨(R u28 (R Z1416 u20 20) 28),Z4983,(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2326,(R Z5696 u124 124),Z2326,Z2326⟩,⟨(R u127 Z3062 127),(R (R Z6576 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4116 u124 124),(R (R Z7598 u40 40) u104 104),(R u15 Z739 15)⟩,⟨Z1659,(R Z5111 u78 78),Z1659,Z1659⟩,⟨(R u113 Z2526 113),(R Z5871 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3228,(R (R Z6726 u68 68) u108 108),Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z146,Z3489,(R (R Z6994 u40 40) u104 104),Z146⟩,⟨Z1075,Z4574,(R (R Z7781 u40 40) u104 104),Z1075⟩,⟨Z1920,(R (R Z5364 u22 22) u86 86),Z1920,Z1920⟩,⟨(R u113 Z2739 113),Z6156,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z354,Z3682,(R (R Z7154 u40 40) u104 104),Z354⟩,⟨(R u28 Z1301 28),(R Z4881 u124 124),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R u106 Z2179 106),Z5526,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2912,(R (R Z6422 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨Z565,Z3858,(R Z7291 u82 82),Z565⟩,⟨Z1481,Z5012,Z1481,Z1481⟩,⟨Z2364,(R Z5750 u124 124),Z2364,Z2364⟩,⟨(R u63 Z3127 63),Z6618,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z758,(R (R Z4255 u22 22) u86 86),Z7630,Z758⟩,⟨(R u106 Z1752 106),(R Z5159 u78 78),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2543 49),(R Z5978 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3256 127),(R (R Z6762 u68 68) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3294 127),(R (R (R Z6856 u40 40) u68 68) u104 104),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4292 u22 22) u86 86),(R (R Z7716 u40 40) u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1814,(R (R Z5314 u22 22) u86 86),Z1814,Z1814⟩,⟨(R u49 Z2598 49),Z6032,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3553,(R (R Z7019 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R u88 Z1216 88),(R Z4686 u124 124),(R (R (R Z7823 u40 40) u104 104) u108 108),(R u88 Z1216 88)⟩,⟨Z1958,(R (R Z5387 u22 22) u86 86),Z1958,Z1958⟩,⟨Z2790,(R Z6210 u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z441 65),Z3741,(R Z7219 u82 82),(R u65 Z441 65)⟩,⟨(R u28 Z1344 28),(R (R Z4943 u22 22) u86 86),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2230,Z5565,Z2230,Z2230⟩,⟨Z2978,(R (R Z6507 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z3986 u22 22) u86 86),(R Z7390 u108 108),(R u15 Z630 15)⟩,⟨Z1519,(R Z5049 u124 124),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5803,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3189,(R (R Z6648 u40 40) u104 104),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R Z6904 u82 82),(R u65 Z34 65)⟩,⟨(R Z939 u20 20),Z4359,(R (R Z7741 u40 40) u104 104),(R Z939 u20 20)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5331 u22 22) u86 86),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2664,Z6078,Z2664,Z2664⟩⟩,⟨⟨Z286,Z3613,(R (R Z7048 u82 82) u108 108),Z286⟩,⟨Z1259,Z4740,Z1259,Z1259⟩,⟨(R Z1998 u40 40),(R (R (R Z5413 u22 22) u86 86) u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u63 Z2824 63),(R (R Z6268 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z485 u42 42),Z3769,(R Z7251 u82 82),(R Z485 u42 42)⟩,⟨Z1393,Z4969,Z1393,Z1393⟩,⟨Z2262,Z5613,Z2262,Z2262⟩,⟨Z3018,(R Z6552 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z688,Z4084,Z7584,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5082 u22 22) u78 78) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2504 u104 104),Z5857,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3215,(R Z6686 u108 108),Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z88,Z3418,Z6970,Z88⟩,⟨(R Z1045 u22 22),Z4470,(R Z7762 u108 108),(R Z1045 u22 22)⟩,⟨Z1897,(R (R Z5351 u22 22) u86 86),Z1897,Z1897⟩,⟨(R u49 Z2706 49),Z6134,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3649,Z7122,(R u15 Z320 15)⟩,⟨(R u28 Z1289 28),(R (R (R Z4797 u22 22) u86 86) u124 124),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u106 Z2110 106),Z5465,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6336,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z530 15),Z3827,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u15 Z530 15)⟩,⟨(R u28 (R Z1420 u20 20) 28),Z4991,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2344,(R Z5707 u124 124),Z2344,Z2344⟩,⟨Z3079,(R Z6584 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4128 u22 22) u78 78) u86 86),Z7611,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5128 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z5914,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3238 63),(R Z6737 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z163,Z3496,Z6998,Z163⟩,⟨Z1145,(R Z4582 u124 124),Z7794,Z1145⟩,⟨Z1929,(R (R Z5369 u22 22) u86 86),Z1929,Z1929⟩,⟨Z2750,Z6168,Z2750,Z2750⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3688,(R Z7163 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1305,(R Z4908 u78 78),Z1305,Z1305⟩,⟨(R (R u106 Z2183 106) u108 108),Z5533,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u49 Z2927 49),Z6428,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u28 Z577 28),Z3866,Z7343,(R u28 Z577 28)⟩,⟨Z1493,Z5017,Z1493,Z1493⟩,⟨Z2372,Z5757,Z2372,Z2372⟩,⟨(R u63 Z3140 63),Z6628,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4260 u22 22) u86 86),Z7691,(R u15 Z762 15)⟩,⟨Z1761,(R Z5168 u78 78),Z1761,Z1761⟩,⟨(R u49 Z2547 49),(R Z5994 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3260 127),(R Z6808 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3316 u124 124),(R (R (R Z6866 u40 40) u68 68) u104 104),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4302 u22 22) u86 86),(R Z7725 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1820,(R (R Z5318 u22 22) u86 86),Z1820,Z1820⟩,⟨(R u113 Z2621 113),Z6042,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z244,Z3581,Z7025,Z244⟩,⟨(R u88 (R u84 Z1227 84) 88),Z4696,(R (R Z7827 u40 40) u104 104),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z1968,(R (R Z5393 u22 22) u86 86),Z1968,Z1968⟩,⟨Z2800,(R Z6218 u82 82),Z2800,Z2800⟩⟩,⟨⟨(R u65 Z450 65),Z3747,(R Z7223 u82 82),(R u65 Z450 65)⟩,⟨(R u28 Z1351 28),(R (R Z4948 u22 22) u86 86),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2238 u108 108),Z5578,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z2988 u42 42),Z6530,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4044 u124 124),(R (R Z7446 u40 40) u104 104),(R u79 Z657 79)⟩,⟨Z1530,Z5053,Z1530,Z1530⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5810,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3197,(R Z6654 u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3359,(R Z6909 u82 82),(R u1 Z38 1)⟩,⟨(R u84 Z949 84),Z4400,Z7746,(R u84 Z949 84)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R Z5336 u22 22) u86 86),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨(R Z2671 u20 20),Z6092,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3618,Z7072,(R (R Z297 u78 78) u86 86)⟩,⟨Z1265,(R (R (R Z4752 u22 22) u78 78) u86 86),Z1265,Z1265⟩,⟨Z2022,(R (R (R Z5417 u22 22) u86 86) u124 124),Z2022,Z2022⟩,⟨(R u127 Z2840 127),Z6292,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z499,Z3794,(R Z7256 u82 82),Z499⟩,⟨(R u28 Z1400 28),Z4974,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2295,(R Z5630 u124 124),Z2295,Z2295⟩,⟨(R u63 Z3025 63),Z6562,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z692,Z4098,Z7589,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R (R Z5086 u22 22) u78 78) u86 86) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),(R Z5862 u124 124),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3220,Z6702,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3456,(R (R Z6985 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1063,(R Z4508 u124 124),Z7768,Z1063⟩,⟨Z1905,(R (R Z5355 u22 22) u86 86),Z1905,Z1905⟩,⟨(R u49 Z2717 49),(R (R Z6141 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3663,(R (R Z7130 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1293,Z4827,Z1293,Z1293⟩,⟨(R u106 Z2116 106),Z5509,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2886,Z6406,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z544 79),Z3831,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u79 Z544 79)⟩,⟨Z1465,Z5002,Z1465,Z1465⟩,⟨Z2350,Z5719,Z2350,Z2350⟩,⟨Z3085,Z6598,Z3085,Z3085⟩⟩,⟨⟨(R u79 Z748 79),(R Z4156 u78 78),(R (R Z7615 u40 40) u104 104),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5144 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2534 113),Z5951,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3248 127),(R (R Z6751 u68 68) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3503,(R (R Z7002 u40 40) u104 104),(R Z167 u20 20)⟩,⟨(R Z1154 u24 24),Z4600,(R (R Z7800 u40 40) u104 104),(R Z1154 u24 24)⟩,⟨Z1933,(R (R Z5373 u22 22) u86 86),Z1933,Z1933⟩,⟨Z2764,(R Z6184 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u88 Z393 88),Z3704,Z7170,(R u88 Z393 88)⟩,⟨Z1320,(R Z4913 u78 78),Z1320,Z1320⟩,⟨(R u106 Z2187 106),(R Z5540 u124 124),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2940 113),Z6436,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u28 Z582 28),Z3875,Z7351,(R u28 Z582 28)⟩,⟨Z1497,Z5024,Z1497,Z1497⟩,⟨Z2377,Z5775,Z2377,Z2377⟩,⟨(R u127 Z3154 127),(R (R (R Z6633 u40 40) u104 104) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4267 u22 22) u86 86),Z7695,(R u15 Z766 15)⟩,⟨Z1787,(R (R Z5181 u78 78) u124 124),Z1787,Z1787⟩,⟨(R u49 Z2551 49),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3265 63),(R Z6829 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3270 63),(R (R (R Z6841 u40 40) u68 68) u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z791 79),(R (R Z4275 u22 22) u86 86),(R (R Z7705 u40 40) u104 104),(R u79 Z791 79)⟩,⟨Z1798,(R Z5186 u78 78),Z1798,Z1798⟩,⟨(R u113 Z2573 113),(R (R Z6012 u68 68) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3521,(R Z7011 u108 108),(R u1 Z211 1)⟩,⟨(R u88 Z1162 88),Z4620,(R Z7810 u108 108),(R u88 Z1162 88)⟩,⟨Z1944,(R (R Z5379 u22 22) u86 86),Z1944,Z1944⟩,⟨(R Z2776 u22 22),(R Z6198 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z415 1),Z3725,(R (R Z7183 u82 82) u108 108),(R u1 Z415 1)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4920 u78 78),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2193,Z5546,Z2193,Z2193⟩,⟨(R u113 Z2953 113),Z6448,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z3882,Z7368,(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨Z1504,Z5032,Z1504,Z1504⟩,⟨(R u106 Z2386 106),Z5782,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3166 127),(R (R Z6639 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3323,(R (R Z6877 u68 68) u108 108),(R u65 Z25 65)⟩,⟨(R Z888 u20 20),(R (R Z4309 u22 22) u86 86),Z7731,(R Z888 u20 20)⟩,⟨Z1828,(R (R Z5324 u22 22) u86 86),Z1828,Z1828⟩,⟨(R u113 Z2633 113),Z6066,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z260,Z3589,Z7032,Z260⟩,⟨Z1238,Z4720,(R (R Z7832 u40 40) u104 104),Z1238⟩,⟨(R Z1973 u104 104),(R (R Z5405 u22 22) u86 86),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2805 u86 86),(R Z6230 u82 82),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨Z470,Z3760,(R Z7244 u82 82),Z470⟩,⟨Z1381,Z4953,Z1381,Z1381⟩,⟨Z2249,Z5598,Z2249,Z2249⟩,⟨Z2998,(R (R Z6542 u40 40) u104 104),Z2998,Z2998⟩⟩,⟨⟨Z676,Z4070,(R (R (R Z7469 u40 40) u104 104) u108 108),Z676⟩,⟨(R Z1549 u78 78),(R (R (R Z5074 u22 22) u78 78) u86 86),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R Z2475 u40 40),(R Z5830 u124 124),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3203,Z6669,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,Z6921,(R u1 Z43 1)⟩,⟨Z969,Z4446,(R (R Z7751 u40 40) u104 104),Z969⟩,⟨Z1879,(R (R Z5341 u22 22) u86 86),Z1879,Z1879⟩,⟨(R u84 Z2683 84),Z6112,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u15 Z305 15),Z3635,Z7101,(R u15 Z305 15)⟩,⟨Z1277,(R (R Z4788 u22 22) u86 86),Z1277,Z1277⟩,⟨Z2029,Z5425,Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z6318,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z512,Z3811,(R Z7262 u82 82),Z512⟩,⟨(R u28 Z1410 28),Z4980,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2317,(R Z5661 u124 124),Z2317,Z2317⟩,⟨(R u127 Z3056 127),Z6572,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4109,Z7595,(R u15 Z730 15)⟩,⟨(R u88 Z1647 88),(R Z5105 u78 78),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2522 49),(R Z5868 u124 124),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3225,(R Z6720 u68 68),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3465,Z6991,(R u65 Z129 65)⟩,⟨(R Z1071 u86 86),Z4566,(R (R Z7778 u40 40) u104 104),(R Z1071 u86 86)⟩,⟨Z1917,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1917,Z1917⟩,⟨(R u113 Z2732 113),Z6148,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3672,(R (R Z7145 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1298,(R Z4866 u124 124),Z1298,Z1298⟩,⟨(R u106 Z2170 106),(R Z5519 u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u88 Z2900 88),Z6416,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z556 79),Z3848,(R (R Z7286 u82 82) u108 108),(R u79 Z556 79)⟩,⟨Z1478,Z5009,Z1478,Z1478⟩,⟨Z2358,(R Z5745 u124 124),Z2358,Z2358⟩,⟨Z3092,Z6608,Z3092,Z3092⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4184 u78 78) u124 124),(R Z7624 u108 108),(R u79 Z753 79)⟩,⟨(R Z1736 u42 42),(R Z5153 u78 78),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2540 113),(R (R Z5964 u68 68) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3253 127),(R (R Z6758 u68 68) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3274 63),(R (R (R Z6849 u40 40) u68 68) u104 104),(R u1 Z8 1)⟩,⟨(R Z810 u78 78),(R (R Z4279 u22 22) u86 86),(R (R (R Z7713 u40 40) u104 104) u108 108),(R Z810 u78 78)⟩,⟨Z1809,(R (R Z5190 u78 78) u124 124),Z1809,Z1809⟩,⟨(R u49 Z2595 49),(R Z6026 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3540,(R (R Z7016 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4676,(R (R Z7819 u40 40) u104 104),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z1955,(R (R Z5384 u22 22) u86 86),Z1955,Z1955⟩,⟨Z2781,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3735,(R Z7216 u82 82),(R u65 Z434 65)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z4940 u22 22) u86 86),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2212,Z5554,Z2212,Z2212⟩,⟨Z2961,Z6498,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z619 15),Z3886,(R (R Z7379 u40 40) u104 104),(R u15 Z619 15)⟩,⟨Z1512,Z5044,Z1512,Z1512⟩,⟨Z2401,(R Z5788 u124 124),Z2401,Z2401⟩,⟨Z3183,(R (R Z6644 u40 40) u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3327,(R (R Z6894 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z935,Z4336,Z7735,Z935⟩,⟨Z1838,(R (R Z5328 u22 22) u86 86),Z1838,Z1838⟩,⟨Z2647,(R (R Z6074 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R Z270 u22 22),Z3596,(R Z7044 u82 82),(R Z270 u22 22)⟩,⟨Z1254,(R Z4733 u78 78),(R Z7847 u108 108),Z1254⟩,⟨Z1977,(R (R Z5409 u22 22) u86 86),Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z6260,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z482 u42 42),Z3764,(R Z7248 u82 82),(R Z482 u42 42)⟩,⟨(R Z1389 u92 92),(R Z4964 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2259,Z5604,Z2259,Z2259⟩,⟨(R u106 Z3010 106),Z6546,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z682,Z4078,Z7579,Z682⟩,⟨Z1553,(R (R (R Z5078 u22 22) u78 78) u86 86),Z1553,Z1553⟩,⟨(R (R Z2501 u104 104) u108 108),Z5853,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3211,(R Z6678 u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3403,Z6962,(R u65 Z68 65)⟩,⟨Z1037,(R Z4462 u124 124),Z7758,Z1037⟩,⟨Z1893,(R (R Z5348 u22 22) u86 86),Z1893,Z1893⟩,⟨(R Z2694 u124 124),Z6128,(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨(R u15 Z315 15),Z3642,Z7118,(R u15 Z315 15)⟩,⟨Z1286,(R (R Z4793 u22 22) u86 86),Z1286,Z1286⟩,⟨(R Z2105 u42 42),Z5451,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2870,(R (R Z6324 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z519 15),Z3817,(R Z7266 u82 82),(R u15 Z519 15)⟩,⟨(R u28 Z1417 28),Z4987,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2328,Z5697,Z2328,Z2328⟩,⟨(R u127 Z3063 127),Z6578,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4120,Z7599,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5112 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),(R Z5872 u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3229,(R Z6727 u68 68),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z152,Z3491,Z6995,Z152⟩,⟨Z1129,Z4576,Z7786,Z1129⟩,⟨Z1922,(R (R Z5365 u22 22) u86 86),Z1922,Z1922⟩,⟨(R u113 Z2743 113),Z6158,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z364,Z3683,(R (R Z7155 u40 40) u104 104),Z364⟩,⟨(R u28 Z1302 28),(R (R (R Z4905 u22 22) u78 78) u86 86),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u106 Z2180 106),Z5528,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u49 Z2917 49),(R (R Z6423 u40 40) u104 104),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z567,Z3860,Z7321,Z567⟩,⟨Z1482,Z5013,Z1482,Z1482⟩,⟨Z2368,(R Z5752 u124 124),Z2368,Z2368⟩,⟨(R u63 Z3128 63),Z6622,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4257 u22 22) u86 86),Z7688,(R u15 Z759 15)⟩,⟨(R u106 Z1753 106),(R Z5161 u78 78),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2544 49),(R Z5980 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z6772 u40 40) u68 68) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 Z3298 127),(R (R (R Z6863 u40 40) u68 68) u104 104),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4294 u22 22) u86 86),(R (R Z7717 u40 40) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1815,(R (R Z5315 u22 22) u86 86),Z1815,Z1815⟩,⟨(R u49 Z2607 49),(R Z6034 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3557,(R (R Z7020 u40 40) u104 104),(R u65 Z237 65)⟩,⟨(R u88 Z1218 88),(R Z4688 u124 124),(R (R (R Z7824 u40 40) u104 104) u108 108),(R u88 Z1218 88)⟩,⟨Z1959,(R (R (R Z5388 u22 22) u86 86) u124 124),Z1959,Z1959⟩,⟨Z2791,(R Z6212 u82 82),Z2791,Z2791⟩⟩,⟨⟨(R u65 Z446 65),Z3742,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u65 Z446 65)⟩,⟨(R u28 Z1345 28),(R (R Z4944 u22 22) u86 86),(R u28 Z1345 28),(R u28 Z1345 28)⟩,⟨Z2235,Z5573,Z2235,Z2235⟩,⟨Z2980,Z6512,Z2980,Z2980⟩⟩,⟨⟨(R u15 Z631 15),Z4000,Z7434,(R u15 Z631 15)⟩,⟨(R Z1522 u22 22),Z5050,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5805 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3194,(R (R Z6650 u40 40) u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z35,Z3353,(R Z6906 u82 82),Z35⟩,⟨(R Z940 u20 20),(R Z4364 u124 124),Z7742,(R Z940 u20 20)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R Z5332 u22 22) u86 86),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨Z2668,(R Z6084 u108 108),Z2668,Z2668⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3614,(R Z7050 u82 82),(R (R Z294 u78 78) u86 86)⟩,⟨Z1260,Z4743,Z1260,Z1260⟩,⟨(R Z2001 u40 40),(R (R Z5414 u22 22) u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2826 63),Z6272,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z488,Z3773,(R (R Z7252 u82 82) u108 108),Z488⟩,⟨(R u28 Z1395 28),Z4970,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R Z2263 u42 42),(R Z5615 u124 124),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u63 Z3019 63),Z6554,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z689,Z4086,Z7586,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5083 u22 22) u78 78) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5858 u124 124),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3216,(R Z6688 u108 108),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3420,Z6982,(R u1 Z89 1)⟩,⟨(R Z1046 u22 22),Z4492,Z7764,(R Z1046 u22 22)⟩,⟨Z1899,(R (R Z5352 u22 22) u86 86),Z1899,Z1899⟩,⟨(R u49 Z2707 49),Z6136,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3651,(R Z7123 u108 108),(R u79 Z328 79)⟩,⟨(R u28 Z1290 28),(R (R Z4798 u22 22) u86 86),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u106 Z2112 106),(R Z5471 u124 124),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6338,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z531 15),Z3828,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u15 Z531 15)⟩,⟨Z1447,Z4998,Z1447,Z1447⟩,⟨Z2345,Z5708,Z2345,Z2345⟩,⟨(R u28 Z3080 28),Z6588,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4140 u78 78),(R (R Z7612 u40 40) u104 104),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5134 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),(R (R Z5927 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3241 63),(R (R (R Z6741 u40 40) u68 68) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3498,Z6999,(R Z164 u20 20)⟩,⟨(R Z1150 u24 24),(R Z4584 u124 124),Z7795,(R Z1150 u24 24)⟩,⟨Z1930,(R (R Z5370 u22 22) u86 86),Z1930,Z1930⟩,⟨Z2753,(R Z6172 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3697,(R Z7164 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1306,(R Z4909 u78 78),Z1306,Z1306⟩,⟨(R (R u106 Z2184 106) u108 108),Z5534,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u49 Z2929 49),(R Z6430 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u28 Z579 28),Z3868,Z7344,(R u28 Z579 28)⟩,⟨Z1494,(R Z5019 u124 124),Z1494,Z1494⟩,⟨(R Z2373 u42 42),(R Z5759 u124 124),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3151 127),(R (R Z6630 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4262 u22 22) u86 86),(R Z7692 u108 108),(R u15 Z763 15)⟩,⟨Z1765,(R (R Z5170 u78 78) u124 124),Z1765,Z1765⟩,⟨(R u49 Z2548 49),(R Z5996 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3261 127),(R Z6809 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,(R (R (R Z6867 u40 40) u68 68) u104 104),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4305 u22 22) u86 86) u124 124),(R Z7726 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1821,(R (R Z5319 u22 22) u86 86),Z1821,Z1821⟩,⟨(R u113 Z2622 113),Z6050,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z247,Z3582,Z7026,Z247⟩,⟨(R u88 Z1228 88),(R Z4704 u124 124),(R (R Z7828 u40 40) u104 104),(R u88 Z1228 88)⟩,⟨Z1969,(R (R Z5394 u22 22) u86 86),Z1969,Z1969⟩,⟨(R Z2801 u86 86),(R Z6220 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z452 65),Z3749,(R Z7226 u82 82),(R u65 Z452 65)⟩,⟨Z1355,(R (R Z4949 u22 22) u86 86),Z1355,Z1355⟩,⟨(R Z2240 u108 108),Z5581,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z2989 u42 42),Z6534,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4052 u78 78),Z7451,(R u79 Z658 79)⟩,⟨Z1533,(R Z5054 u124 124),Z1533,Z1533⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5812 u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3198,(R Z6656 u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,(R (R (R Z6910 u40 40) u82 82) u104 104),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),Z4408,Z7747,(R u84 Z950 84)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R Z5337 u22 22) u86 86),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨(R Z2672 u20 20),Z6098,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3619,Z7096,(R (R Z298 u78 78) u86 86)⟩,⟨Z1267,(R (R Z4784 u22 22) u86 86),Z1267,Z1267⟩,⟨(R Z2024 u104 104),Z5418,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2846 127),Z6300,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u106 Z500 106),Z3797,(R Z7257 u82 82),(R u106 Z500 106)⟩,⟨(R u28 Z1401 28),Z4975,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2300,(R Z5641 u124 124),Z2300,Z2300⟩,⟨(R u63 Z3030 63),Z6564,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z693,Z4100,(R (R Z7590 u40 40) u104 104),Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5087 u22 22) u78 78) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2514 49),Z5863,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3221,Z6706,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,Z6986,(R u1 Z104 1)⟩,⟨Z1064,(R Z4546 u124 124),Z7774,Z1064⟩,⟨Z1906,(R (R Z5357 u22 22) u86 86),Z1906,Z1906⟩,⟨(R u49 Z2718 49),(R (R Z6142 u40 40) u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3665,Z7131,(R u79 Z340 79)⟩,⟨Z1294,Z4830,Z1294,Z1294⟩,⟨Z2135,Z5510,Z2135,Z2135⟩,⟨(R u88 Z2889 88),Z6408,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z545 79),Z3832,(R Z7282 u82 82),(R u79 Z545 79)⟩,⟨Z1466,Z5003,Z1466,Z1466⟩,⟨Z2351,(R Z5723 u124 124),Z2351,Z2351⟩,⟨(R u28 Z3086 28),Z6600,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4168 u78 78),(R (R Z7616 u40 40) u104 104),(R u79 Z749 79)⟩,⟨Z1712,(R (R Z5146 u78 78) u124 124),Z1712,Z1712⟩,⟨(R u113 Z2535 113),(R Z5954 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3249 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z194,Z3505,Z7007,Z194⟩,⟨(R u88 Z1156 88),Z4604,(R (R Z7801 u40 40) u104 104),(R u88 Z1156 88)⟩,⟨Z1934,(R (R Z5374 u22 22) u86 86),Z1934,Z1934⟩,⟨Z2765,(R Z6190 u82 82),Z2765,Z2765⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3706,(R Z7177 u82 82),(R (R Z401 u68 68) u104 104)⟩,⟨Z1321,(R Z4916 u78 78),Z1321,Z1321⟩,⟨(R (R u106 Z2188 106) u108 108),Z5541,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u113 Z2943 113),Z6438,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u28 Z585 28),Z3878,Z7352,(R u28 Z585 28)⟩,⟨Z1499,Z5025,Z1499,Z1499⟩,⟨(R u106 Z2379 106),(R Z5777 u124 124),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3162 127),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4270 u22 22) u86 86),Z7696,(R u15 Z767 15)⟩,⟨Z1788,(R Z5182 u78 78),Z1788,Z1788⟩,⟨(R u113 Z2568 113),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3266 63),(R (R (R Z6832 u40 40) u68 68) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3271 63),(R (R Z6843 u68 68) u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),(R (R Z4276 u22 22) u86 86),Z7706,(R u79 Z792 79)⟩,⟨Z1799,(R Z5187 u78 78),Z1799,Z1799⟩,⟨(R u113 Z2575 113),(R Z6014 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3524,Z7012,(R u1 Z213 1)⟩,⟨Z1167,Z4628,Z7813,Z1167⟩,⟨(R Z1945 u40 40),(R (R (R Z5380 u22 22) u86 86) u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2777 u22 22),(R Z6200 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z424 1),Z3726,(R Z7186 u82 82),(R u1 Z424 1)⟩,⟨(R Z1337 u92 92),(R (R Z4937 u22 22) u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2197,Z5547,Z2197,Z2197⟩,⟨(R u113 Z2955 113),Z6494,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z3883,(R (R Z7370 u40 40) u104 104),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨Z1506,(R Z5034 u124 124),Z1506,Z1506⟩,⟨Z2388,(R Z5784 u124 124),Z2388,Z2388⟩,⟨Z3175,(R (R Z6640 u40 40) u104 104),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3324,(R Z6882 u68 68),(R u65 Z26 65)⟩,⟨(R Z889 u22 22),(R (R Z4310 u22 22) u86 86),Z7732,(R Z889 u22 22)⟩,⟨Z1832,(R (R (R Z5325 u22 22) u86 86) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2634 113),Z6068,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z262,Z3591,Z7036,Z262⟩,⟨Z1239,(R Z4722 u124 124),(R Z7844 u108 108),Z1239⟩,⟨(R Z1974 u104 104),(R (R (R Z5406 u22 22) u86 86) u124 124),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2806,(R Z6232 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z471,Z3761,(R Z7245 u82 82),Z471⟩,⟨Z1382,Z4955,Z1382,Z1382⟩,⟨Z2250,Z5599,Z2250,Z2250⟩,⟨(R u106 Z3001 106),(R (R Z6543 u40 40) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z677,Z4071,(R (R Z7470 u40 40) u104 104),Z677⟩,⟨(R (R Z1550 u78 78) u86 86),(R (R (R Z5075 u22 22) u78 78) u86 86),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨Z2477,(R Z5833 u124 124),Z2477,Z2477⟩,⟨Z3208,Z6670,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3395,(R (R Z6925 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4448,(R (R Z7752 u40 40) u104 104),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1885,(R (R Z5342 u22 22) u86 86),Z1885,Z1885⟩,⟨(R u84 Z2686 84),Z6118,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u15 Z308 15),Z3637,(R Z7102 u108 108),(R u15 Z308 15)⟩,⟨Z1282,(R (R Z4789 u22 22) u86 86),Z1282,Z1282⟩,⟨Z2083,Z5427,Z2083,Z2083⟩,⟨Z2855,Z6320,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z513 15),Z3813,(R Z7263 u82 82),(R u15 Z513 15)⟩,⟨(R u28 Z1413 28),Z4981,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2318,(R Z5670 u124 124),Z2318,Z2318⟩,⟨(R u127 Z3057 127),(R (R Z6574 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4112,Z7596,(R u15 Z732 15)⟩,⟨(R u88 Z1652 88),(R Z5106 u78 78),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2524 49),(R Z5869 u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3226,(R Z6721 u68 68),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3467,Z6992,(R u65 Z130 65)⟩,⟨(R Z1072 u86 86),Z4568,(R (R Z7779 u40 40) u104 104),(R Z1072 u86 86)⟩,⟨Z1918,(R (R Z5362 u22 22) u86 86),Z1918,Z1918⟩,⟨(R u113 Z2733 113),(R Z6152 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z349,Z3677,Z7146,Z349⟩,⟨(R u28 Z1299 28),(R Z4874 u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u106 Z2171 106),Z5521,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u88 Z2903 88),Z6418,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z557 79),Z3849,(R Z7289 u82 82),(R u79 Z557 79)⟩,⟨Z1479,(R Z5010 u124 124),Z1479,Z1479⟩,⟨Z2362,(R Z5748 u124 124),Z2362,Z2362⟩,⟨Z3124,(R Z6612 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4253 u22 22) u86 86),(R Z7625 u108 108),(R u79 Z754 79)⟩,⟨(R Z1737 u42 42),(R (R Z5155 u78 78) u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2541,(R Z5968 u68 68),Z2541,Z2541⟩,⟨(R u127 Z3254 127),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3292 127),(R Z6854 u68 68),(R u1 Z9 1)⟩,⟨Z811,(R (R Z4282 u22 22) u86 86),(R (R Z7714 u40 40) u104 104),Z811⟩,⟨Z1812,(R (R Z5192 u78 78) u124 124),Z1812,Z1812⟩,⟨(R u49 Z2596 49),(R Z6028 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3542,(R (R (R Z7017 u40 40) u104 104) u108 108),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4678,(R (R Z7820 u40 40) u104 104),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z1956,(R (R Z5385 u22 22) u86 86),Z1956,Z1956⟩,⟨Z2782,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z437 65),Z3738,(R Z7217 u82 82),(R u65 Z437 65)⟩,⟨Z1341,(R (R Z4941 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2214,Z5555,Z2214,Z2214⟩,⟨Z2965,Z6504,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z3911 u22 22) u86 86),(R (R Z7381 u40 40) u104 104),(R u15 Z621 15)⟩,⟨Z1513,(R Z5045 u124 124),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5794 u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3184,(R (R Z6646 u40 40) u104 104),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3328,Z6895,(R u65 Z30 65)⟩,⟨Z937,Z4356,Z7739,Z937⟩,⟨(R Z1839 u40 40),(R (R Z5329 u22 22) u86 86),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2652,(R (R Z6075 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨(R Z272 u22 22),Z3601,(R (R (R Z7046 u40 40) u82 82) u104 104),(R Z272 u22 22)⟩,⟨Z1256,(R (R Z4735 u22 22) u86 86),(R Z7848 u108 108),Z1256⟩,⟨Z1989,(R (R Z5411 u22 22) u86 86),Z1989,Z1989⟩,⟨(R u63 Z2815 63),Z6264,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3765,(R Z7249 u82 82),(R Z483 u42 42)⟩,⟨(R Z1390 u92 92),Z4966,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2260,Z5605,Z2260,Z2260⟩,⟨(R u106 Z3011 106),Z6548,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z683,Z4080,(R (R Z7581 u40 40) u104 104),Z683⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5079 u22 22) u78 78) u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z5855 u124 124),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3212,(R Z6681 u108 108),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3412,(R (R Z6964 u40 40) u104 104),(R u65 Z70 65)⟩,⟨Z1038,(R Z4464 u124 124),(R Z7759 u108 108),Z1038⟩,⟨Z1894,(R (R Z5349 u22 22) u86 86),Z1894,Z1894⟩,⟨Z2700,Z6130,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z317 15),Z3644,Z7119,(R u15 Z317 15)⟩,⟨Z1287,(R (R Z4795 u22 22) u86 86),Z1287,Z1287⟩,⟨(R Z2107 u42 42),(R Z5462 u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2880 u40 40),Z6328,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z524 15),Z3823,(R Z7270 u82 82),(R u15 Z524 15)⟩,⟨(R u28 (R Z1418 u20 20) 28),Z4988,(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2342,Z5704,Z2342,Z2342⟩,⟨(R Z3068 u124 124),Z6580,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z4126 u22 22) u78 78) u86 86),Z7602,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5116 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),(R Z5886 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3234 63),(R (R Z6731 u68 68) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨Z159,Z3493,(R Z6996 u108 108),Z159⟩,⟨Z1141,Z4580,(R Z7789 u108 108),Z1141⟩,⟨Z1923,(R (R Z5367 u22 22) u86 86),Z1923,Z1923⟩,⟨(R u113 Z2744 113),Z6164,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3684,(R (R Z7156 u40 40) u104 104),(R Z374 u24 24)⟩,⟨(R u28 Z1303 28),(R Z4906 u78 78),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R u106 Z2181 106),Z5531,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u49 Z2920 49),(R (R Z6424 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u28 Z568 28),Z3861,Z7322,(R u28 Z568 28)⟩,⟨Z1490,Z5015,Z1490,Z1490⟩,⟨(R Z2369 u42 42),Z5755,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3136 63),Z6624,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4258 u22 22) u86 86),Z7689,(R u15 Z760 15)⟩,⟨(R u106 Z1755 106),(R (R Z5163 u78 78) u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2545 49),(R Z5990 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3258 127),(R Z6783 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3299 127),(R (R (R (R Z6864 u40 40) u68 68) u104 104) u108 108),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4298 u22 22) u86 86),(R Z7723 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,(R (R Z5316 u22 22) u86 86),Z1817,Z1817⟩,⟨(R u49 Z2609 49),(R Z6036 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3559,(R (R Z7021 u40 40) u104 104),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4692,(R (R (R Z7825 u40 40) u104 104) u108 108),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z1960,(R (R Z5389 u22 22) u86 86),Z1960,Z1960⟩,⟨Z2793,(R (R Z6214 u82 82) u108 108),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z447 65),Z3745,(R Z7221 u82 82),(R u65 Z447 65)⟩,⟨(R u28 Z1349 28),(R (R Z4946 u22 22) u86 86),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2236 u108 108),Z5574,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z2986 u42 42),Z6518,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z634 15),Z4016,(R (R Z7437 u40 40) u104 104),(R u15 Z634 15)⟩,⟨(R Z1525 u22 22),Z5051,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5807,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3195,(R (R Z6651 u40 40) u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3355,(R Z6907 u82 82),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),Z4381,(R Z7743 u108 108),(R Z941 u20 20)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5334 u22 22) u86 86),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R Z2669 u20 20),Z6088,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R Z295 u78 78),Z3615,(R Z7052 u82 82),(R Z295 u78 78)⟩,⟨Z1262,Z4747,Z1262,Z1262⟩,⟨(R Z2002 u40 40),(R (R (R Z5415 u22 22) u86 86) u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2834 127),(R Z6276 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3774,(R Z7254 u82 82),(R u106 Z489 106)⟩,⟨(R u28 Z1397 28),Z4971,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2264 u42 42),Z5619,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u63 Z3023 63),Z6556,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z690,Z4088,Z7587,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5084 u22 22) u78 78) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2509 49),Z5859,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3217,Z6696,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3451,Z6983,(R u1 Z90 1)⟩,⟨(R Z1048 u22 22),Z4494,Z7766,(R Z1048 u22 22)⟩,⟨Z1900,(R (R Z5353 u22 22) u86 86),Z1900,Z1900⟩,⟨(R u49 Z2712 49),Z6138,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3658,Z7127,(R u79 Z331 79)⟩,⟨(R u28 Z1291 28),Z4816,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u106 Z2113 106),(R Z5504 u124 124),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6344,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z539 79),Z3829,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u79 Z539 79)⟩,⟨Z1452,Z4999,Z1452,Z1452⟩,⟨Z2347,Z5713,Z2347,Z2347⟩,⟨(R u28 Z3081 28),Z6590,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4146 u78 78),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5136 u78 78) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2532 113),Z5930,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3244 63),(R Z6744 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3500,Z7000,(R Z165 u20 20)⟩,⟨(R Z1151 u24 24),Z4588,(R (R (R Z7798 u40 40) u104 104) u108 108),(R Z1151 u24 24)⟩,⟨Z1931,(R (R (R Z5371 u22 22) u86 86) u124 124),Z1931,Z1931⟩,⟨Z2755,(R Z6174 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3701,(R Z7165 u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1307,(R Z4910 u78 78),Z1307,Z1307⟩,⟨(R (R u106 Z2185 106) u108 108),Z5538,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u49 Z2930 49),(R Z6432 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z580,Z3873,(R (R Z7346 u40 40) u104 104),Z580⟩,⟨Z1495,Z5021,Z1495,Z1495⟩,⟨(R u106 Z2375 106),(R Z5766 u124 124),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3152 127),(R (R Z6631 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4265 u22 22) u86 86),Z7693,(R u15 Z764 15)⟩,⟨Z1770,(R Z5178 u78 78),Z1770,Z1770⟩,⟨(R u49 Z2549 49),(R Z5998 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z6811 u40 40) u68 68) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3318,(R (R (R Z6868 u40 40) u68 68) u104 104),(R u65 Z22 65)⟩,⟨(R (R Z885 u20 20) u22 22),(R (R (R Z4306 u22 22) u86 86) u124 124),Z7727,(R (R Z885 u20 20) u22 22)⟩,⟨Z1822,(R (R Z5321 u22 22) u86 86),Z1822,Z1822⟩,⟨(R u113 Z2623 113),Z6052,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z249,Z3585,(R Z7027 u108 108),Z249⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4712,(R (R Z7829 u40 40) u104 104),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1970,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1970,Z1970⟩,⟨(R Z2802 u86 86),(R Z6222 u82 82),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z455,Z3756,(R Z7238 u82 82),Z455⟩,⟨Z1356,(R (R (R Z4950 u22 22) u86 86) u124 124),Z1356,Z1356⟩,⟨Z2241,Z5585,Z2241,Z2241⟩,⟨(R Z2990 u42 42),Z6536,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4057 u22 22) u86 86),Z7460,(R u79 Z659 79)⟩,⟨Z1539,Z5055,Z1539,Z1539⟩,⟨Z2454,Z5813,Z2454,Z2454⟩,⟨Z3199,Z6660,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3375,(R Z6911 u82 82),(R u1 Z40 1)⟩,⟨(R u84 Z951 84),Z4426,(R (R Z7748 u40 40) u104 104),(R u84 Z951 84)⟩,⟨Z1871,(R (R (R Z5338 u22 22) u86 86) u124 124),Z1871,Z1871⟩,⟨(R Z2673 u20 20),Z6100,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3620,Z7097,(R (R Z299 u78 78) u86 86)⟩,⟨Z1268,(R (R Z4785 u22 22) u86 86),Z1268,Z1268⟩,⟨(R Z2025 u104 104),Z5419,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2847 127),Z6310,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u106 Z501 106),Z3799,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u106 Z501 106)⟩,⟨(R u28 Z1404 28),Z4976,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2303,(R Z5648 u124 124),Z2303,Z2303⟩,⟨(R u63 Z3031 63),Z6566,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z694,Z4104,Z7591,Z694⟩,⟨Z1606,(R Z5094 u78 78),Z1606,Z1606⟩,⟨(R u49 Z2515 49),(R Z5864 u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3222,Z6710,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R Z6987 u108 108),(R u65 Z126 65)⟩,⟨Z1065,(R Z4548 u124 124),Z7775,Z1065⟩,⟨Z1907,(R (R Z5358 u22 22) u86 86),Z1907,Z1907⟩,⟨(R u49 Z2719 49),(R (R Z6143 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3666,Z7134,(R u79 Z341 79)⟩,⟨Z1295,Z4855,Z1295,Z1295⟩,⟨(R u106 Z2167 106),Z5511,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u88 Z2892 88),Z6410,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z550 79),Z3842,(R (R Z7283 u82 82) u108 108),(R u79 Z550 79)⟩,⟨Z1467,Z5004,Z1467,Z1467⟩,⟨Z2352,(R Z5730 u124 124),Z2352,Z2352⟩,⟨(R u28 Z3087 28),(R (R Z6602 u40 40) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4170 u78 78),(R (R Z7617 u40 40) u104 104),(R u79 Z750 79)⟩,⟨(R Z1733 u42 42),(R Z5148 u78 78),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2536 113),(R Z5956 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3250 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3506,Z7008,(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),Z4608,(R (R Z7802 u40 40) u104 104),(R u88 Z1158 88)⟩,⟨Z1941,(R (R Z5376 u22 22) u86 86),Z1941,Z1941⟩,⟨Z2767,(R Z6192 u82 82),Z2767,Z2767⟩⟩,⟨⟨Z406,Z3716,(R Z7178 u82 82),Z406⟩,⟨Z1324,(R Z4917 u78 78),Z1324,Z1324⟩,⟨Z2189,Z5542,Z2189,Z2189⟩,⟨(R u113 Z2946 113),Z6442,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z3879,(R (R Z7355 u40 40) u104 104),(R (R Z612 u68 68) u92 92)⟩,⟨Z1500,Z5026,Z1500,Z1500⟩,⟨(R u106 Z2380 106),Z5778,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3163 127),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4272 u22 22) u86 86),Z7697,(R u15 Z768 15)⟩,⟨Z1789,(R Z5183 u78 78),Z1789,Z1789⟩,⟨(R u113 Z2569 113),(R Z6006 u68 68),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3267 63),(R (R Z6834 u68 68) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3272 63),(R Z6845 u68 68),(R u1 Z6 1)⟩,⟨(R u79 Z793 79),(R (R Z4277 u22 22) u86 86),Z7710,(R u79 Z793 79)⟩,⟨Z1800,(R (R Z5188 u78 78) u124 124),Z1800,Z1800⟩,⟨(R Z2593 u82 82),(R Z6018 u68 68),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u65 Z221 65),Z3525,Z7014,(R u65 Z221 65)⟩,⟨Z1171,Z4636,Z7817,Z1171⟩,⟨(R Z1948 u40 40),(R (R Z5381 u22 22) u86 86),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2778 u22 22),(R Z6202 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z426 1),Z3729,(R Z7193 u82 82),(R u1 Z426 1)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z4938 u22 22) u86 86),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2198,Z5548,Z2198,Z2198⟩,⟨(R u113 Z2956 113),Z6496,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z3884,(R (R Z7377 u40 40) u104 104),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨Z1507,Z5042,Z1507,Z1507⟩,⟨(R u106 Z2391 106),Z5785,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3177,(R (R Z6642 u40 40) u104 104),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3325,Z6891,(R u65 Z27 65)⟩,⟨Z917,(R (R Z4311 u22 22) u86 86),Z7733,Z917⟩,⟨Z1833,(R (R Z5326 u22 22) u86 86),Z1833,Z1833⟩,⟨(R u113 Z2635 113),Z6070,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z265,Z3594,(R Z7040 u82 82),Z265⟩,⟨Z1242,(R Z4724 u124 124),(R Z7845 u108 108),Z1242⟩,⟨Z1975,(R (R Z5407 u22 22) u86 86),Z1975,Z1975⟩,⟨(R u63 Z2808 63),Z6244,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z480,Z3762,(R Z7246 u82 82),Z480⟩,⟨Z1387,Z4958,Z1387,Z1387⟩,⟨Z2251,Z5600,Z2251,Z2251⟩,⟨(R u106 Z3008 106),(R (R Z6544 u40 40) u104 104),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z679,Z4072,(R (R Z7471 u40 40) u104 104),Z679⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R (R Z5076 u22 22) u78 78) u86 86),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R Z2478 u40 40),Z5834,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3209,Z6672,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3397,Z6960,(R u1 Z45 1)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),Z4456,(R (R Z7753 u40 40) u104 104),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92)⟩,⟨Z1886,(R (R Z5343 u22 22) u86 86),Z1886,Z1886⟩,⟨(R u84 Z2689 84),Z6120,(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u15 Z309 15),Z3639,Z7104,(R u15 Z309 15)⟩,⟨Z1283,(R (R Z4790 u22 22) u86 86),Z1283,Z1283⟩,⟨Z2099,Z5432,Z2099,Z2099⟩,⟨Z2859,(R (R Z6322 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z517 15),Z3814,(R Z7264 u82 82),(R u15 Z517 15)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z4982,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2319,Z5671,Z2319,Z2319⟩,⟨(R u127 Z3061 127),(R (R Z6575 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4114 u124 124),Z7597,(R u15 Z735 15)⟩,⟨(R Z1655 u92 92),(R Z5110 u78 78),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2525 113),Z5870,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3227,(R (R (R Z6724 u40 40) u68 68) u104 104),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3488,Z6993,(R Z139 u68 68)⟩,⟨(R Z1074 u86 86),Z4572,(R (R Z7780 u40 40) u104 104),(R Z1074 u86 86)⟩,⟨Z1919,(R (R Z5363 u22 22) u86 86),Z1919,Z1919⟩,⟨(R u113 Z2738 113),Z6154,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z353,Z3680,(R (R (R Z7153 u40 40) u104 104) u108 108),Z353⟩,⟨(R u28 Z1300 28),Z4878,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u106 Z2172 106),Z5522,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2906 u104 104),Z6420,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z562,Z3854,(R Z7290 u82 82),Z562⟩,⟨Z1480,Z5011,Z1480,Z1480⟩,⟨Z2363,Z5749,Z2363,Z2363⟩,⟨(R u63 Z3125 63),Z6616,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4254 u22 22) u86 86),(R Z7626 u108 108),(R u79 Z757 79)⟩,⟨(R u106 Z1749 106),(R Z5156 u78 78),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2542 49),(R Z5970 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3255 127),(R (R Z6761 u68 68) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3293 127),(R Z6855 u68 68),(R u1 Z11 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4290 u22 22) u86 86),(R (R Z7715 u40 40) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1813,(R (R Z5313 u22 22) u86 86),Z1813,Z1813⟩,⟨(R u49 Z2597 49),Z6030,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3543,(R (R Z7018 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4680,(R (R Z7822 u40 40) u104 104),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z1957,(R (R Z5386 u22 22) u86 86),Z1957,Z1957⟩,⟨Z2787,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z3739,(R Z7218 u82 82),(R u65 Z440 65)⟩,⟨(R u28 Z1343 28),(R (R Z4942 u22 22) u86 86),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2229,Z5556,Z2229,Z2229⟩,⟨Z2966,(R (R Z6506 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z622 15),Z3976,(R (R Z7382 u40 40) u104 104),(R u15 Z622 15)⟩,⟨Z1516,Z5047,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5802,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3185,(R (R Z6647 u40 40) u104 104),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,(R Z6896 u108 108),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),Z4357,Z7740,(R Z938 u20 20)⟩,⟨Z1847,(R (R Z5330 u22 22) u86 86),Z1847,Z1847⟩,⟨Z2658,(R (R Z6076 u40 40) u104 104),Z2658,Z2658⟩⟩,⟨⟨Z277,Z3602,(R Z7047 u82 82),Z277⟩,⟨Z1257,Z4737,Z7852,Z1257⟩,⟨Z1990,(R (R Z5412 u22 22) u86 86),Z1990,Z1990⟩,⟨(R u63 Z2820 63),(R (R Z6266 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z484 u42 42),Z3767,(R (R (R Z7250 u40 40) u82 82) u104 104),(R Z484 u42 42)⟩,⟨(R Z1392 u92 92),Z4968,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2261,(R Z5606 u124 124),Z2261,Z2261⟩,⟨(R Z3013 u124 124),(R Z6550 u108 108),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z684,Z4081,(R Z7583 u108 108),Z684⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5080 u22 22) u78 78) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2503 u108 108),Z5856,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3214,(R Z6684 u108 108),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3417,(R Z6966 u108 108),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1044 u22 22),Z4468,(R Z7761 u108 108),(R Z1044 u22 22)⟩,⟨Z1896,(R (R (R Z5350 u22 22) u86 86) u124 124),Z1896,Z1896⟩,⟨(R u49 Z2705 49),Z6132,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3647,(R (R Z7121 u40 40) u104 104),(R u15 Z318 15)⟩,⟨Z1288,(R (R Z4796 u22 22) u86 86),Z1288,Z1288⟩,⟨(R Z2108 u42 42),Z5463,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2881 u24 24),(R Z6330 u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z525 15),Z3826,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u15 Z525 15)⟩,⟨(R u28 (R Z1419 u20 20) 28),(R Z4989 u124 124),(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2343,(R Z5705 u124 124),Z2343,Z2343⟩,⟨(R u28 Z3075 28),(R Z6582 u108 108),(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4127 u22 22) u78 78) u86 86),Z7604,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5125 u78 78) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),(R Z5887 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3235 63),(R Z6735 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3495,Z6997,(R Z162 u20 20)⟩,⟨Z1142,(R Z4581 u124 124),(R Z7790 u108 108),Z1142⟩,⟨Z1924,(R (R Z5368 u22 22) u86 86),Z1924,Z1924⟩,⟨(R u113 Z2745 113),Z6166,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3686,(R (R Z7157 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨(R u28 Z1304 28),(R Z4907 u78 78),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u106 Z2182 106),Z5532,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u49 Z2921 49),Z6426,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u28 Z573 28),Z3863,(R (R Z7325 u40 40) u104 104),(R u28 Z573 28)⟩,⟨Z1491,Z5016,Z1491,Z1491⟩,⟨(R Z2370 u42 42),Z5756,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3137 63),Z6626,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4259 u22 22) u86 86),(R (R Z7690 u40 40) u104 104),(R u15 Z761 15)⟩,⟨(R u106 Z1756 106),(R Z5167 u78 78),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2546 49),(R Z5992 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),(R (R (R Z6786 u40 40) u68 68) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3300 127),(R (R (R Z6865 u40 40) u68 68) u104 104),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4300 u22 22) u86 86),(R Z7724 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1818,(R (R Z5317 u22 22) u86 86),Z1818,Z1818⟩,⟨(R u49 Z2610 49),Z6040,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3560,(R Z7022 u108 108),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4694,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z1967,(R (R Z5392 u22 22) u86 86),Z1967,Z1967⟩,⟨Z2796,(R (R Z6216 u82 82) u108 108),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z449 65),Z3746,(R (R Z7222 u82 82) u108 108),(R u65 Z449 65)⟩,⟨(R u28 Z1350 28),(R (R Z4947 u22 22) u86 86),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2237 u108 108),Z5576,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2987,Z6520,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z656 79),Z4036,(R Z7439 u108 108),(R u79 Z656 79)⟩,⟨Z1527,(R Z5052 u124 124),Z1527,Z1527⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5809 u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3196,(R (R Z6652 u40 40) u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3357,(R Z6908 u82 82),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),Z4384,Z7744,(R u84 Z948 84)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5335 u22 22) u86 86),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z2670 u20 20),Z6090,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R Z296 u86 86),Z3617,(R (R Z7061 u40 40) u104 104),(R Z296 u86 86)⟩,⟨Z1264,Z4748,Z1264,Z1264⟩,⟨Z2015,(R (R Z5416 u22 22) u86 86),Z2015,Z2015⟩,⟨(R u127 Z2837 127),Z6280,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u106 Z495 106),Z3793,(R Z7255 u82 82),(R u106 Z495 106)⟩,⟨(R u28 Z1398 28),Z4973,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2266 u42 42),(R Z5623 u124 124),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u63 Z3024 63),Z6558,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z691,Z4092,Z7588,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5085 u22 22) u78 78) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2510 49),(R Z5860 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3218,Z6698,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3452,Z6984,(R u1 Z91 1)⟩,⟨Z1049,Z4500,Z7767,Z1049⟩,⟨Z1901,(R (R Z5354 u22 22) u86 86),Z1901,Z1901⟩,⟨(R u49 Z2713 49),Z6140,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3661,Z7128,(R u79 Z334 79)⟩,⟨(R u28 Z1292 28),Z4822,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R u106 Z2115 106),(R Z5506 u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6346,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z543 79),Z3830,(R (R (R Z7276 u40 40) u82 82) u104 104),(R u79 Z543 79)⟩,⟨Z1456,Z5001,Z1456,Z1456⟩,⟨Z2348,(R Z5715 u124 124),Z2348,Z2348⟩,⟨(R u28 Z3084 28),Z6594,(R u28 Z3084 28),(R u28 Z3084 28)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4152 u78 78),(R (R Z7614 u40 40) u104 104),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5143 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2533 113),(R Z5934 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3247 63),(R (R Z6748 u68 68) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3501,Z7001,(R Z166 u20 20)⟩,⟨(R Z1153 u24 24),Z4592,(R (R Z7799 u40 40) u104 104),(R Z1153 u24 24)⟩,⟨Z1932,(R (R Z5372 u22 22) u86 86),Z1932,Z1932⟩,⟨Z2761,(R Z6182 u82 82),Z2761,Z2761⟩⟩,⟨⟨(R u88 Z382 88),Z3703,(R Z7166 u108 108),(R u88 Z382 88)⟩,⟨Z1308,(R Z4911 u78 78),Z1308,Z1308⟩,⟨(R (R u106 Z2186 106) u108 108),Z5539,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u49 Z2932 49),Z6434,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u28 Z581 28),Z3874,Z7349,(R u28 Z581 28)⟩,⟨Z1496,Z5023,Z1496,Z1496⟩,⟨Z2376,Z5774,Z2376,Z2376⟩,⟨(R u127 Z3153 127),(R (R Z6632 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4266 u22 22) u86 86),Z7694,(R u15 Z765 15)⟩,⟨Z1783,(R Z5179 u78 78),Z1783,Z1783⟩,⟨(R u49 Z2550 49),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3264,(R Z6815 u68 68),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,(R (R Z6875 u68 68) u108 108),(R u65 Z23 65)⟩,⟨(R (R Z886 u20 20) u22 22),(R (R (R Z4307 u22 22) u86 86) u124 124),Z7728,(R (R Z886 u20 20) u22 22)⟩,⟨Z1826,(R (R Z5322 u22 22) u86 86),Z1826,Z1826⟩,⟨(R u113 Z2624 113),Z6062,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z256,Z3586,(R Z7029 u108 108),Z256⟩,⟨Z1235,(R Z4714 u124 124),(R (R Z7830 u40 40) u104 104),Z1235⟩,⟨(R Z1971 u104 104),(R (R Z5396 u22 22) u86 86),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2803 u86 86),(R Z6226 u82 82),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z459,Z3758,(R (R (R Z7241 u40 40) u82 82) u104 104),Z459⟩,⟨Z1357,(R (R Z4951 u22 22) u86 86),Z1357,Z1357⟩,⟨Z2247,Z5587,Z2247,Z2247⟩,⟨(R Z2991 u42 42),Z6540,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4058 u22 22) u86 86),(R (R Z7461 u40 40) u104 104),(R u79 Z660 79)⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z5056 u124 124),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2466,(R Z5814 u124 124),Z2466,Z2466⟩,⟨Z3200,Z6662,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3378,(R (R Z6912 u82 82) u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),Z4428,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u84 Z952 84)⟩,⟨Z1873,(R (R Z5339 u22 22) u86 86),Z1873,Z1873⟩,⟨Z2679,(R Z6102 u82 82),Z2679,Z2679⟩⟩,⟨⟨Z300,Z3632,Z7098,Z300⟩,⟨Z1273,(R (R Z4786 u22 22) u86 86),Z1273,Z1273⟩,⟨(R Z2027 u104 104),Z5420,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),Z6312,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u106 Z505 106),Z3800,(R Z7259 u82 82),(R u106 Z505 106)⟩,⟨(R u28 Z1406 28),(R Z4977 u124 124),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2304,(R Z5650 u124 124),Z2304,Z2304⟩,⟨(R u63 Z3036 63),Z6568,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z695,Z4106,(R Z7592 u108 108),Z695⟩,⟨(R Z1630 u24 24),(R Z5102 u78 78),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2518 49),Z5865,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3223,(R Z6713 u68 68),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3462,Z6989,(R u65 Z127 65)⟩,⟨Z1069,Z4554,(R (R Z7776 u40 40) u104 104),Z1069⟩,⟨Z1911,(R (R Z5359 u22 22) u86 86),Z1911,Z1911⟩,⟨(R u113 Z2727 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3668,Z7137,(R u79 Z343 79)⟩,⟨Z1296,(R Z4857 u124 124),Z1296,Z1296⟩,⟨(R u106 Z2168 106),Z5517,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2896,Z6412,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z551 79),Z3843,(R (R Z7284 u82 82) u108 108),(R u79 Z551 79)⟩,⟨Z1470,Z5006,Z1470,Z1470⟩,⟨Z2356,(R Z5741 u124 124),Z2356,Z2356⟩,⟨(R u28 Z3089 28),(R (R Z6603 u40 40) u104 104),(R u28 Z3089 28),(R u28 Z3089 28)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4174 u78 78),Z7622,(R u79 Z751 79)⟩,⟨(R Z1734 u42 42),(R Z5151 u78 78),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2537 113),(R Z5960 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3251 127),(R (R Z6755 u68 68) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3517,(R (R Z7009 u40 40) u104 104),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),Z4612,Z7806,(R u88 Z1159 88)⟩,⟨Z1942,(R (R Z5377 u22 22) u86 86),Z1942,Z1942⟩,⟨Z2774,(R Z6194 u82 82),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z408 1),Z3719,(R Z7179 u82 82),(R u1 Z408 1)⟩,⟨Z1333,(R Z4918 u78 78),Z1333,Z1333⟩,⟨Z2191,Z5543,Z2191,Z2191⟩,⟨(R u113 Z2947 113),Z6444,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z3880,Z7360,(R (R Z613 u68 68) u108 108)⟩,⟨Z1501,(R Z5027 u124 124),Z1501,Z1501⟩,⟨Z2382,Z5779,Z2382,Z2382⟩,⟨(R u127 Z3164 127),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z4273 u22 22) u86 86),(R (R Z7698 u40 40) u104 104),(R u79 Z789 79)⟩,⟨Z1796,(R Z5184 u78 78),Z1796,Z1796⟩,⟨(R u113 Z2570 113),(R Z6008 u68 68),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3268 63),(R Z6835 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37721 ok37721)
