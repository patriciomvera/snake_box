import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s33780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260715) (lf 108858631045156) (lf 57349)) (node (lf 1319063) (lf 10200875032) (lf 1319063) (lf 1319063)) (node (lf 1564855) (lf 16912449608) (lf 1564855) (lf 1564855)) (node (lf 16040943819) (lf 122609103339594) (lf 16040943819) (lf 16040943819))) (node (node (lf 79174032212100) (lf 3391835) (lf 828760191998033970) (lf 79174032212100)) (node (lf 57728185999369) (lf 98966515908636) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315497035) (lf 1062924286098661384) (lf 7315497035) (lf 7315497035)) (node (lf 16309182643) (lf 8707529810309797806088) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422724115) (lf 810737552788455440) (lf 120953259130940) (lf 3422724115)) (node (lf 8929043885775664726162) (lf 119852807815208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728661) (lf 105015306240036) (lf 1728661) (lf 1728661)) (node (lf 140754200477880) (lf 666609713080860684) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 84122774184073) (lf 1335368) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542185) (lf 105565330604086) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827023) (lf 1004411580500721714) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 801722101559345172) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1335431) (lf 3473719) (lf 8117333095634495160358) (lf 1335431)) (node (lf 4362346525) (lf 9297978751853001097240) (lf 4362346525) (lf 4362346525)) (node (lf 1876101) (lf 131955220676686) (lf 1876101) (lf 1876101)) (node (lf 139104127639757) (lf 1062972121699680338) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13624500363) (lf 3178857) (lf 1098976173398753330) (lf 13624500363)) (node (lf 129205167022219) (lf 9150449837458353291292) (lf 129205167022219) (lf 129205167022219)) (node (lf 14832738445) (lf 1004411577950584844) (lf 14832738445) (lf 14832738445)) (node (lf 16443662517) (lf 6567788562548890320904) (lf 16443662517) (lf 16443662517))) (node (node (lf 29139004497941) (lf 89620666974236) (lf 1098999263142838360) (lf 29139004497941)) (node (lf 64325524332597) (lf 16912449576) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553853078) (lf 14965997604) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 747674507984289804) (lf 2072701) (lf 2072701))) (node (node (lf 3959644179) (lf 1117024659922944112) (lf 3959644179) (lf 3959644179)) (node (lf 106115288703129) (lf 9150449853951027707962) (lf 106115288703129) (lf 106115288703129)) (node (lf 1990887) (lf 1004413779926663224) (lf 1990887) (lf 1990887)) (node (lf 3219847) (lf 990873288056471572) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1220741) (lf 3547567) (lf 8707691956389057855526) (lf 1220741)) (node (lf 1368227) (lf 112160387203096) (lf 1368227) (lf 1368227)) (node (lf 1035945575865442438) (lf 105014501302310) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 7449927727) (lf 120953259155548) (lf 7449927727) (lf 7449927727))) (node (node (lf 112710479126669) (lf 3539313) (lf 8117477220718175928376) (lf 112710479126669)) (node (lf 11745452175) (lf 136349911810076) (lf 11745452175) (lf 11745452175)) (node (lf 7583948873) (lf 1098983321835044876) (lf 7583948873) (lf 7583948873)) (node (lf 8121147447) (lf 8707664918298619166728) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876933) (lf 1335336) (lf 10268876933) (lf 10268876933)) (node (lf 1098979476296319124) (lf 6863008549512073887796) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003407855819) (lf 860288695038050342) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664527069) (lf 76971720015884) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51129237020685) (lf 9297969740255699828752) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665770) (lf 1135012667535720512) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892455) (lf 120952655151164) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 828753594659684388) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3293521) (lf 8707854085975643488294) (lf 1122313)) (node (lf 100617059360903) (lf 927827290380107804) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291179273090748661770) (lf 891787499385962504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194349) (lf 630578717038575624) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892706443) (lf 3219847) (lf 108857557303356) (lf 13892706443)) (node (lf 32439150206995) (lf 12214255656) (lf 32439150206995) (lf 32439150206995)) (node (lf 12470512453668972421186) (lf 105013293285396) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528306077785) (lf 74773770502152) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159251) (lf 1080963977066709046) (lf 12282159251) (lf 12282159251)) (node (lf 7010591510958326464662) (lf 963869282075738164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353243) (lf 1062954526560845862) (lf 16980353243) (lf 16980353243)) (node (lf 115457138689183988937637950) (lf 81369766330388) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 720662262378037388) (lf 131951059927056) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 68723570860061) (lf 13690830920) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642281) (lf 122608834904134) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522845) (lf 101159096746020) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548869) (lf 3440943) (lf 120952453791780) (lf 548869)) (node (lf 1269911) (lf 6715425574329711493144) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705601592) (lf 8855365009061525962828) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15772246187) (lf 1098989372571549770) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3178845) (lf 9002839868166017318962) (lf 1138699)) (node (lf 1400875) (lf 100066027552796) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 860268902083624972) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867061) (lf 801715503818375176) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570453523) (lf 963859940119330832) (lf 134148204068924) (lf 5570453523)) (node (lf 33538930286643) (lf 138546787188776) (lf 33538930286643) (lf 33538930286643)) (node (lf 16443482261) (lf 12818284580) (lf 16443482261) (lf 16443482261)) (node (lf 8389615675) (lf 666609716570521612) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349909) (lf 1135019264605519939) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279119913) (lf 12214403126) (lf 66524279119913) (lf 66524279119913)) (node (lf 876647) (lf 105015306551346) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 828743699323617300) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 729663413244969092) (lf 3391803) (lf 801731997163995174) (lf 729663413244969092)) (node (lf 10805813401) (lf 7527136356769936703512) (lf 10805813401) (lf 10805813401)) (node (lf 56630687948871) (lf 119861129461846) (lf 56630687948871) (lf 56630687948871)) (node (lf 139104396091597) (lf 120952655151192) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9887580933094851559428) (lf 3309929) (lf 945857082320977976) (lf 9887580933094851559428)) (node (lf 15906201741) (lf 981870486714122268) (lf 15906201741) (lf 15906201741)) (node (lf 5302214727) (lf 945832893937762316) (lf 5302214727) (lf 5302214727)) (node (lf 16712114405) (lf 8117315064743311228936) (lf 16712114405) (lf 16712114405))) (node (node (lf 10182836929063844724740) (lf 864776894858919964) (lf 1062970465587101788) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 837765193034842158) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426882073) (lf 12818645028) (lf 66526426882073) (lf 66526426882073)) (node (lf 68727329235005) (lf 747674510937079820) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361547) (lf 83572547584016) (lf 10537361547) (lf 10537361547)) (node (lf 864792845495992472) (lf 112162668904506) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1990819) (lf 1004423675531460664) (lf 1990819) (lf 1990819)) (node (lf 3293443) (lf 9002902902068126203924) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4765048839) (lf 3260743) (lf 91265371176998) (lf 4765048839)) (node (lf 55528894308389) (lf 9298086838244058185752) (lf 55528894308389) (lf 55528894308389)) (node (lf 57730333745223) (lf 860268901815189512) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175194319) (lf 1098999263142862940) (lf 16175194319) (lf 16175194319))) (node (node (lf 13758603405) (lf 3277173) (lf 945857082723811384) (lf 13758603405)) (node (lf 96218744414351) (lf 9298275991627431346204) (lf 96218744414351) (lf 96218744414351)) (node (lf 5167980561) (lf 122605478903828) (lf 5167980561) (lf 5167980561)) (node (lf 16712130803) (lf 7453313342881852227592) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147990677) (lf 11678277678) (lf 12147990677) (lf 12147990677)) (node (lf 1499191) (lf 9150404814656219037748) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1004411579695415334) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1153060609606910172) (lf 909804096448970764) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127537679366701088780) (lf 864770298124697616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260109979) (lf 9298077853035035983936) (lf 138001260109979) (lf 138001260109979)) (node (lf 7047274535) (lf 14966128700) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 990883183660941348) (lf 3490065) (lf 3490065)))) (node (node (node (lf 22541666230281) (lf 3227987) (lf 9003074048749571244070) (lf 22541666230281)) (node (lf 1035923583015338118) (lf 1116978477548240924) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509478091) (lf 945860934235734024) (lf 129206509478091) (lf 129206509478091)) (node (lf 7852679251) (lf 630578720528236552) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 1098987168514752572) (lf 7600842263877932630150)) (node (lf 92487031319406406334308386) (lf 12482723880) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102158438020456222074355730) (lf 1004423673115541524) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66527500640313) (lf 8117459179931387346952) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14429905047) (lf 12483584058) (lf 14429905047) (lf 14429905047)) (node (lf 9076653868811560468630) (lf 1135006070465953844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 1099000915765919782) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105567) (lf 6567788569145960087572) (lf 2105567) (lf 2105567))) (node (node (lf 990878240020267148) (lf 6862891440528599253016) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723570810909) (lf 963883575726948424) (lf 68723570810909) (lf 68723570810909)) (node (lf 108807751488355205487820840) (lf 1098987168514957382) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522847) (lf 990893079265738788) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 155659) (lf 3162419) (lf 120953259130916) (lf 155659)) (node (lf 1237135) (lf 98966247473176) (lf 1237135) (lf 1237135)) (node (lf 12953526433) (lf 136353133035596) (lf 12953526433) (lf 12953526433)) (node (lf 110016824881924623630630988) (lf 115455096979538) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9597722763) (lf 3293533) (lf 1098976173398392882) (lf 9597722763)) (node (lf 10994736881380318601250) (lf 8855274910680699322396) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 59929625468941) (lf 76972189581324) (lf 59929625468941) (lf 59929625468941)) (node (lf 13724918087124272316468) (lf 909801896485879816) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161191059) (lf 1116982327450206224) (lf 990900776652734534) (lf 14161191059)) (node (lf 33538661834789) (lf 963883575726948392) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426915254355) (lf 122608834625572) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980599003) (lf 747674506507878412) (lf 16980599003) (lf 16980599003))) (node (node (lf 720660063086346376) (lf 14362632278) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 66524816023577) (lf 117659958689846) (lf 66524816023577) (lf 66524816023577)) (node (lf 942187) (lf 122607492726834) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 8117396136133673811988) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1409392645) (lf 3326269) (lf 8707664934791293583398) (lf 1409392645)) (node (lf 12953329817) (lf 918817891968155672) (lf 12953329817) (lf 12953329817)) (node (lf 98531217821732469624815622) (lf 138552827412566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980484325) (lf 14966128728) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887797112474236461060) (lf 3244397) (lf 1062950674377441336) (lf 9887797112474236461060)) (node (lf 25841409253391) (lf 1134992876326420508) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998051014) (lf 122604942458892) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104664461493) (lf 6789167505832317108232) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516071190675) (lf 1134996726765027356) (lf 99516071190675) (lf 99516071190675)) (node (lf 93091568025198314593337380) (lf 11677532206) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1794139) (lf 134153237332004) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 828739301277106188) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111123) (lf 810727101253877776) (lf 14698111123) (lf 14698111123)) (node (lf 1116998273120780440) (lf 131953878499386) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 7852597349) (lf 1099000916973879352) (lf 7852597349) (lf 7852597349)) (node (lf 3457287) (lf 81370840498196) (lf 3457287) (lf 3457287)))) (node (node (node (lf 11208302727) (lf 3244363) (lf 1098969576328626214) (lf 11208302727)) (node (lf 88255274414891845003001860) (lf 136349643374616) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286921) (lf 122604673597448) (lf 5973286921) (lf 5973286921)) (node (lf 16040911055) (lf 129757338239080) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154239499) (lf 3375481) (lf 1062950674377670712) (lf 3154239499)) (node (lf 1433745) (lf 864790088797028392) (lf 1433745) (lf 1433745)) (node (lf 1513252360850833424) (lf 1004400583371014164) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 16577880279) (lf 828737105206640648) (lf 16577880279) (lf 16577880279))) (node (node (lf 5838675991) (lf 918833290969448500) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 102266661453876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398229021) (lf 1004418176765280294) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056887) (lf 1062926485121859596) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736230924) (lf 9664266256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126004372998078618) (lf 119859653066816) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911015) (lf 945864779774967878) (lf 16040911015) (lf 16040911015)) (node (lf 3277077) (lf 93462515236900) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760533807327459983364) (lf 3359063) (lf 7453313361573549899818) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 783712101901647900) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 122604674023432) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 6124985639985762959368) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956877) (lf 3441023) (lf 1062960569982206012) (lf 9731956877)) (node (lf 100617462112403) (lf 927847081589604392) (lf 100617462112403) (lf 100617462112403)) (node (lf 16309248211) (lf 1062930883168428052) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445145505848) (lf 9002920909869565952008) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 48929945329673) (lf 927847087293972544) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813337) (lf 117659824472116) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053652125) (lf 1004423674591936554) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056415) (lf 8117315071340380995604) (lf 2056415) (lf 2056415))) (node (node (lf 778273) (lf 9297861658262689251352) (lf 778273) (lf 778273)) (node (lf 11658900736126696718364) (lf 981902372551442504) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 108807751488355205353373736) (lf 1004418179181199434) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3260709) (lf 108856349261860) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 1099008059235991588) (lf 1204357)) (node (lf 1826959) (lf 819738699897421848) (lf 1826959) (lf 1826959)) (node (lf 614467) (lf 8043744299713359953998) (lf 614467) (lf 614467)) (node (lf 13429788191944845590604) (lf 115461539561554) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 11476787339) (lf 3195235) (lf 97863514914866) (lf 11476787339)) (node (lf 11745452171) (lf 7527136358968959959068) (lf 11745452171) (lf 11745452171)) (node (lf 130306960629963) (lf 765688908842614796) (lf 130306960629963) (lf 130306960629963)) (node (lf 16712114419) (lf 74773770305544) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161240211) (lf 918823944382414872) (lf 990902975675990090) (lf 14161240211)) (node (lf 64324987412517) (lf 1117010363385823272) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116066455) (lf 115455096930340) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846250203) (lf 76972793561100) (lf 16846250203) (lf 16846250203))) (node (node (lf 828750302635262088) (lf 1080983768276009050) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136901614297269) (lf 864793387868880954) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925349) (lf 1098976173398679602) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 891794094777925652) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 7453313359374526644262) (lf 10000343173)) (node (lf 303139) (lf 1080947480969412632) (lf 303139) (lf 303139)) (node (lf 126458200178887) (lf 136355548954736) (lf 126458200178887) (lf 126458200178887)) (node (lf 1957999) (lf 134153237332056) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093899) (lf 3285391) (lf 8117459206319666413624) (lf 112710479093899)) (node (lf 11142328850567594852366) (lf 113260167282716) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092016033906830) (lf 76972794044428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 801715504489578504) (lf 2023543) (lf 2023543))) (node (node (lf 86321931657349) (lf 105564055535656) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702322573461) (lf 119858445107246) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825607806998102042) (lf 1004396186532397094) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067245805) (lf 828739304229896204) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618171440365453450) (lf 1080943082922639376) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 67624059232307) (lf 9298276008120105762874) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852564517) (lf 12818513980) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 1098959680724336660) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3178833) (lf 909818391173873702) (lf 11208417415)) (node (lf 30239724199943) (lf 810733698323644444) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 860285394489851912) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 1099008064269221996) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 3473785) (lf 9003002001051137835064) (lf 9731956871)) (node (lf 1974417) (lf 1080962874132037672) (lf 1974417) (lf 1974417)) (node (lf 1728595) (lf 909808494965243924) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 909801896486076424) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893331) (lf 1135006070465912884) (lf 10268893331) (lf 10268893331)) (node (lf 135802102669491) (lf 105565196386356) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567303803656044572) (lf 1004423674323501094) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 1007711) (lf 747678904554389524) (lf 1007711) (lf 1007711))) (node (node (lf 88521223348365) (lf 113259361976336) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738222026781) (lf 9298239982621621616704) (lf 35738222026781) (lf 35738222026781)) (node (lf 1108016365720617126) (lf 990900776048754758) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424537) (lf 97862440861732) (lf 3424537) (lf 3424537)))) (node (node (node (lf 84122371432583) (lf 3227993) (lf 93465468174378) (lf 84122371432583)) (node (lf 57727112241161) (lf 6862999529118679597084) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053962173263995018) (lf 105012488110088) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16577880275) (lf 7453151213295266594824) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715081) (lf 1335363) (lf 120952453791804) (lf 10805715081)) (node (lf 102816619585683) (lf 1135012667535654952) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970954113170) (lf 1099000914557960212) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140754200477940) (lf 990866691792273416) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 84628054252200188107210772) (lf 1080969474624847936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524816023607) (lf 136351522422836) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 1062942977796333610) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 6789167512429386874900) (lf 2023615) (lf 2023615))) (node (node (lf 188431) (lf 83567715876888) (lf 188431) (lf 188431)) (node (lf 516151) (lf 14630469704) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 990902975072010314) (lf 7181262891) (lf 7181262891)) (node (lf 3424553) (lf 6979813412) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 90117) (lf 3309867) (lf 111057654333476) (lf 90117)) (node (lf 1319055) (lf 1080947480969150488) (lf 1319055) (lf 1319055)) (node (lf 1564847) (lf 1135039055815114824) (lf 1564847) (lf 1564847)) (node (lf 16040943787) (lf 1062960575552520266) (lf 16040943787) (lf 16040943787))) (node (node (lf 83572078723204) (lf 3473755) (lf 828760193877082162) (lf 83572078723204)) (node (lf 10920940896786378440740) (lf 9297969746852769595420) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 5167996941) (lf 1098983321566609416) (lf 5167996941) (lf 5167996941)) (node (lf 9224480056519836713138) (lf 9002677715489687502856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570207763) (lf 819744752043212816) (lf 1062970465587003452) (lf 5570207763)) (node (lf 8929061900174174208146) (lf 589864) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443400341) (lf 122607492284452) (lf 16443400341) (lf 16443400341)) (node (lf 140754200461496) (lf 6124985642184786214924) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 101715094462613) (lf 13691543628) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 9150449851752004452406) (lf 35737953542169) (lf 35737953542169)) (node (lf 843877) (lf 1004413779524010034) (lf 843877) (lf 843877)) (node (lf 8658067577) (lf 801722103438393364) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1204363) (lf 3506487) (lf 765703203097755686) (lf 1204363)) (node (lf 2214797329) (lf 7084387477402337886232) (lf 2214797329) (lf 2214797329)) (node (lf 15302492292) (lf 136353267253326) (lf 15302492292) (lf 15302492292)) (node (lf 16980484331) (lf 1098993765584724050) (lf 16980484331) (lf 16980484331))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 9003074055346641010738) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 9298023790048298139676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906480269) (lf 909832137485139980) (lf 15906480269) (lf 15906480269)) (node (lf 139104933028069) (lf 6789149491433807593480) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 83417800140907063963435012) (lf 819744752848519196) (lf 129749620686936) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 1135043453861691432) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 120959097602084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926889492541) (lf 7453232280287582666764) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3959644171) (lf 684626310882066448) (lf 3959644171) (lf 3959644171)) (node (lf 136902151184565) (lf 9298023806540972556346) (lf 136902151184565) (lf 136902151184565)) (node (lf 1892515) (lf 1004418177973239864) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 81370840268820) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3162439) (lf 9002839861568947552294) (lf 1105927)) (node (lf 1400995) (lf 9150503878454858579992) (lf 1400995) (lf 1400995)) (node (lf 5973286983) (lf 860264503768612872) (lf 5973286983) (lf 5973286983)) (node (lf 7449731119) (lf 122610311299164) (lf 7449731119) (lf 7449731119))) (node (node (lf 13758505101) (lf 3539315) (lf 909828286778523704) (lf 13758505101)) (node (lf 16040452267) (lf 138548935098396) (lf 16040452267) (lf 16040452267)) (node (lf 5302198289) (lf 1098955282677751820) (lf 5302198289) (lf 5302198289)) (node (lf 7986896951) (lf 9002812823478508863496) (lf 7986896951) (lf 7986896951))) (node (node (lf 12147957909) (lf 131952334995496) (lf 12147957909) (lf 12147957909)) (node (lf 1098979476296319124) (lf 7084369478396991160372) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029675210) (lf 1004403883113906214) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345131228) (lf 990868890009960460) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 51131384569877) (lf 819734301850910736) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 112163071557696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449944167) (lf 122610311200828) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 91263491948580) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541129293831) (lf 3342673) (lf 9003001991155533185062) (lf 22541129293831)) (node (lf 127005875364007) (lf 963856087935942684) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233316286277107722) (lf 1004411577682149384) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 17248952557) (lf 6124949611188743929864) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745222791) (lf 3375485) (lf 990900775847247932) (lf 11745222791)) (node (lf 63225878454323) (lf 1116992771199516712) (lf 63225878454323) (lf 63225878454323)) (node (lf 12470404365078690807826) (lf 81370236518420) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077753) (lf 1062924286098374664) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14429642899) (lf 1116992774085738550) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651925158) (lf 981883680853655604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 1062940778773078054) (lf 14832853149) (lf 14832853149)) (node (lf 2105595) (lf 81370840072212) (lf 2105595) (lf 2105595))) (node (node (lf 8117288054694580748428) (lf 136349106503696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977629) (lf 1080976068271767624) (lf 35738221977629) (lf 35738221977629)) (node (lf 62129453998121) (lf 1062958370959122502) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359007) (lf 891813885987192868) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 90119) (lf 3457327) (lf 6980042788) (lf 90119)) (node (lf 1269903) (lf 7084360455804573614104) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 117661435084876) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9224444023324234301610) (lf 1098989367538212938) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3195229) (lf 97862440943666) (lf 2885787659)) (node (lf 32438747488267) (lf 7084387479601361141788) (lf 32438747488267) (lf 32438747488267)) (node (lf 7315628109) (lf 666609717040283660) (lf 7315628109) (lf 7315628109)) (node (lf 13724936103172250681444) (lf 828737101985251336) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10134659219) (lf 981874338628845584) (lf 1099008059235991612) (lf 10134659219)) (node (lf 31339638579237) (lf 13690830888) (lf 31339638579237) (lf 31339638579237)) (node (lf 2007189) (lf 6375833636) (lf 2007189) (lf 2007189)) (node (lf 8255135803) (lf 8117234002149041668108) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094446217) (lf 13825761358) (lf 101715094446217) (lf 101715094446217)) (node (lf 66524279119897) (lf 1116992771199664182) (lf 66524279119897) (lf 66524279119897)) (node (lf 942183) (lf 122607492595762) (lf 942183) (lf 942183)) (node (lf 8658034753) (lf 7305739396888977145876) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 872488965) (lf 3440955) (lf 7453286337776762372134) (lf 872488965)) (node (lf 10805813393) (lf 105563317338136) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821735768226848834) (lf 9150566962934502342742) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16980517101) (lf 122610311200856) (lf 16980517101) (lf 16980517101))) (node (node (lf 81000833945388945089052676) (lf 3342697) (lf 101160975827000) (lf 81000833945388945089052676)) (node (lf 1941645) (lf 10469572636) (lf 1941645) (lf 1941645)) (node (lf 131405532717255) (lf 1004418175020449804) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641205941) (lf 747672311913824264) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10182836931262867980292) (lf 89620667236380) (lf 1098999263142936668) (lf 10182836931262867980292)) (node (lf 64325524299813) (lf 102266258800686) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526426767385) (lf 6980100132) (lf 66526426767385) (lf 66526426767385)) (node (lf 68726792364093) (lf 765688906493804556) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550643867) (lf 6862891436130552741904) (lf 12550643867) (lf 12550643867)) (node (lf 1116998273120780468) (lf 117660227125306) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1089999768121016482) (lf 105015709335608) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3318163) (lf 909808495569223700) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79187223900077411688054791) (lf 3424585) (lf 990883183661121574) (lf 79187223900077411688054791)) (node (lf 10773132748219717271556) (lf 117657945423896) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 48933166964745) (lf 666607518017028104) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194287) (lf 1099000919389798492) (lf 16175194287) (lf 16175194287))) (node (node (lf 7526974222789667537028) (lf 3309941) (lf 8707809059874974351416) (lf 7526974222789667537028)) (node (lf 131403384971431) (lf 864786790262095912) (lf 131403384971431) (lf 131403384971431)) (node (lf 7583932433) (lf 860278798225293332) (lf 7583932433) (lf 7583932433)) (node (lf 16712130791) (lf 7748461248061741924360) (lf 16712130791) (lf 16712130791))) (node (node (lf 6641530511650192507012) (lf 819754099167117364) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772796967) (lf 9297978767246163886132) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 909832139229970470) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703836) (lf 945832894541742092) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663781805736280084) (lf 105562780467216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 113262583201856) (lf 138001260044443) (lf 138001260044443)) (node (lf 6912794663) (lf 129749620613180) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 91266444738596) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 801734196187250730) (lf 40133852274697)) (node (lf 1035927981061849222) (lf 1134992876326158364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813212455051) (lf 945830694914506760) (lf 113813212455051) (lf 113813212455051)) (node (lf 7852679219) (lf 8117197971152999383048) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 3539325) (lf 111056580591676) (lf 1187857)) (node (lf 92487031301390908245950482) (lf 1135009369000722472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14698602707) (lf 105013293416468) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955258445950943288) (lf 7748542312855034740744) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7896026202252887867526) (lf 1080966176089964602) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 112162266251316) (lf 1515577) (lf 1515577)) (node (lf 16980353229) (lf 1004411579963850794) (lf 16980353229) (lf 16980353229)) (node (lf 2105535) (lf 6789149498030877360148) (lf 2105535) (lf 2105535))) (node (node (lf 990879889489035404) (lf 7084252369413516525592) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 11658630518499585720348) (lf 981897974504865864) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 108807456308923179341512744) (lf 1099000917913403462) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3178789) (lf 101162049536036) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 1098999263142838308) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 9150395792063801491480) (lf 1564823) (lf 1564823)) (node (lf 17248559289) (lf 138552156323916) (lf 17248559289) (lf 17248559289)) (node (lf 13429788193594314408036) (lf 122609640079442) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10403029131) (lf 3318163) (lf 9002902918560800620594) (lf 10403029131)) (node (lf 10994736874783047434250) (lf 9150422815860589019164) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14832738507) (lf 122604942032908) (lf 14832738507) (lf 14832738507)) (node (lf 13724936101522781798452) (lf 945830694041714696) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12013723795) (lf 89620398538776) (lf 945866979402203210) (lf 12013723795)) (node (lf 33538661834773) (lf 13825065000) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038939215052822) (lf 111057050353700) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980598971) (lf 828739301008506892) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302635278484) (lf 14362001475) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 66524279021593) (lf 119858981978166) (lf 66524279021593) (lf 66524279021593)) (node (lf 942115) (lf 1062947375842844722) (lf 942115) (lf 942115)) (node (lf 17249050817) (lf 828743702276407316) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2483134469) (lf 3350935) (lf 9002812839971183280166) (lf 2483134469)) (node (lf 12953329809) (lf 963853888912949272) (lf 12953329809) (lf 12953329809)) (node (lf 127008023109831) (lf 131956025983066) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676941) (lf 129755190755416) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731940491) (lf 3260781) (lf 1098979471933276216) (lf 9731940491)) (node (lf 61026049810471) (lf 112160655638556) (lf 61026049810471) (lf 61026049810471)) (node (lf 999912930287337614) (lf 990868890211549196) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980549813) (lf 765686707470549000) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268876947) (lf 98966985670696) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593337364) (lf 1116988373153153070) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 134148203995172) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 7453313345080875483148) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550627467) (lf 79169669365776) (lf 12550627467) (lf 12550627467)) (node (lf 1116998273120764056) (lf 136351925076026) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 7047258149) (lf 122608834625596) (lf 7047258149) (lf 7047258149)) (node (lf 3178761) (lf 1098959680724205588) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3260747) (lf 891803991590617126) (lf 13355786375)) (node (lf 10773348927598900822020) (lf 138548666662936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047028745) (lf 860278797419986952) (lf 7047028745) (lf 7047028745)) (node (lf 16040911023) (lf 134153237332072) (lf 16040911023) (lf 16040911023))) (node (node (lf 3154239495) (lf 3408249) (lf 1098979471933505592) (lf 3154239495)) (node (lf 1974447) (lf 98960878764072) (lf 1974447) (lf 1974447)) (node (lf 12396716463577138528272) (lf 122605479100436) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16577880247) (lf 8707691939896383438856) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691175955) (lf 918833285130903604) (lf 3691175955) (lf 3691175955)) (node (lf 93696104730989123407757334) (lf 9297996781644673400884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 105014501244966) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 1098955282677694476) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 1116971880478736400) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998013082) (lf 131954281152576) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16577781959) (lf 1004418178912763974) (lf 16577781959) (lf 16577781959)) (node (lf 3293461) (lf 93465468026916) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605864921497911300) (lf 3539287) (lf 828755795830571050) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 7895990175650529263644) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398221003) (lf 990896930509520904) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16846332147) (lf 6567707497755597504520) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956873) (lf 3473791) (lf 115454627168316) (lf 9731956873)) (node (lf 133602945179827) (lf 12885426216) (lf 133602945179827) (lf 133602945179827)) (node (lf 14698569875) (lf 1062972117538930708) (lf 14698569875) (lf 14698569875)) (node (lf 113643749955257345633878072) (lf 990866690986934280) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 48932092846101) (lf 981890282822516800) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279136309) (lf 9298122882434240004148) (lf 66524279136309) (lf 66524279136309)) (node (lf 1135028616763637916) (lf 105014769811498) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056383) (lf 747678908983590932) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 810731499300388888) (lf 221207) (lf 221207)) (node (lf 1564735) (lf 14362001480) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 111063492919370) (lf 1925227) (lf 1925227)) (node (lf 3309861) (lf 115454224334884) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 6567806593440074252326) (lf 1335429)) (node (lf 8191210140627507527822) (lf 7527091320773662916632) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 680003) (lf 117661569302606) (lf 680003) (lf 680003)) (node (lf 13429788193594314358860) (lf 115455701016658) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13624270987) (lf 3309923) (lf 1098976173398622258) (lf 13624270987)) (node (lf 15772016811) (lf 7600923335263932383260) (lf 15772016811) (lf 15772016811)) (node (lf 121509793849485) (lf 860285394758287372) (lf 121509793849485) (lf 121509793849485)) (node (lf 136905641320629) (lf 1062924286098178056) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161436819) (lf 10939990040) (lf 1098989367538286666) (lf 14161436819)) (node (lf 64324987412501) (lf 14630469672) (lf 64324987412501) (lf 64324987412501)) (node (lf 1108007568553951430) (lf 122609640030244) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250171) (lf 6272640659568023879692) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 16107462768) (lf 1269787) (lf 1269787)) (node (lf 106115288719513) (lf 7600923351756606799930) (lf 106115288719513) (lf 106115288719513)) (node (lf 1990885) (lf 1099000916571226162) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281792) (lf 909808493555843092) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1122437) (lf 3473729) (lf 828753596807315494) (lf 1122437)) (node (lf 319523) (lf 1116976278525247512) (lf 319523) (lf 319523)) (node (lf 117661570228358) (lf 138554572243056) (lf 117661570228358) (lf 117661570228358)) (node (lf 7584211023) (lf 134148203995224) (lf 7584211023) (lf 7584211023))) (node (node (lf 13758472331) (lf 3408241) (lf 891813888269008952) (lf 13758472331)) (node (lf 11142328850567594819598) (lf 117658213859356) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302231113) (lf 122604942589964) (lf 5302231113) (lf 5302231113)) (node (lf 8121147507) (lf 7453286321284087955464) (lf 8121147507) (lf 8121147507))) (node (node (lf 99516339658901) (lf 112161125400616) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025301) (lf 131953073193006) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510733439179) (lf 860285396503117862) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 8707691942095406694412) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1286173) (lf 95667175669776) (lf 1286173) (lf 1286173)) (node (lf 33539064422427) (lf 918839882200711232) (lf 33539064422427) (lf 33539064422427)) (node (lf 16443613413) (lf 6376063036) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 9003074038853966594068) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355901063) (lf 3211601) (lf 8707773021182350671910) (lf 13355901063)) (node (lf 56628540203047) (lf 837755296490520604) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081294923) (lf 1004400582565707784) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856946281) (lf 1099008059235991647) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745239183) (lf 3506553) (lf 1062950674377801784) (lf 11745239183)) (node (lf 131954281660560) (lf 1135006070465789992) (lf 131954281660560) (lf 131954281660560)) (node (lf 63228026216531) (lf 1004413777510744084) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 945830694041911304) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 864791194952532022) (lf 10268893319) (lf 10268893319)) (node (lf 101717107859607) (lf 9150449850652492824628) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492372788972978204) (lf 105014501376038) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 974959) (lf 801722100888141844) (lf 974959) (lf 974959))) (node (node (lf 121506840682645) (lf 9150512881256066826256) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311931) (lf 9298276011418640646208) (lf 68723839311931) (lf 68723839311931)) (node (lf 62129454243881) (lf 1004423676470984774) (lf 62129454243881) (lf 62129454243881)) (node (lf 3490073) (lf 990889780730806308) (lf 3490073) (lf 3490073)))) (node (node (node (lf 84122371432581) (lf 3277145) (lf 1062942977796046890) (lf 84122371432581)) (node (lf 31338833158153) (lf 7084360458003596869660) (lf 31338833158153) (lf 31338833158153)) (node (lf 1053962173398212746) (lf 74773770788872) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16577880243) (lf 666607517547266056) (lf 16577880243) (lf 16577880243))) (node (node (lf 720655664502898824) (lf 734170311808974864) (lf 6980042812) (lf 720655664502898824)) (node (lf 133603213631667) (lf 112155286896680) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810643) (lf 105014500835364) (lf 1810643) (lf 1810643)) (node (lf 1153058410315284664) (lf 1062924286098735112) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84628054252196339615170568) (lf 1135012670153392192) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772715033) (lf 138550545711156) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 1098983323848310826) (lf 778319) (lf 778319)) (node (lf 1958111) (lf 765693304540315668) (lf 1958111) (lf 1958111))) (node (node (lf 778263) (lf 918817891967893528) (lf 778263) (lf 778263)) (node (lf 516143) (lf 1080983764853276744) (lf 516143) (lf 516143)) (node (lf 16040960235) (lf 1004423676739420234) (lf 16040960235) (lf 16040960235)) (node (lf 3457321) (lf 129749620326436) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 1098989367538040868) (lf 155653)) (node (lf 1564833) (lf 1116976278524985368) (lf 1564833) (lf 1564833)) (node (lf 1581121) (lf 1135043453861691464) (lf 1581121) (lf 1581121)) (node (lf 16846250187) (lf 1062960569982378058) (lf 16846250187) (lf 16846250187))) (node (node (lf 83572548509830) (lf 3490139) (lf 8117396152626348228658) (lf 83572548509830)) (node (lf 10920940896786378440712) (lf 6863008536317934354460) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 59929625469003) (lf 1098953083654496264) (lf 59929625469003) (lf 59929625469003)) (node (lf 2007157) (lf 747672307484622856) (lf 2007157) (lf 2007157))) (node (node (lf 5570224147) (lf 837759150552727568) (lf 1098999263142838332) (lf 5570224147)) (node (lf 8929061901273685835922) (lf 131948912115752) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2007261) (lf 105015708942372) (lf 2007261) (lf 2007261)) (node (lf 2056315) (lf 6789068428839538032652) (lf 2056315) (lf 2056315))) (node (node (lf 101715094462601) (lf 1080976068271767619) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524816023605) (lf 9298023804341949300790) (lf 66524816023605) (lf 66524816023605)) (node (lf 876645) (lf 945860937054306354) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 801722104512135188) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1335435) (lf 3522871) (lf 8707628905994274553894) (lf 1335435)) (node (lf 4362346521) (lf 9297996766251510611992) (lf 4362346521) (lf 4362346521)) (node (lf 1630279) (lf 138552290541646) (lf 1630279) (lf 1630279)) (node (lf 15906726093) (lf 1099000918718709842) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155085) (lf 3228009) (lf 891813885987225656) (lf 1155085)) (node (lf 1400973) (lf 918820090991411228) (lf 1400973) (lf 1400973)) (node (lf 1062970472097464460) (lf 909804096918732812) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980582645) (lf 747672308961034248) (lf 16980582645) (lf 16980582645))) (node (node (lf 10182728842672787832836) (lf 837759151358033948) (lf 134148204068952) (lf 10182728842672787832836)) (node (lf 64325255864357) (lf 9297969756748374245422) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526426882121) (lf 120952655151140) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727329366109) (lf 747674509863337996) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 6641512492847125954576) (lf 6107389979) (lf 6107389979)) (node (lf 136901614280857) (lf 12482838586) (lf 136901614280857) (lf 136901614280857)) (node (lf 1990891) (lf 105015709204536) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 1062930883168141332) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 891803990382575654) (lf 2617319431)) (node (lf 1466531) (lf 9298077831044803428376) (lf 1466531) (lf 1466531)) (node (lf 7047028807) (lf 630578720997998600) (lf 7047028807) (lf 7047028807)) (node (lf 16175194347) (lf 1062970465587028060) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537246853) (lf 3178869) (lf 8707773031077955321912) (lf 10537246853)) (node (lf 11745419407) (lf 9150666010240467468316) (lf 11745419407) (lf 11745419407)) (node (lf 7583948817) (lf 1099000914021089292) (lf 7583948817) (lf 7583948817)) (node (lf 7986798647) (lf 828737102253850632) (lf 7986798647) (lf 7986798647))) (node (node (lf 99516339626117) (lf 136350381572136) (lf 99516339626117) (lf 99516339626117)) (node (lf 134152566751380) (lf 7527091336166825705524) (lf 134152566751380) (lf 134152566751380)) (node (lf 8191345281055680184474) (lf 105014501015590) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153060609606975724) (lf 76972793757708) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51131384569869) (lf 100065222246416) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178124558541550600218) (lf 8855355995265201438784) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7986815079) (lf 12818645052) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 909818389160312868) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541666164743) (lf 3162451) (lf 1062940778773151782) (lf 22541666164743)) (node (lf 819750800901554310) (lf 10469310492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 909832137216704520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753663541484) (lf 6789032397843495747592) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892706439) (lf 3391869) (lf 108858631045180) (lf 13892706439)) (node (lf 32439284424723) (lf 864793387331960872) (lf 32439284424723) (lf 32439284424723)) (node (lf 12470512451469747699730) (lf 122605479329812) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528305946681) (lf 1098953083654209544) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12282159239) (lf 864793393975787578) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 12080185396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053766861) (lf 1062972118746890278) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105591) (lf 1062930883167944724) (lf 2105591) (lf 2105591))) (node (node (lf 990879889489084564) (lf 138548129792016) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723839311925) (lf 1117004865827602504) (lf 68723839311925) (lf 68723839311925)) (node (lf 66527500509225) (lf 1062972120894373958) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440927) (lf 909828284765110308) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155655) (lf 3506479) (lf 129749620555812) (lf 155655)) (node (lf 1564827) (lf 810731500642664472) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705601568) (lf 119860458373196) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1941613) (lf 1099000918181838922) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3244381) (lf 990889780730888242) (lf 5033271307)) (node (lf 58827831894059) (lf 837755297430192156) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241755149) (lf 1004384090159480844) (lf 6241755149) (lf 6241755149)) (node (lf 112434676557187077582389300) (lf 74770817515528) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10403094675) (lf 10939924496) (lf 990900775847395398) (lf 10403094675)) (node (lf 31339638579221) (lf 1080976068271767592) (lf 31339638579221) (lf 31339638579221)) (node (lf 134155184259220) (lf 14965768228) (lf 134155184259220) (lf 134155184259220)) (node (lf 16980599027) (lf 666609717644263436) (lf 16980599027) (lf 16980599027))) (node (node (lf 101715631349897) (lf 981902377450422358) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737953443865) (lf 112162400469046) (lf 35737953443865) (lf 35737953443865)) (node (lf 843843) (lf 1004423675128807474) (lf 843843) (lf 843843)) (node (lf 8657969217) (lf 7453313349478921994260) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 8117369124431514189862) (lf 1409359877)) (node (lf 12953329821) (lf 9150449835259330035736) (lf 12953329821) (lf 12953329821)) (node (lf 98530627489893313900199942) (lf 131955757547606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177933) (lf 12818645080) (lf 16175177933) (lf 16175177933))) (node (node (lf 9887797105876965343236) (lf 3178861) (lf 990893079265771576) (lf 9887797105876965343236)) (node (lf 15839084684) (lf 1080949679992668188) (lf 15839084684) (lf 15839084684)) (node (lf 113813078204559) (lf 105012756414476) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712114357) (lf 8707610875103090622472) (lf 16712114357) (lf 16712114357))) (node (node (lf 10182836931263069331460) (lf 10940022812) (lf 1099008059235991656) (lf 10182836931263069331460)) (node (lf 64325524299797) (lf 9298023799943902789678) (lf 64325524299797) (lf 64325524299797)) (node (lf 1549304248486510664) (lf 129749620613156) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 114852675792889672658419804) (lf 801717703512834060) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698127515) (lf 702640711539064848) (lf 14698127515) (lf 14698127515)) (node (lf 9150449853405433594008) (lf 9298122885732774887482) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1876069) (lf 1062950674377728056) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 9002920916466635718676) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9597689991) (lf 3162443) (lf 91266444918822) (lf 9597689991)) (node (lf 10773348927599102173218) (lf 119856968712216) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 57729259986953) (lf 1004384089891045384) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943823) (lf 129755190755432) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 3342709) (lf 990893079266000952) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 11677319208) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583899665) (lf 1004393986301149204) (lf 7583899665) (lf 7583899665)) (node (lf 16712130775) (lf 828737104132898824) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 837768497676632116) (lf 1237015) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 7084387492795500675124) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810525) (lf 1004413778718703654) (lf 1810525) (lf 1810525)) (node (lf 1153060609204256988) (lf 990868890010189836) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85837127663781805736280076) (lf 918813493921644560) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 855786745484361882) (lf 9298086860234290741312) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 108203214782563847118569510) (lf 134155384815676) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3195157) (lf 1062940778772611108) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40134926016521) (lf 3293523) (lf 9002812842170206535722) (lf 40134926016521)) (node (lf 8486322024707295297670) (lf 6862972507520915324956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314784459) (lf 1004418174752014344) (lf 129207314784459) (lf 129207314784459)) (node (lf 7718199347) (lf 630578721601978376) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140957193) (lf 3359103) (lf 990902974870536252) (lf 1140957193)) (node (lf 92487031319405306755432466) (lf 105557948629032) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16309215443) (lf 81370840555540) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950812216) (lf 909801897425715208) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1253401) (lf 1135009371618508858) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 9298077846437966217268) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832738461) (lf 105014769680426) (lf 14832738461) (lf 14832738461)) (node (lf 2056439) (lf 747678906030800916) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 702645109585575960) (lf 270363) (lf 270363)) (node (lf 11658900736126696767540) (lf 13825065032) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 108807751456828358694338600) (lf 945866985240674378) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195173) (lf 1062950674377408548) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 129749620686884) (lf 1106053)) (node (lf 1826967) (lf 9297969744653746339864) (lf 1826967) (lf 1826967)) (node (lf 1153027620231119008) (lf 9150666036628746534988) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13429734148749317144652) (lf 990907373118521426) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476770955) (lf 3514795) (lf 9002920932959310135346) (lf 11476770955)) (node (lf 10994736881380117200906) (lf 9297996768450533867548) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15906480331) (lf 860278797688422412) (lf 15906480331) (lf 15906480331)) (node (lf 13724936103172250566708) (lf 74772696563720) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14161207443) (lf 819744752580083736) (lf 111057654448202) (lf 14161207443)) (node (lf 64325524299827) (lf 1117005965339246632) (lf 64325524299827) (lf 64325524299827)) (node (lf 135804116164807) (lf 122609103093796) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846315739) (lf 76969840771084) (lf 16846315739) (lf 16846315739))) (node (node (lf 828746454143238280) (lf 1080981569252753494) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719541) (lf 131953610063926) (lf 106115288719541) (lf 106115288719541)) (node (lf 106994141370981130044981282) (lf 1062972119552196658) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 8707691946493453205524) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 828753594928267302) (lf 2483200005)) (node (lf 864779649611399312) (lf 981868287690866712) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 118211393151111) (lf 136354072559706) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484301) (lf 129749620613208) (lf 16980484301) (lf 16980484301))) (node (node (lf 112709673787531) (lf 3309933) (lf 7453376419664914595896) (lf 112709673787531)) (node (lf 11142112669538808283150) (lf 8855355975473992138780) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998050958) (lf 1004423672578670604) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443547829) (lf 765686709349597192) (lf 16443547829) (lf 16443547829))) (node (node (lf 99516339626131) (lf 100066497314856) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 112161863598126) (lf 101716973740181) (lf 101716973740181)) (node (lf 104576584825608357357961242) (lf 134155384815652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852565098911132447113276) (lf 828739303156154380) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698111115) (lf 918813493921382416) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 138550948364346) (lf 1531963) (lf 1531963)) (node (lf 7852630117) (lf 115455096930364) (lf 7852630117) (lf 7852630117)) (node (lf 3211529) (lf 990873288862040084) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3293515) (lf 7748542329347709157414) (lf 11208351879)) (node (lf 1368103) (lf 9298239960631389061144) (lf 1368103) (lf 1368103)) (node (lf 57730333745161) (lf 1004393985495842824) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040714415) (lf 134148204068959) (lf 16040714415) (lf 16040714415))) (node (node (lf 5301985295) (lf 3424633) (lf 990893080071340088) (lf 5301985295)) (node (lf 1581201) (lf 918833285130780712) (lf 1581201) (lf 1581201)) (node (lf 1513271052682756112) (lf 1004411578487455764) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 16577781975) (lf 9002839845076273135624) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691175943) (lf 12080930868) (lf 3691175943) (lf 3691175943)) (node (lf 101717107957927) (lf 864790089333997620) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718491165) (lf 122606687289382) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056863) (lf 990868890815528972) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230805) (lf 1134986279256653840) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 136352327729216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 108858027212870) (lf 16577781927) (lf 16577781927)) (node (lf 3326229) (lf 828760191729549348) (lf 3326229) (lf 3326229)))) (node (node (node (lf 79791760605869319544422404) (lf 3178841) (lf 828755796904312874) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 95667980976156) (lf 31338833174537) (lf 31338833174537)) (node (lf 981897982156300426) (lf 990866691188293640) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16443662547) (lf 6789068426640514777096) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940489) (lf 3506559) (lf 990907372917112892) (lf 9731940489)) (node (lf 102816485367955) (lf 1080969471201902632) (lf 102816485367955) (lf 102816485367955)) (node (lf 16309182611) (lf 1098983322371915796) (lf 16309182611) (lf 16309182611)) (node (lf 136905775554745) (lf 74773770731528) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 48932092846089) (lf 12886237248) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558569) (lf 119858847760436) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 93465468461098) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 8707610881700160389140) (lf 2023663) (lf 2023663))) (node (node (lf 221199) (lf 819738698689347608) (lf 221199) (lf 221199)) (node (lf 532543) (lf 1117010363385823304) (lf 532543) (lf 532543)) (node (lf 7315742795) (lf 111057050468426) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 5906071588) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 765703200144965670) (lf 1138823)) (node (lf 2214830105) (lf 100065759117336) (lf 2214830105) (lf 2214830105)) (node (lf 1876173) (lf 9150548944137946316878) (lf 1876173) (lf 1876173)) (node (lf 132507057873101) (lf 122609640210514) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11476885643) (lf 3342691) (lf 990889781536456754) (lf 11476885643)) (node (lf 12550758539) (lf 105563585773596) (lf 12550758539) (lf 12550758539)) (node (lf 130305886871693) (lf 1004400582834143244) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980549875) (lf 1098953083654012936) (lf 16980549875) (lf 16980549875))) (node (node (lf 7748434236364146507923) (lf 1080953530968047640) (lf 990907372917162066) (lf 7748434236364146507923)) (node (lf 33538930286629) (lf 16107044904) (lf 33538930286629) (lf 33538930286629)) (node (lf 999917328870719638) (lf 12818513956) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 6567788564747913576460) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 16644333688) (lf 3959660571) (lf 3959660571)) (node (lf 136902151184567) (lf 105565599039546) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876131) (lf 122607895019576) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 945837291111677972) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000375941) (lf 3506497) (lf 8117396146029278461990) (lf 10000375941)) (node (lf 352291) (lf 1134990677303164952) (lf 352291) (lf 352291)) (node (lf 126457663250566) (lf 138555109113976) (lf 126457663250566) (lf 126457663250566)) (node (lf 7584210991) (lf 134155384815704) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940485) (lf 3457393) (lf 9002902921859335503928) (lf 9731940485)) (node (lf 91277957943849737030778894) (lf 119857237147676) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7583948877) (lf 1062926485121916940) (lf 7583948877) (lf 7583948877)) (node (lf 8121147495) (lf 801715506368626696) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537345173) (lf 117658683621416) (lf 10537345173) (lf 10537345173)) (node (lf 101167217918100) (lf 136351119769646) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003542139083) (lf 801731999512805414) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224719085) (lf 9002839847275296391180) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51129505521685) (lf 810727102596153360) (lf 51129505521685) (lf 51129505521685)) (node (lf 67624059232299) (lf 12885491776) (lf 67624059232299) (lf 67624059232299)) (node (lf 1941733) (lf 14965997628) (lf 1941733) (lf 1941733)) (node (lf 3244301) (lf 765703198936973348) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3244369) (lf 91266445148198) (lf 13356032135)) (node (lf 88859811084653856798556166) (lf 864776894657396764) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385855918146) (lf 1004403881100640264) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584194665) (lf 1099008066416705644) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892722831) (lf 3539321) (lf 1098979471933636664) (lf 13892722831)) (node (lf 1466419) (lf 864791188308672552) (lf 1466419) (lf 1466419)) (node (lf 50033618214931) (lf 945837291984273428) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440295481) (lf 74772696760328) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12282175639) (lf 981884785264377910) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669479) (lf 9298023803242437673012) (lf 135802102669479) (lf 135802102669479)) (node (lf 1567320846287601692) (lf 91266445205542) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 974943) (lf 828743699055018004) (lf 974943) (lf 974943))) (node (node (lf 121506840682637) (lf 117657408552976) (lf 121506840682637) (lf 121506840682637)) (node (lf 33539064504349) (lf 963882476215304264) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642341) (lf 108864469794886) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375389) (lf 97863514603556) (lf 3375389) (lf 3375389)))) (node (node (node (lf 684626317392527492) (lf 3342681) (lf 990885382684606506) (lf 684626317392527492)) (node (lf 57728185999397) (lf 810733699665920028) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679437) (lf 122604674154504) (lf 1679437) (lf 1679437)) (node (lf 16846315731) (lf 8117233999950018412552) (lf 16846315731) (lf 16846315731))) (node (node (lf 1204243) (lf 734172510832263184) (lf 129749620555836) (lf 1204243)) (node (lf 6863008549520194945170) (lf 113254932742184) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443482323) (lf 122606686879780) (lf 16443482323) (lf 16443482323)) (node (lf 1153058410315284664) (lf 1098953083654569992) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84628054252200188107210760) (lf 1135012667535679552) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279136297) (lf 864791188845625398) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 1099000916034355242) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 765693307493105684) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 927825091356852248) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581247) (lf 16107044936) (lf 1581247) (lf 1581247)) (node (lf 16846266603) (lf 111063493050442) (lf 16846266603) (lf 16846266603)) (node (lf 3162411) (lf 134148203708452) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3359023) (lf 115455700910116) (lf 286725)) (node (lf 1826977) (lf 95667712540696) (lf 1826977) (lf 1826977)) (node (lf 11806208975238779568160) (lf 113263388508236) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846250155) (lf 1062972121162809418) (lf 16846250155) (lf 16846250155))) (node (node (lf 83572548509828) (lf 3539291) (lf 828760194950823986) (lf 83572548509828)) (node (lf 10920940896786378424328) (lf 7084369465202851627036) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 51132458688525) (lf 1099000913752653832) (lf 51132458688525) (lf 51132458688525)) (node (lf 66528306159669) (lf 765686706262540296) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5570256915) (lf 864780748316999696) (lf 129749620686908) (lf 5570256915)) (node (lf 1482805) (lf 136347495497768) (lf 1482805) (lf 1482805)) (node (lf 1810581) (lf 122607894986788) (lf 1810581) (lf 1810581)) (node (lf 8389615707) (lf 666609714691473420) (lf 8389615707) (lf 8389615707))) (node (node (lf 88520954912905) (lf 1117004868713644108) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339638497305) (lf 963870381587365942) (lf 31339638497305) (lf 31339638497305)) (node (lf 942181) (lf 1004418177570586674) (lf 942181) (lf 942181)) (node (lf 8658067521) (lf 9002812830075578630164) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335443) (lf 3359035) (lf 9002776811174164250662) (lf 1335443)) (node (lf 4362346513) (lf 864774696171208728) (lf 4362346513) (lf 4362346513)) (node (lf 47834058006599) (lf 9150666037728258162766) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177957) (lf 120959097602136) (lf 16175177957) (lf 16175177957))) (node (node (lf 42333143965709) (lf 3260777) (lf 909828284765143096) (lf 42333143965709)) (node (lf 1941675) (lf 963856087936204828) (lf 1941675) (lf 1941675)) (node (lf 1695823) (lf 1004413776973873164) (lf 1695823) (lf 1695823)) (node (lf 139104933028021) (lf 747672310840082440) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10182836931263069331474) (lf 864780749122306076) (lf 1099008059235991640) (lf 10182836931263069331474)) (node (lf 64325255864341) (lf 100067235512366) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106505241) (lf 122610311200804) (lf 48934106505241) (lf 48934106505241)) (node (lf 68727329366077) (lf 8117315066942334484492) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361555) (lf 7526956208386795044880) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184537) (lf 1135009369000837178) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925283) (lf 122607895248952) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 1098959680723976212) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 909818389160493094) (lf 4764803079)) (node (lf 29139809902597) (lf 113259898847256) (lf 29139809902597) (lf 29139809902597)) (node (lf 4899528713) (lf 1004379691844468744) (lf 4899528713) (lf 4899528713)) (node (lf 16175194343) (lf 1062972122370768988) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479093893) (lf 3195253) (lf 9002920936257845018680) (lf 112710479093893)) (node (lf 16040452263) (lf 9298239962830412316700) (lf 16040452263) (lf 16040452263)) (node (lf 7583932489) (lf 105013292859412) (lf 7583932489) (lf 7583932489)) (node (lf 7986667575) (lf 7305739390291907379208) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 138549404860456) (lf 10537312389) (lf 10537312389)) (node (lf 134152768102548) (lf 100067638165556) (lf 134152768102548) (lf 134152768102548)) (node (lf 9224371956933029675162) (lf 122606687060006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 1062926485121630220) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85835946946058649289785356) (lf 102264245534736) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 9150503900445091135552) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274567) (lf 6980100156) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 91265370996772) (lf 3457297) (lf 3457297)))) (node (node (node (lf 22541129293829) (lf 3195219) (lf 1098969576328986662) (lf 22541129293829)) (node (lf 1035927981531652258) (lf 1080949679992406044) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416455883) (lf 1004413776705437704) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990771) (lf 630578718649188360) (lf 1990771) (lf 1990771))) (node (node (lf 13892968591) (lf 3416479) (lf 1062958370958917692) (lf 13892968591)) (node (lf 63225878470707) (lf 102259413696552) (lf 63225878470707) (lf 63225878470707)) (node (lf 12470512453668770955282) (lf 990873288258060308) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 70926621024313) (lf 891787498916200456) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14429642887) (lf 918836589504331834) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651826838) (lf 1080962874132201524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733389981) (lf 1098983323579875366) (lf 121510733389981) (lf 121510733389981)) (node (lf 2105583) (lf 1098959680723779604) (lf 2105583) (lf 2105583))) (node (node (lf 990879889489084556) (lf 9150666003643397701648) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311901) (lf 1135019264605519944) (lf 68723839311901) (lf 68723839311901)) (node (lf 108807751488355205487820872) (lf 1098987173548294214) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490079) (lf 101160975794212) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548871) (lf 3522863) (lf 134148203937828) (lf 548871)) (node (lf 1826971) (lf 7527082313574408159256) (lf 1826971) (lf 1826971)) (node (lf 11806492703664705568800) (lf 131955086458956) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68727060930637) (lf 115461539430482) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5033517067) (lf 3277149) (lf 97863514685490) (lf 5033517067)) (node (lf 10994520702000933650442) (lf 102265050841116) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7315496973) (lf 105012755988492) (lf 7315496973) (lf 7315496973)) (node (lf 13724936103172250681396) (lf 891787497707962376) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12013707411) (lf 1080953530431176720) (lf 108858631192646) (lf 12013707411)) (node (lf 64325255864371) (lf 1117004865827602472) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587207) (lf 108864469516324) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599019) (lf 9002677717688710758412) (lf 16980599019) (lf 16980599019))) (node (node (lf 6789122479188201341064) (lf 14362001443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 66524816023593) (lf 113261912113206) (lf 66524816023593) (lf 66524816023593)) (node (lf 843811) (lf 105015306682418) (lf 843811) (lf 843811)) (node (lf 17249050873) (lf 828743701202665492) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 2483101701) (lf 3277117) (lf 801732000116785190) (lf 2483101701)) (node (lf 10805780625) (lf 9298023787849274884120) (lf 10805780625) (lf 10805780625)) (node (lf 98531217785703672605851654) (lf 136353804124246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139104127590605) (lf 6980100184) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797112474035109892) (lf 3195245) (lf 101162049568824) (lf 9887797112474035109892)) (node (lf 1433647) (lf 1116978477548503068) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 76972190007308) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980549861) (lf 9002758780282980319240) (lf 16980549861) (lf 16980549861))) (node (node (lf 86321931657363) (lf 10469531676) (lf 86321931657363) (lf 86321931657363)) (node (lf 64324987297813) (lf 918829986596061230) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549287205854838808) (lf 129757338239012) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 114852675792889672658419772) (lf 9002812825677532119052) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627475) (lf 85771570872336) (lf 12550627475) (lf 12550627475)) (node (lf 1116994424628740248) (lf 119859250413626) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 7315726437) (lf 1098983324787834936) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 990873288056700948) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3195211) (lf 1062940778772791334) (lf 10134560903)) (node (lf 10773348921001831055364) (lf 131951596797976) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7047159881) (lf 105012487553032) (lf 7047159881) (lf 7047159881)) (node (lf 16040943791) (lf 129749620686943) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 3252619) (lf 101162049798200) (lf 5301739535)) (node (lf 1581231) (lf 819754091852234792) (lf 1581231) (lf 1581231)) (node (lf 1513271052682756168) (lf 1004396185324437524) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 16712130743) (lf 8117396129536604045320) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691192343) (lf 864790095440904244) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855654) (lf 837768491569725492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605901) (lf 945860936248999974) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056891) (lf 76972793987084) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663780156267462668) (lf 981863889644355600) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1126004372998078634) (lf 117660629778496) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040911047) (lf 1004413780866187334) (lf 16040911047) (lf 16040911047)) (node (lf 3227925) (lf 1098969576328445988) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40134926082057) (lf 3342675) (lf 828755793951522858) (lf 40134926082057)) (node (lf 31338833174565) (lf 7084333436405832597532) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410282221707) (lf 74773166751752) (lf 120410282221707) (lf 120410282221707)) (node (lf 111830139851395719213236274) (lf 666607514057605128) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10035172900632860393480) (lf 3383707) (lf 111057654333500) (lf 10035172900632860393480)) (node (lf 102816619602099) (lf 918839882200645672) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430134419) (lf 122605479460884) (lf 14430134419) (lf 14430134419)) (node (lf 113643491687329514818043960) (lf 909801898499457032) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 31337759285257) (lf 918839888039215168) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813353) (lf 113261777895476) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980353181) (lf 122606955724842) (lf 16980353181) (lf 16980353181)) (node (lf 2056431) (lf 7453232284685629177876) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 85772107743256) (lf 270359) (lf 270359)) (node (lf 11658900734477227950108) (lf 1080977167783411784) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 108807751488355205487591464) (lf 945866978798223434) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227941) (lf 1098979471933243428) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 134148204068900) (lf 1138821)) (node (lf 1564815) (lf 7084369463003828371480) (lf 1564815) (lf 1564815)) (node (lf 581699) (lf 9298239989218691383372) (lf 581699) (lf 581699)) (node (lf 13429788193594314408012) (lf 1004423677276291154) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13624254603) (lf 3162467) (lf 990889780731117618) (lf 13624254603)) (node (lf 12550791339) (lf 864776895194464284) (lf 12550791339) (lf 12550791339)) (node (lf 13758980237) (lf 1004393985764278284) (lf 13758980237) (lf 13758980237)) (node (lf 139104933028083) (lf 990866690986508296) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013756563) (lf 864780748853870616) (lf 1062960569982320714) (lf 12013756563)) (node (lf 29140480991253) (lf 14362001448) (lf 29140480991253) (lf 29140480991253)) (node (lf 118211661586583) (lf 115461539381284) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846315707) (lf 76971719819276) (lf 16846315707) (lf 16846315707))) (node (node (lf 828750302635278472) (lf 14631067738) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101717107974297) (lf 136351656640566) (lf 101717107974297) (lf 101717107974297)) (node (lf 1892581) (lf 1098983324385181746) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 9002839851673342902292) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 7305739406784581795878) (lf 9463472261)) (node (lf 1335331) (lf 10201137176) (lf 1335331) (lf 1335331)) (node (lf 127007486173319) (lf 138553095848026) (lf 127007486173319) (lf 127007486173319)) (node (lf 9298240007368016167116) (lf 129757338239064) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 10537246859) (lf 3342701) (lf 891813887195267128) (lf 10537246859)) (node (lf 11142328850567594852390) (lf 9298077833243826683932) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1071978770998018190) (lf 105012756545548) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298276040563618513076) (lf 765686710423339016) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10537312403) (lf 102265520603176) (lf 10537312403) (lf 10537312403)) (node (lf 134702591025331) (lf 117659421818926) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357895706) (lf 860280998456541222) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792886373586534460) (lf 8117396131735627300876) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698373275) (lf 9664004112) (lf 14698373275) (lf 14698373275)) (node (lf 33539064487979) (lf 9298239979323086733370) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 122609640030268) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 9003001981259928535060) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3342667) (lf 8117477210822571278374) (lf 13355835527)) (node (lf 30239724216359) (lf 9298275989428408090648) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101532535098123534344) (lf 860280996443275272) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 8855513644349823500462) (lf 134155384815720) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956875) (lf 3449251) (lf 8707854095871248138296) (lf 9731956875)) (node (lf 1974465) (lf 12080021544) (lf 1974465) (lf 1974465)) (node (lf 1513271052682723344) (lf 909832138022010900) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 16577781943) (lf 891787497708158984) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838921751) (lf 1080962877555081268) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 7527136372163099492404) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567320846287716428) (lf 990896932522786854) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 1007727) (lf 1098955282677825548) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230797) (lf 112159850332176) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738222026805) (lf 138551351017536) (lf 35738222026805) (lf 35738222026805)) (node (lf 15503777959) (lf 122608834773062) (lf 15503777959) (lf 15503777959)) (node (lf 3375385) (lf 97860561813540) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79791760605869320014209028) (lf 3211609) (lf 990885382684377130) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 6715425576528734748700) (lf 57728185999399) (lf 57728185999399)) (node (lf 1053955576194228362) (lf 1004423672310235144) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16443662515) (lf 666607515668217864) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805715085) (lf 3539327) (lf 115455700910140) (lf 10805715085)) (node (lf 133603213615283) (lf 1116998268757737512) (lf 133603213615283) (lf 133603213615283)) (node (lf 133605361377491) (lf 1098959680724262932) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956283577) (lf 1062924286098604040) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84626873552489231146975240) (lf 12885450816) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953558553) (lf 131953475846196) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 122606955855914) (lf 778331) (lf 778331)) (node (lf 2023647) (lf 9002758786880050085908) (lf 2023647) (lf 2023647))) (node (node (lf 778267) (lf 864774695634141208) (lf 778267) (lf 778267)) (node (lf 516155) (lf 1135024762163740744) (lf 516155) (lf 516155)) (node (lf 7315742763) (lf 122609103208522) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 120952453562404) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 7453250308979743342630) (lf 1204359)) (node (lf 2214830097) (lf 9150404799263056248856) (lf 2214830097) (lf 2214830097)) (node (lf 1679493) (lf 119860592590926) (lf 1679493) (lf 1679493)) (node (lf 16175177963) (lf 1062964968028889170) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624369291) (lf 3539303) (lf 9003001997752602951730) (lf 13624369291)) (node (lf 15772115115) (lf 8855301932278463594524) (lf 15772115115) (lf 15772115115)) (node (lf 15906611405) (lf 1004403881369075724) (lf 15906611405) (lf 15906611405)) (node (lf 139104664576181) (lf 6272640657369000624136) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 1116982327987077144) (lf 120953259130968) (lf 1220629)) (node (lf 33538930286613) (lf 16643981352) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553951382) (lf 6376063012) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298289549712696230074) (lf 6789149493632830849036) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107144219) (lf 16912769148) (lf 6107144219) (lf 6107144219)) (node (lf 136901614297241) (lf 8855301948771138011194) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925351) (lf 1004411580903374904) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 81369766526996) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155205) (lf 3522881) (lf 828753597881057318) (lf 1155205)) (node (lf 417827) (lf 8043699234030272217112) (lf 417827) (lf 417827)) (node (lf 126458200121478) (lf 122606687084582) (lf 126458200121478) (lf 126458200121478)) (node (lf 7449960495) (lf 120959097700444) (lf 7449960495) (lf 7449960495))) (node (node (lf 10537279629) (lf 3482023) (lf 909828285704781880) (lf 10537279629)) (node (lf 11745452199) (lf 131951865233436) (lf 11745452199) (lf 11745452199)) (node (lf 5302231057) (lf 1062972117002059788) (lf 5302231057) (lf 5302231057)) (node (lf 8121147479) (lf 801715507442368520) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516071190661) (lf 119857706909736) (lf 99516071190661) (lf 99516071190661)) (node (lf 134152768102578) (lf 138550143057966) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733373595) (lf 1004400584578973734) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224653533) (lf 891789696731414540) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 33537050976269) (lf 98965710602256) (lf 33537050976269) (lf 33537050976269)) (node (lf 67623924949035) (lf 1116998268757803072) (lf 67623924949035) (lf 67623924949035)) (node (lf 2007269) (lf 120959097602108) (lf 2007269) (lf 2007269)) (node (lf 3260685) (lf 801731996492808228) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7305658333200028598407) (lf 3260753) (lf 990883184466690086) (lf 7305658333200028598407)) (node (lf 88859811120682653817520134) (lf 85766739132444) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99739700883462732043010058) (lf 105012487749640) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577380161132323242088) (lf 5460866824533992112136) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 3187075) (lf 9003074058645175894072) (lf 11745222795)) (node (lf 32439284441139) (lf 100060390408232) (lf 32439284441139) (lf 32439284441139)) (node (lf 63228026183699) (lf 1004418175557320724) (lf 63228026183699) (lf 63228026183699)) (node (lf 70926621122665) (lf 990866690986704904) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14429659287) (lf 12215148598) (lf 14429659287) (lf 14429659287)) (node (lf 100617327796375) (lf 918833285130944564) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853197) (lf 122606687420454) (lf 14832853197) (lf 14832853197)) (node (lf 909407) (lf 81367887282196) (lf 909407) (lf 909407))) (node (node (lf 121506572181645) (lf 119856431841296) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860085) (lf 981896874993221704) (lf 68723570860085) (lf 68723570860085)) (node (lf 66528037642313) (lf 108858631249990) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 1098976173398310948) (lf 3490077) (lf 3490077)))) (node (node (node (lf 684626317392527492) (lf 3359067) (lf 93465468403754) (lf 684626317392527492)) (node (lf 57727112224777) (lf 7527082315773431414812) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241755211) (lf 1062954524547579912) (lf 6241755211) (lf 6241755211)) (node (lf 16846315699) (lf 666607518621007880) (lf 16846315699) (lf 16846315699))) (node (node (lf 1812111379) (lf 89619861667856) (lf 134148203937852) (lf 1812111379)) (node (lf 8929061901273753084066) (lf 117653516124200) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2007251) (lf 93464864047140) (lf 2007251) (lf 2007251)) (node (lf 136905708437688) (lf 9003074032256896827400) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 84628054252200188107194376) (lf 112161125400648) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279136281) (lf 7527136373262611120182) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 1004403883919212594) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 9002776801278559600660) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 981868287690604568) (lf 1319067) (lf 1319067)) (node (lf 1564859) (lf 16643981384) (lf 1564859) (lf 1564859)) (node (lf 15906726091) (lf 111057654505546) (lf 15906726091) (lf 15906726091)) (node (lf 3244331) (lf 108857557303332) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p33780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f9a269c517001e3b342df90d30b5a1664269841b219216f47f390d104fe1ff423c853b0a824334392848b0cba26244c285318f221d0a269c517001e3b342df90d30b5a16642de8fe721a209fc3fe847709a63cd401f91410fea1ebc437865d001e3b3422985990a2e11e429885ad0b3a1fb43f787a10f4a228c45885eb0b12162c2e385c9216e40ec02e802901fa185424590cd0a761e9a269c4a704fe45043f687a110b6114c24784d28ffb11f424990cd0e4a19748a086170fef46e43f747a789ce43223cfc87111de1f5a269c0ed0cba134a2c9c27f2281145e0078ecd012e3cd401580890b5a16f47f390d104fe45043f787a50f7a0d0a28ac725092218621a1c02b091e093e07680ac801f16fc869859d0b36165c6d2824f003a008c044800f0b1616442c986690cd6432484185bd1fce43443d390bf0142025c8398f35006646b43f5879f0fee1ff414a8343076a40ec18282730692097c02490b7087e145c28a83668f4f093c2de87a721a1469e1558f34801f46dc0078fe6a34b1c9c30c400f849e1e9c00749538b2a21ae45688df112d1e9e2fa84812349003e2df824f21a642fc04b8f350066003c81d83430ffa1e7c3f591ac8687093c85f80a120e617dc11c8089003a16742cb8293055e09a2007c24f012e3cd401980a120e617dc2df82390112008c00e90d30b5a16742cd85970b9209cc8a087eb0f3e1fdc3fe8897052a16541da800f082e106c12f90b721920d2421e830508d6420c18c8501091e0d0c4a9424f8b7e434c2d6859d0b3246c47f38239238616f401d90d1005246bc7c78035238e469c81d85c9049e1fac3f8879f0f4e225c46491c9219a21ac20c85f50b29469e2df90d3236216747f391c3007600a48e391af1f1e00d42de90d1047216b42cc8597234e46a41349073055e17dc12987eb0fe21e7c3d387fd11920a4c8e4808f219a21ae85f849310d5471e334866b2192046c84151a79fce46bc7c780350b7e434c8d891c3047216b412887f10f4e23243f787a5116216f486891a708fa47248e390cca3931c9434951a79fce46bc7c780350b7e434c8d891c3047216b412887eb0f3e225c3fe87f10f4e167401d80290b7a43442cb8da7234e41cc2fb91c9217e106404785950526171c15790b704da10fc277919aa39316b42cc886b90d611e28d3d1b10b3a165c8d351af8b7e434c8d88fe72386167401d8029021e420c33585ad0b7a43448d791c9049b08e412651af9fce46c42ce85971b4a369c139903b04d20b148d751cb847200cc12951c98fe21e9c46486930e4a141c86651c7892642fc32e91c58bea18528e1c59d065e0c647c79083007244fa8e0c239237f0cac12951bd8bee18528ddc229032546c68558051207608ec2df90d30b5a3f9c139832b0b7a43448d8824ca373233c458424f847616b47f38273049d46de2de90d0a363014c85b85c700a240ec3f5879f0fee010c11d827304be0d243f887a7119216fc86985ad236242ac8dac32b23671c9c34951b1803e434c2ce859b0cd219ac8649083060214041a351af8b3a00e4014810d030e03e403e51a98b3a165c13991a8a33322b430a486b90d623248cc86930e4a43328d6c2390b5a094c19590aaa3571b640b48364a35340ec8d3c2bf04d146962de90d1219e16b42cb8089083219748d2861510aa11828d2c01d094e12a421e90b6a347061c0c0821aa34319fc38e8302a33f040c095519d8b720cbc129519b8db205a428f51998a6214ec864841b0cd2040c2735197825646563f887d191721f428c9c0ad098a1852426c84d11be1eea8c8c03f0845463e0e08491016146360a886bf02fa462e37888db8fb6225446d40878e22151a042c087002a021230dc48122d9185e30d85850c2d46262fa84850c31461e30480a108ed460e2c485ea800f001c0029182821b0434085821aa30b204446f88c4896b195425a51318b02195425c474d83a6076405b821b021644c23a5c74b0ec61d32898c241019600a40e981d92261453e1228339229d45b6004800322d9460e33582eaa303160425a517f91be2132421c79f108545f646f87fca2f7211442748038bee200a8bcc007000617dc149517782be086a8bac7a710d545ce004800122e3171c217516f8f42228a40ac7a7102921163d08844a2db17d4230516b90a2233c4344803915a18623d5c7ab100545a630c8855909a237c45647ab8f5621528b3c8df0fed459640987ff919e1ffa8b1c5c90bd91f1e45f87c6a2c3058c0b38028a2bf05940b08028a2bb056c0ac8028a2b7017413551598afa119c25a440d87ea10328abc09905820a8a8aac335021e0c028a9d153070a0db41c08ae2a2a7454c5c1836f15ed454e1b9838915b945468a8915307160dcc50b5153a2a22e0c1b88a2ca2a30e141b68383143d453e087867706014536100820903cd452e0d481ad08f14526101820b03cd451e86c832b1fd1450611c824ea27744f489d91411ffa0c2c84851458ed61d8c14e83d2a27b44f41908309063a3f7a8a1c76b0ec606ac1e85141861e0c947eb513ba27a44ea89fc10f005144f689e831506563f5289ecfef0622422289dcfe121020c648595139a15e197485851378982301a89ac4c909762762899c4c7097a2fb2898c059043544be8979131005600bc7805131a25e39bc0198e5ea25f00b401880351cc1) (ReplayFast.packedGroup 6 0x105c218435387f20d4a12fc23b04bd097611d825c85770fec15d42b587f60ad2230c41908c10d3e1fc834e869b0fe41a643c187ee0f0215ec3fb05790ade1fd82b684a308e4128428f847a0a3a129c23904a50bb611f82ec85d308fc174440b87ea102a204c3f50811101e1fa840689cb106c272442d882e10b2217c417085d138620d84e089d3106c27444e38836138a29bc5770a6d1f8e42087e2907f210441f482d908220b2412c8411049203e420880e83fb22540fe47df912a1f7a419c89511091f2644a87c88fb722543ed40139066004a418c83310611fd641987f48f8720cc3e147b990661ee23d4c8930f512246449889090c3224c43047c191261f02436c89310d9012e45f804a917b22fc45e480b917e202a3fdc8bf0ff5212e46b884a9173239c472488191ce2202414c8e71051225e47788968f5b23bc3d6487f91de21fa438c8ef10e1209e4778826903723bc40d489f91722322447c8b9111d21ee45c887a905f22e4417488d919e223242ec8cf10b9214646788508f7b233c3de487791c221da42dc8e110b51fa646f87e88f3b237c3ce486591be21923b0c8f30ec1227647b8760913723d43b0489991e21d8244bc8ed0ec119be461866e8b9b227c2e64595913216523f4c8970b291f9e44e85948fcb226c2ca41fd8fce07f23f1c7e903f91ec63f281fc8f5b1f8c0fe404b8f62012a009c7ad00251ea63d480128f471e8c009479d8f3a004a8dfc2390b6a46fa1e1c3f707850f161fb83c48a7315dc29c45358aee14d2289c5790a2544de263913688bf106422f44638832118a22ec41908b9139e20d84e6a4870ffc92140878afa021a20ac3fd082948b6120922ca41315fc9045235848648d2912c3ff244949561d09218a3cb175c8f252038bf2480a8f3c68123cd494e2db91caa34309148d051a987ee46a23fec4170ff946c62be91b0859b100c16644b98b0212e22a1c57d0a85455612291548967160425944b18b0212c225bc581096d0d8e200836286cf10041b3436988020da21eac3ff07a90f3e1ff83ce879b0ffc1e6426b848209aa133c24104cd09b6120826ca2af090c8ab42fd848a0bf2180c2450601099612082648a4715fc29145218afe148228fc57f0a3d0d86200836086cb10041b24305848a0c1217fc24505fd0c0e12283028547090c151451b8afe146a28ec57f0a39456632491588a9715f42a545478afa151a2a2c57d0a8915262be8548a33715fc8cd41eb848a07aa8d5c40123551f6646b87d8a4a304f40c8524f8bae09a2926c5a10d6d1fe646b87f8903f235c40f524b852e0f32924c1ab03c1491e3e988ca8e1b01742eb844081c70914389870d0609037e07180df005145160d99144a447491c91189f906ee2b7a911c38d2445491e5138b7d06f62bb2922c1b501ae086a3f0c8410fc1490e38983cea483191c32285aa95bb10040ae836091ab235c46a4a17942e2b744fb837913e92b761c8837f15b9285e1c9837d071e285a91fc0bf03d139f67708e6d037e39fa735d23f1cd6070c0e28e5e9cd739f40df8e6aa47f39dc73381c11dbd48f60289231807201f25c1cb83246148ee0d480b703c148e63c8862b0e89274e51d806913a548de91585aaa46b18242d54f719ee23c9c0df904a87a30ffc1e84805906620125c1cb83071a0ddc5714b8395ee0dec5c15233840e08540c75231943e28141ba8a2ca45f007c03e522d80a209aa915c5d50ba21dfa914c297079d0bae11f82eaa44f08a40c752258e260f4220ac7930829488e50c8375144d48862e380470bda487e03a921d91521ede44987b6a43708bc0cb521987fa08c420a5217819a0aea1e9c3ff07a548561ff871307a5484e0d581e6a4232d24906520f8ca6193c2d5520d847a022c14a51518a562fca5adc5290a4e2ffa5a4d17d0f75284e8a88a1316b62d0c1c88b4896b70ddc1bf8b5a942745445098a0906f2282a905c76d0ec61c02904c15f0a3d481e0ff8209032148161ff86730cee0f3a901c23d011e0a52900c103006a0cbc8ce91ffa32a04a23e9c8930fa51f5641987d4a3fb167c2d0871ea2b7175c8ad51fb8f261d2245dc8e511ce22ea8fcc78708151d3606480bf016e1d3402a8028a3ef16d401791c0a3eb022c1a151a58b6a46928f9d1d50f1e1dfa8f8c5810afe11028f7c171025147b604782929023237c40851eb845e47a606e80fa833316ac34b8636832b06541008198a3cf046c27c435187f20d42134c24100ba0b1c13451e586aa456a8f1c09708e947860d681a908e9477e41a880791de201a8eec205042e03ea8edc23123b3057c0cb51d78d8246ba8eac70f0e1a16aa8e9c24104d1474604b8476a2b709048ad51cf87fa10528e6c7110ad21d228e3c19f0a6d470e31e8257057512d62c080e7096946de04b8478a3631c542788546a35f0fe412b863d057607e41a951ad82ba08c41cd8196a3531c2c0d283c2931315f41ff871d0efd2616020842291631a943a341eb8d02046c18041e983d207fc0f5486b8b2a21ac30c48a38b6609423fec5cb009210c23dac09d0b46167c15187af835e00a23d3c2710f4b4504381c0730a2f1fb4269c8e10f69003e867800f1d9a145c26990bf0b7a43442d68fe704fe45043f787a5116217d4381865d0c251e860b680748e0716f486885bf21a61c9c85546ff8e061d9437f4517805e)) (q (ReplayFast.packedGroup 6 0x465444253538db60eb29a3c44d0b8e4d060238430a67f00d499dc129232a0942950c50b1acd314e3b587790e012d06336810909c929de0b9812880ef0ffc20083fd254233ec03b8d3b05fe07ac96c933b0cee353c6658b43159e359c461816d071a4d4a03bccfb268e10041fe8a77062e0c2c9a08ccb1a820ea41d5816d03161b6c6298d5b005e4cfc8a0840307fa01da53bd2a11a8a10041fe8b4307fe2d043b9876b040a08341db83db07b234dc5a58a77054e0a943a4850703c14d4e1d48d40a69f4d0c1d55347a68e359c2dc8cfaa68f33ec9a3850b19954d1e9a38c532542354c08f8213040a10040b8819113ea09245045347823e16b49508205041a100467d85b71ac200ec211849f0946355c0f18c9503822a22950ccfb25424cf62d98d5aa54310041fe934707524a840c58ccb269e33ec01a816d267a04a43e887f104a54d463358690a69f0ffc20080fd02020bf469d52a198a64a846ad534d8b7219ac9a5c691269323349a2c7f504a54a8667d802f1aa610041fe9347075205b49a286db267a100c2d9845504fe221403bc7f30fda1edc8b780770be203ac95053479a824cf41fe934706ea2d629a3d33d15ad4d1699e840107fa2de41d58d4106f20df456853438ed61de437c533da67a33ec9a0d33b1a7610041fe830b062e350466583a90316354c62984551ab54cf699d8d3b267a0ffc20083fd17322b9c1b68d4107524d040c58ccb062e33ea99dc3ff08024cea9a0cc5319f64cfe13f8d5aa67b0ffc20082df1a764cee17f92d90cee332c6b3832f19f54ce61d2814303254cde2008403266b0144132533387ca232296ec20304164b725a7d33316aa0f6c5a7533387be0f945cc5331907e2272997cbfd17da13144e8532d94fa2da41f08b4e8cf719fc33d532b8e121cca994c03504954c9e2df9190a64b08242a55323818208ac0f35321836e1c742a3531f81ae0364014531d80f601e4014531b833a1c241e146c78dae0da21a9c6c702ae0d4a98cc81f10554c5e3fa87e6a62b0dfc0a786c106a54c4e98990db0dca44b2989c6e10dd2437a988c5df1639292e8a88a51146e1494525515196b645446174f0983860714784530f82d2148a08cc6bf0dd9045608c811504354c36275851aa61708941f287870706102a984c9e3097e308a93ac7870e0e153c93a530787fe06ac10d530583560f4a94ec06b25394c0e2b680c725c200a2980c65501ce12da965c15725954bfe18392d922754bf61e292fb905220da97cd1df05714bde4f18c2309862ffa97ac9e31872132c60852f382ae1b1c0fe882306a14bc6099814100514bbe275851ea5cf4b9c0d882fca5db16ec35b52eb808a097a973c1eb25ce0bfa974c121043a072a973c67f0a8d46863b691a106c94b960649212a5c7095416e8368a5c3069c09b81e2a5bf07d41e152dd8192078296dc2df23514b4e0ab92d2a5b3043c17e52d782d2148296ac15f0a414b4e2bc83f70d8e0b7c1a892d1904a2272964d2c9259f13ac3b68546a59b06ac0f240b98ada08240ad81592452031c05c52cb8d8e0d42964c4eb0a8a147c2379160a58f007c0a552c388ce4b0a95ed2bd02f94b160d8821aa5871d8c3b392c18a924afe1059180a57b1f643d852bb8416152295cd16f0b294ade275919aa56b1c6c14f83d2a5170ffc94552b3a36a01f2947c62b251d4ac63ec8839081d4abe2e9843ea55b413c1388ffaa55705740c952a98ad647ea953c40d254b0734951c7df10794a8632c82daa4f3067493c529f834e06a4014527987c249e294ec14f02f94a6e0d681e6a53308a409e920703c14a5e0d3813703c94a563b2876d0e914a4e3e188b68e1f032431a921303ce1d240d4870f25230a8c156528f8e261d22946c6d10efd4a2e38b83d10cf719ec3bf5289845a484a943c5ed250b45bc3f6528380a601fa940c607054549fe38d83d2a4fb151c3b6851ea4f706741ec81cca4af0f9c92b52798e120f128bbc57f22ed49de3c39275881a1ccc09cc8b9106d04be09c812f005149ce2798028a4e304f40ca526f89d64822063c0c7028e078a936c211031d49ae8af8366a4d3189c2d55267817a02cc014526582ba0d92474c03d019514de30787850aaa067c383845b0e6623a429b52638d3a1d0a930c20324bf08440c8525d82ba0d9a92dc05123a549660a8817ca4af1e1c20652518bae10fa925c20b01f549160cf85530e0e14da474c83311d148a6114813d03c548863ba8520a42f0884900c78d081947e60ca815d075547be3888548918320fc46047db8fb620f28f6d1b50101475e16a8084a393190c15d51c78256004405751c18422065a8dac04d009e086a8cec1370051463e3d487e4913707f444d518d803a01f28b8c22924a102e605c8028a27f192433248b18e0e22c25c1c11b0d020c0a3a6c03d0e9906662dd8198942f113491048f786fa475a3d3c02f0f4d23d6294918c91e700b48f748f18062463a477c5b5239123b62dc91b48a2b16d428a48e7848a44fa472c3ff249523862be924491bf0fec90b48d7880648a2467ca17170523261fa91f8918708e490048bf8bf247b2458c577238d228e20b9170912b00d48ce48938b724702442c239114521063c788b0849708e4125440f87ea103a15cc3fb05710a4611e8290852b08f414a4293847a0a4a232c41908c910ae20b842a8863) (ReplayFast.packedGroup 6 0xfaa9d4c65d0bd5118e2998462a74f114c2e380470bd601cc262842ea7371fd4126538f849a1fde3fb86149a8b011c9c740779a8a01dc251877d0ed6199420183fd22f501de03b939aa66f171c32e9336a74b100c1fe82daa66f11142f540779a8a01dc99b91dd08060ff431682daa74701cc90e85eaa743023c2fc84a908c145ee06182da86871f041a14dfd8bee17d46b993811bf945ce1db91648c3712a430d917b22e54e7e2e385eaa73b45ec230539b80ee4cdc3be876b08060ff48ee866505b54cf601a933d18914e663958d3aa72f169415153958202040c680937b1a2d4e4e19282508f63207c3d853918b3e18da9c7c4a9085d04660a88119271b236c0bc538b8b4a1ada9a9c16d26a54e2620083fd269d4e1e12692850bd14e161ff84010806099400f83050b42099a136c2ff05fa168400f826ca707022c056538187fe100c9bfc60901420a8a9bec02f063222129b9c4810c29351603b8d45080610042cb8266a6e31fa43f5824ca5734ae42f65367a50a17aa9b2c5f70fd14d7e00a8422a6ab17e4230533d805e00b466352a1982214a45204d4580ee3514211528782020c6c6a0924711e535062d8831b1a81464e218858b09c938b62188daf89ca359e8ba88489ac316cc94388849ab716e418c82509aaf14a44ee4d4f8ed610043bc83fd1a9d354e03a84d30fda45026a7c3b107521ab437c4d4b82020c5c9aa4d458802100c00a82649a8319ac1f94d378b72394a67dd13517da12fc4e84ccb8ee6083427f8c958a0a151a620c5d700ba09b2565cacb188238e43718e2c98831ba43728e52959736946d586e11b5d0fae2ff91b680ef1dcc10683eb19962b2c6ab80771882122c246847f1ac232546a580970bfe11e4280854698830fac6658077130a0fac66580770a162b2c3b9877d0ed616f46ad86651ac21d0c32e8c41182d01de67d847d00ee00cc64a84a31ac216dc9af8c4122d233ec03b8033192a128c6b0935f1596125c6a5800308fa355c1f58d41199501de23e8acb1aae34dc6b084a3092a32546a5808d00ee1fcc3e080af038a351203bc3eb199633ec03b830704a616e49504d4188c614cc2808d4e9a6f11f45658d5719f601dc1838d37192a125c6a58c411a7716dc12987f7231131065658c411aad34de9af8cfb0b6e2b2c6ab8077060e494c3f791b90c3231063958d44970b01fc596c01d01952b2e1f5850719952a1e3f587f30fde45fc3e091b923261182537c08d0fe61f04057497d8b8e10aa494c53b236d208e07680728e47014c21f46e7811e17e423146dd811a0d0a1f5d37d0dce1fc444f8077060e33ec01a87f30fa604ac39183eb0dba359a1f5c3eb00ee0c1c9b9869307ce351236eccfb006a4df403b83070dba355c37387f30fa604a409587eb10220fac6a981731a820cdc6a28d3b07b20bb433684fd1a9d1c8e67d86dd1aae16e42828d668dbb4df467d803500ee0c1c37387f30fa61b72373ccfb006a4cf467d8077060e094a1f5c3eb1a891b764be812a87e71b8434843eb8dba047c1ff8205041a0ff44118d3b07d632540f081bf15160edc69b82a7104634ec1fe86dd023e081410683eb03c20ffc64a81bf15160edc1dc8401150e0b9c67d8d5b0b6601dc183803504a61fc441783f11252100c53787eb047231041f98d6126be1c8c3f485c30b8a4d921f5c8231a760fac1db8b2c87d71b7403b88231a761b9c6b38cfb1ab616cc183803504a61fc441787eb10224df417683eb0cda070c6a784fd1aad208e4118aca965b0a9469b482399f6356c2d98077060e1b7401a82530fe61f4c9be812b0dce359c67d8d5b0b6601dc18386dd006a094c3f983e110452b2e1ff86e71ace33ec6ad8077066e350413e937e8dcf33ec6ad85b300ee0c1c36e803504a61fc444f87f30fa6047c3429373068a4dec6a7919f037e23b464a82ab1ac11b7603b8ccb0dba0cec6ad86e71ace4dcc19a8d3b1a8a33ec2d98307159634dc1db937105563254019934a95974dcc67d8077060e0a941538c951ac2494c393868d8fe2227c34646e780ee0cec6b386e11aa51b7667d8d5b0b6601dc18383ff0802100c1fe8d4104fa09343f791b9165a0ce46a28d3b170a1b6c37386dd15ca2b2c46783b9076e04ec52e83e11a6e33ec6ad85b318820fcc15393671ac24d7c3094b85970a33ec6ad8d4104fa0ffc9bfc3fd15c92e1603b8b2d067234ec6a08cfb1ab609f46a283fd076e2e143538af907c2297469b8205041a0a9428381e6970b33ec6ad8d4104fa0ff457b4b2d99f6356c6a0827d0ed61de41fe8d670df61b8c57b497d83863512411c7d300ee0c1c67d803526fa04ac094821d047231041ff83f30802100c1fe86ad0d662f6c4be8ba3170a2cb498a819d029e208c0fe80d301a21ea29b9c66b26e634ea9bec1030202353c69d937b87fe10049bcc11b0d020c129bbc5ff0c6d4dd601d8422a6e70ffc20086670cd20c1408d8d4ea6bf17dc9af8d36a6e335846a2877307fe1dac1fe8d670e8a1c9c5d1536fa372184a125c24b26db4d6c056536b8946108a8b2c003000a0a548b282eca6d31c8431b53678c7a4d9615b880f11394b4636093150f124b429b1c3d916a54d8604580aea6bf0ffc20185f30bea0a8c0508d4aa6bb17dc906535b8f7a1fba53dc1e1037e29e653d8a7907b62a0a9acc6e116f14d5e01a93558252))) (q (q (ReplayFast.packedGroup 6 0x8ec02282790bda22843ce84dd186938c62bf8bf49c5b38740008005005631dc2808dc91c2e38ac6ed86690a1e11247164e1d8afe16042e485c71c0335643868dda9bc3215c3e180aa9b23142c66d84ff19d20294103820f03c615f466f853319a6071455e4d578b66472a677c4ff19bd32ee33b810f06720c0a63ec355229d226646a8898885315fc5f9423f847e10a428284ff0a16390c70e8e3119de05c463e8dc91bc2143c6ab8cbb092e3804299940c997708fc27f8e1d1c6210a42858cef02e231f46e48de10a1e1414721857f040e083c65d81e31aef070455d4d57847e13fc70e8e310852142c677817118fa37246f0850f0a0a390c2bf8c0b2812123465d4c1d8092172c21747cf8cd2491c8cf423f847e11f43e78cbb0906123c70093f71ca11f3e11f847d0afa16048f18e0108fe390c27d92a11c62387463e8dc91bc2143ca04423f9c6208fc72b87710ed215fc6ab87cf0946128460e4d578eee1da437c8b5b085108fe21487690eee38c437c8b5b1cae32ec6ab8e310eee1da437c8d77047e38043b8857f0f9e124c24a8c1d9c8639443a1872518611f3e2bf8c0a847f37246f08429047e390c27d8e1d0a1e12a42bf858122a2307211fc08d1b92378420b803b085205b42bf857d0a6638748f385011b2233bc11f831b020200c40e0812b0f961f3c3ce87bd008602ac075807c9aaf1da43bb8e310df231f465d8429043215fc10380fb01da355a950c4290a0e33bc0b88e309aef10a43b487770afa38c437c8c350afe15f42948c288f7f0e4c47a448780a647c2214c4291c3a1efc72b84870c1a35dc70087710ed215f495085071c861d0c2998725186d4a862148e1d2542505410a82071c6206442878dc91bc145b62fa84850a661172214c4870f7e395c2da8d771c0217d420c92a1282a08542bf82070afa479c2808d9119de08fc3358101063613ec7218191090a23bc6e488c5119637848bf87e90fa610a48b681289b9315fc2c093f2890f121ca118cba890f121c3dfd2a1282a08542bf82070b0213fc2858e1d1c62064428793f31bc1121e2438e430a0e50746778e571b921efaa0ecd77090638026e4c1bf1b911efe0188d771c02023405787bf0fa25072243ce571aee38040468487287250dc67781c1015e1efc3e89432a87300c467794379aee3804a0a85011c3a14cc3b487770afa38c437c8c35286b14945fc543380620704a0ec12d065a37226bbd41d1c3a50c46bb850119dd50c62bf857d0b0211d423980230b4a13e26bbc47d285e32ec018942b1aee022c2bf857d283a38748f38d910202124c72181c1015e1efc3e88124a85f15f42c0849723c550b605282aca85715f42c094298142182423d54278cee0c0aa12c49527ed5076a0a8e310a1e507c6f052a19c624a84a0e94150afe1604283850509f6128424f849319de395ca128e1d197639447009427083613742878031011a17d42da8de10e1a10e421d8d5f0b82010c11d918ea84f15fc2be84db0cd638748f38d90a5435074a0a94270a0a4a82a13d42927ee38042c09426a8531dec3b486652852290425e8a4ea85316045235427a84a116c52354258afa2932950c7690eee38c437c92a0a83b5094a0e8a52a84b390c2be941d2832081c1078dc903ce1caca11c2ab1ca150862bf857d23cd507e2bf857d0b0210e421d859f003a11eaa0ed41d0ee21da42858746a83b37247218207041e33bc0f281c313dd506e3b887690d661d1a923d2470d2550664f78a4d0aa6294aa0bc14903c950262bf857d1852160460d8c0b23c65022a0ad4112827504c3bd87690c5a1992a09d41105b2504a97cc0d50c864be2a09c57f13ba15fc2c08c1b097e302a954c635255150462bf8581281f306c61684c117e550362bf857d1851502e3c68408a813116c700540782721cc2a01c57f280650162928b16a80738c42298c70a2a31b6c2bf9150a8030d541d453ff85aa0eca9fec34905d54fee1978250a7f332843868c96a7ef15f42c093f58bfe11ca9f9c05308754fc638e81b707a5288e1f383e11445494602e9250a7df1e54380524b83fe492a6abcd5713c50fce2d883f289cb1f4c43681290a5213929b4c65926d1118e046848708c520a641483c2a7db16442734a87891202342fa8a86a7d721b440b53e98f2a1be49f3c7750cc94f96370852ca7c70cb40df919ea7c30ca40df919704a54f7e3048478a7bb16bc99b93dba50a45029ecc48f0cba1852058c48f01da02c29ebc08d091202b29b9c5f50cba4dca9e5c08d0bea4f2a9eac5c7089a011c2174d458b8e11346a253d3865a46cc0df88cb0fa6467a9e8c35504d54f3e3898744a5d7172497553cd8b8e11342f653a988a64ea29e5c48908c14f261aa8300a3ff47fc92953c782e2230a358c6b10e894c3e36c930ea2d302342fa848922d211829e2c29d03660f32176c10906220bb49ded3bd04a54f0e01a83b702020a54400917d102a1fac176858704a54f062958ac0a77f4edc37653bd90221faa953c221254d096e084866d09cd096603b823b07fe100c12d82590fce1e742f9808905454eee0b88074a773004417653b7907e23729dac89f116524a624d8928a7671e2c37688dd107e103a9d8c78b081d4ebe1558744970b00dc5c253ad8032008c06553ab87fe100433b833705fd46ce33491b2893b1b8c34843eb893a) (ReplayFast.packedGroup 6 0x1ba451d43eba88601842e385c9042a1da4103877707d6047c0b8819110da390c37c86e1140921b61f585c50cee21b41948ccc90db17242e385c5060e17042bf858110da3524631c3550602007c9e843eba88611542e385c9191a0fac6318d3f8a16390a631cccd005e364464694430b06162c37091410fe2227ca208c62987f15fc2c08c3e9a7317141928ccc8b8b171c2e485c5233d205e13f82508f530d241aa8d8102020baa2e2cd390b8e172440b8e430dc217143bb87690df21ea4646814314a11ea669c85c70b92205c72186e10b8a1ddc3b486f90f52170408f8a51042a081c0c883971b9248b46a44d398f52171c2e485c11a7e05c469c86df1afb37246a48d4380a24f4269fc5c90b8e1ddc3b488170df2390c37084dd191a041c283942f1c3a50749234d398b8e172440b8e430dc2160c2c58691118a20442e081710dbe37246a48d81245a04049fe48178b8e172440b84ff0fc9205e3d485c70b92160c2c585c1102e33346778103006a05c436f8dc91a9248b41a483551b024ef41754817902e34e466644d389a61f3269cc5c90b8e1b7c22a8583005e09fc12887f30fa61edc03a800d1a71205e3d485c70b92162c2e08dc91a9248b402893d106923604666810905d6205c3e98d3999de33ce01a812898ab36cc436c70d1a8d1ea62e485c718aa1f942c7886d199a09f464684dd020e160c2c5942f248e142c72187a9118a233443287f504a20014273853318c7141c70e4c5590da14046464c3f9b021c3469f486d842a081c08f81930b8e17248cf858f02e61ddc3b487010dd229423f2c57f0b0235443868dd28f53160c2c5849c8dbf15fc2c08c630e1a31522e2c6850b8e17243b487770df24d648cf458f8afe16046cf870d1a85163613f937c87d704146778c8d09ba08fc2be85c10b1e16342e485c7199a390c08383eb248e17146a48d3f23e2010c02992a118aa00bc9be87eb055234e4047879d021214046a845c5847e15fc2c0870d0552171c6c083190afa0fac923858b0b1235ac0478db3076e0a548b2917d0fd6224a083c57f0b024fe2082c4dd047e15fc2c087e50b92171c9fc823f0fca172467785c71c8617142e1858b0b1a17042c48cf3191a15f41f59247055216cc11c833528421dc4107857507a64b641aa8c3f1aa2352469c8d4723e2023c195804300a64a8462a824d005e1fac3f987f10f5245f43db889f020a041c901829300ea01cc1de80cd04461f8c44e86df0d211f9611f8cf30b66323419a810f284233bc26e857d247a3314712803d07d638349b58d6904e650540a581df1c9614cc15494211c4a106c11c8771041e35f41e985f90606199c3f487e50fd621b48a0800509cd505613985b302da062c643802f280701146a9536b866a1dc4107835505520f4c96c47b3a2ce1eca950c27304fe315291ec2ab19de137411f87690eee1be465886e117fd33ce26e82ab192533362bf858119992fae5f58dd69857143c6154cef8a16323266dc18b01ea48f2667c5bd007e4daa646c4dd191a333c1558cf2999f13746468ccf285e336a667c23f2542332411c8cef047e16cc667941519f2512c20c859522de1974a0185e6a89b15f42c0809708f5333e2fa85f719b650ac66752a1a5423392677ccef0c1a1374646823f0ef61da42be850519d250bc66d85330cca1974619544b8afe15f4334866b19be479c66854499142179a5f7c5811c4237c46e9865d09522fba9b2c23d0b5e4d92a23ce5d1c961cac6e654459c0e14cc71054438b92171c8cf54418e4a1a2aa1fc6690d2136462bf85810b92171c6c8543d8046052aa1dc35504c91e9e02287a6a62f4c5c2c944dd89ba50aca16942509b94d9e9b39140a8730cac6ab5437821e052a60ec4a9183950d625488ad22fe4f2aa19cdc91a21164e2d985929c6316cc8a04d919bca1c346b2461b888a186a26fc18b00f9137626e850709bd33362e485c7189b33f43868d1089bf137426f823f0ed21ddc626850519f2339437c86e109f638c42878cde989b112467244df99b61374052823f0432081c66a8d911b92313426f8cf3093e03ec076848313ad137e2c0857f0e1a33346e48c4d008a09e401584fb19be08ec0468419282a16bc2fa84df11424ea226fc79d09be1fa2a01c6e119c9364611f87690eee15f4672850519f21be43708c3489bb364426e9402a82b15fc2c085c90b8e33343868cd4a80733e411f87690eee339437c86e117fe4a8622a8449189a372466a4beb8afa160422284a917d513766c884dd2542500c280823f0ed21ddc37c9415283b1404a0e853317fe1154224942398da37246e9541d8afa30d2a0ac57d1c2614cc61a540389ba36449508501047e50543708e130a66029410c82070afa1604a018beb0952375c6e48c7101f603b44e75403847e1794a018dc9088a375aa0ac57f0afa38f47128533286a30a2a06d40d0dc61b846d3540d9c7a1ba46d852a1847e3834a0692a10dc237daa06c76928131ddc37c52a1847e37dc2278bfea48f15fc2c085c90b8e35343868dcea33f15fc2c08d550e1a375a72bc0390316394602880829c8715fc2c08d690e1a37aa716c10f060513766c8823f1bf6392c0468e2d047e392c2d887690eee140470b86f91c561b8426e8455089231dc6e48dda89bb387420c857f0afa1604718850f1bb61c346e48d5918ee)) (q (ReplayFast.packedGroup 6 0x402a8c5c6c123164a72a33c7830d121bb2a32c017003a020aa31c14f11355186028804f06d145a63449168a8bf109c289545d821e0c02a2dc10d0295516690e8072a24f1b8c893545782860d1aa2ac6c10de1226644c86f0a8a71a241c290b2a8a3044c18047b38f6601caa27c22b03c15136029843ca89704046a4474d84821d329c7c5b7271d0bb633682eca3ff00cc8ff53c386264f0a08cc52902314bce2bc92f2893b16c424e5247844e491a9b9c5b726e5510e01993dca75316bc9d451b3865a46ca9e9c5b527a502c601580b0a7b316bc9ec4d4b806a352a94ec223253902e610080b8a33f045c8cf48178b66205a9f1c03322812fd601a8bf4a66f00c49f1531b8b5e4cda975c5af26e5031e2b680c6a3870fec8e1525784f24baa92ac3e12635357e1109256917f08f445f4895847222524bdc79324a925b63868d5e924b25ec492896d07b224c2492c3db07ce24924bdc96512f60f844934fff889e11147ff5441811650762fb82928a7714ec23c541588d6038425952d78db24b5a9f0c56327c14ff63608350a7f30a5c9f853e189d64fb29b5d3e117f14cbe9b5932ea7db06b42a353e193be130c60f53bd86460c9c74e537d80b610ea9b8c2090402078a9b5d36b09861334610536b93b213044f0533b80ae086a89ad13513ae130c6035317a62e278426389d6a62f13342648c0ea58b2f2c2618bbca4f749ec7c183111ec149ee19483131fb1491e20391df11bd48f611580d90435480e1cc8266a003111c800425d8b9209728f8d1f121420cbc7c251f186320c5c7dc4dab80ee09cc1378daaa33f083c10691978cf60c0a0bcc22502f1459612085d723a9390e44688689c3b15e46174dcf87ae0f64540433385be0cca6cec64d0b55364604f853f08f135f63b3876f0e8535de3c786f89ad708bc470931d0afa4b126b4c22d239d359635686fe9aab088493d4c09890212a46044d5189f638aa6a6c035065e1f3a6a4c66b05d52fae197831b1a051b7e0838207041e2fac36f8cb109ba047c28281e309ba38ac0e08d3f888a2aaa36fc4ff0dbe34fc2828e169a7f142c083850f0a0a32340838beb08921b7c2bf8207041e32d40f18aa7037e370a5f7d3f7091e391a36fc107089235242a6810708922fac27f870d040e083c65584dd0382047c0f18bef00a200ec36f816d01051b7e5f584ff195613740e080310e1a34fc3e887f11a361b7c6ab4bef823e0854103819118da05c44f64beb89fe041c5f59327285e128c3bd87690cca11242128bef1a93143c2144beb820e10942828e2b285e37dc27f8e130a6650bc5f58df69a8f0cdc1804d43820604046c34d3f825a049418380fd0202325c6c38d1b0cee0c0419183551b4534e61cd8192992f15fc2be867509f1313633b86b6987f00d48cb825098330c5c62d4bf5864609425f8c03700a203d403e470d8e1a3552231c53327da118a386c10708921c342bf858109ba323464b8501285e35446a6850f09522fa23f2c55315751c363f2810708921da42bf87770a0a1be43868bf509f6143c6a847e5820e112408f857f040e083c6ac8bf11ad21f9427f8c9703c635440e0850f154d2fc622487690eee1a1437086f917fd1f96a178d4d0afe15f42828d5909fe3544287853317e11c366b486e11aa91b7e19783291b9a1b7c19183291b3a041c18b8329060e1dc410784ff0a0a1c3433b8d4700a20d5417f8265057e0f4a386c11f0afe081c1078d8d1b0e143c3868d83285e078c6bb8c9c8e1b15fc2be85810a6612a460c46df865236f2083c1070551121e1ec812a855315fc2c08c4c820f30fc64681070a021f92083cc3f09ba041c24386df005e16cc11c83eb083634e472186690e1a4c5c2f9944d0552373a386cc3f09ba041c2bf85810e1a0aac69c8e430cd2106c61f84dd020e121c36f802f0b6608e41f58d65262e17cc2fa944d1a9934e66778c3f987e467a2c9c02f0b2531561aa83aa987f121c36f802f04fe16cc2bf858102e2352c61f94210fca040c99d832918a929de8ca8cf28b8b00bc45587f50b25121e6e48db31b9229dc0838d11090e16842d985c494ef37246a4886d80a233322e2c4dd0b8a1ea601a93e08b8b15fc2be80fd020613e43f242a98bf217d46b582a91bc9163e2f28690890f121c68885c5187e35f42c784871a921ea46a1832510d91ea62e28c3f1afa163c13e85b3047250843f2841b090e0fac69c8d6b0f52041ca178dcf0bf229dc646850b1c8619a49b847a98b8a30fc6be858f04fa16cca1087e509ba00cc3d44d398b8a30fc2438d4900a2090453b84dd191a041c01c810f012a00a253bc5c5187e50843f28d7d0b1e00d413e85b30f5309443f987d3233e040c53b45c5890e352402882150eee0b742e2836504d517162438d49245a496c68885c50b660c5c1578d4900a20afc6b587a9020e333601b80f501011ea601a808b04a61fac8be8811052616443d445c59a9213746468cdb020d0fae2e085c90b8e17141f586df090e38746468ccd1a72364461f4d398b8217242e383eb0dbe121c70e8c8d1afa163c69c8d3e9c3b17242e383eb0dbe17142e08d49199a350e18b8323187e350c2c743eb87d609fc6664d91863234fa1f5c5c90b8e0fac61f85c5199a0c5c18c886d9a7e32321f5d44308aa01842e385c9042a1da4103877707d6163c0cb870102ea) (q (ReplayFast.packedGroup 6 0x3f4c1688635275e14ec8f595988a7718d431885fb05aa0ec435982d5275e1dbc3b387750e8e56643289597048209a6134957b06aa3674a7a801d0a761a0aacccb03226e2c72acbd53b0eea19448f583b106d20bcc12285aaab2b17d42fb9070ab27050c0ca4ea79dea3a9c1398e949e93123c2408f48984712f46114b49a3ea2d24a20557daafa419480a82711df555f6abe8e9b04e63ab2abec27f2af956467668453219d563e4609542ab1b2f541be8b80ab172bcc5708379163d56262608b12a6ab023c9aa55879d523a5c1398ef89e533c641388f288f6701143d94e639cc609cc73655859e3209e47885583a02209e47e4558184c20ec228bc517076155fe4fd8b0f07222bba7e2d00304f23f12abecfcd04f240529d7c6b30ede1d9c9d7451786aa0d12038c02f00e2145c12955658e8a14143a4555faaca557c2dc8fc18b6644b2751cfc11d463a6474282771d153a8e751827d04de3aaa751cea31da13f067e0828104ea09ec7e54fc1aafa3f0413c8feaaafb09fc138903eaaf717448e94ea384e63a8aabcc2731ac155961389564aaef19ac34955759d6e09cc74f55738cd21a4aab8d5711dc23a341398ea4aae355c47fc82791f8555c6138827f2099557e138955eaadf0cec0c8556d8bc21bbaaaac3d92aa944ce8998be0aad72bcc53283d915d155a64c08983098e266aa02d405163d559e32691b729e9408e500852b163d3f4e3538d76982b17942f18c149f7b3f4c13c827f1f793f4e7e98271204555960228702aabf0114aaf5563a246114c77b55618b6e16bc805555f8b6e1c0aaaecf6102de3f9a381c02f0e060942aadd15d032d092e045824aaa6f19745f154efaa6e53baaaccbd31786555e2638bbcaaab067495355539e76120c8625551a1c243ec87e8f4128863fd2377c78b0dde103aaa7c225146d44ce8998bfc9aab2aac6aa8ba4a91b2ef4a468bd2aa9b16cca3d554b8f1a103aaa4c5211495551e360834eaa8b2e541bb8a4eaa871e3432f554182e23e22a9fc6a70df548063c6865f11824802a9ec4531cd154ee100821101f554e62ef865eaa6f089411089eeaa6b54d41ed83e7151d54d65da83d9158554ce9778572aa6330e461184c117fd54bea9783db07ce2a4aa97cac907b22ee2a6bc8dd107e535a40ec81d27f954b63be877b0c060a8ca818099043520b61fb86c106e60b7c44e8825105a54ae9fe952983e60f0aa93c5610e851bbe9db86eeaa4b05240f448298292530a40ec82910392a8e1ee83df1545542e3c5950aaa47202c4105521806e032a0e8c12103a126ae1ed83e71355547e25f8c20aa3b17ec31b50819f12420418b8fe0aa371a8419f551983560f4234fc5fb0c6216aa0bfc76f0d3e18ac0bf9240a9c30bbca7083d0aa2f00dc03f5515886a017a962d2c51395544e00d802501952cb600a8b2caa230f7c54652638ede1d9c931550fa50a0932a86d0fb088a4382a85c78317ad52be01994ae948f28dc2608a46aa130f745cc509d85de4f127dacfb520220c5c84e5507853a028aa82c78d0815540e04e94f0aa03168c2d38656a9ff1e2c20554fd953a2e741f08bd6a9f70f6c54654f98b9e1102a7bc677060153d606e84b2a9e71e2c5e947a5805e1e92773d4f308a6111477354f39dea111c8875481a902402aa78c60305452f6696b8a4a973f173c21c4a9f97b22a7c1f08b9ea95342cc7c4831b21014436a548a409de7443488f844d1de52e1e0a8814f170d1a7e34f9238952b0f5c1f183e51529414e2e49052a9df28ac10e8a9c83a30f8ca6b92a303a153b62aa8553181953ae3578d7ca8a70f94a2954e984420f8ca6b92a3038d539e1f183e5158d11de3008476a9cb024c048821aa9c70b7c96554e184120d92890c6e32241537e2af8542a94b048410e87830d1252929c6d38d0de152ee2b194baa9bb1acc3a254db84ae3aaaa6cc131027e4c7aa6bc22107c6102aa59c397296553562d085a50cad52960a786c12949534e1c18b78a9a30d941b1816523a54efe3b787670c5215ac3a1530b87224c2c34493bea99f13b428f54cd89e2119c2a154cb807a052aa64c1ab298f0bbc1e854c58182530e2b681e8a98309041228362a97f00bc38185929b3b19446ce54bd85ee0f42a5dc4f127d952e628f851b02ce10f2a5bc2450d0216aaa5ac2f306c952ce1799264a9630c6c7ec54af8b6e4502a56c1711eb152ae8b085208de713b490446ef8de61d4437754a997c214ac60854a7820630faa52d38d0dd9528e0b48368a9431d9c3ba86f8a93b0e7437d548f844626da8f8d1f1291e527480b549f80a612caa4ec31b065e3f72a4dc2ef068951565fe852b18711e7e3cf817c91b7053c1bf88db28a952661779224a92f08241b45495829e4ff2a49c0150879524635f8512a91f47c47b15459808e51649cf548d89822f2a46dc8db02f9522e395872721b1522677d8eef091239b2a43c02f0b2611340238702a90b05f446d86eca90705a41b3536fa6de1fbaa40cfb1062e4262a3fc22107ce2322440c881106d51f62b69228a8f700cc9c1935b228151e60908176839f073c0f681d08d6300d48a0417f8ede1d9c358417b82fe07bc0bd547794622eec1c88be4a8eb01641355473874e02127ffcfff201551c65c18368a8df013c291546d95a627e40908a5ea8d713bc014546980ba474a94ece9508a6) (ReplayFast.packedGroup 6 0x557c3f58d5d1086474c3878043085939562ab87ea9c8709f49c94e3ba2c21472711c57927c9382e19788169bd315dc2b48c0c9af315ec2bb96109a670a946bc442d885a377a2c7c32f0b1e2212270c6690aee15e42704cf78aee15e433484e91c861382274c57709d1330e3f591408aaf19a42bb85790aad321604b80288aaf219427044e98e4a155a12dd60b09d211f412d8cf71bd2321471d8d331c46382c8c88e551985382e70584e89a6715e40b8852f1a66392643288749c1716642de8e5b091e122c2408cc31c9224a47054e5589d2123427d8e489bd313a423e9375007613a423e85990b7a396c247848b0902330c7248e0b012e46dc2b180f5019522260488097230113a6b05825b19ee222464284e910be21ec6f4445d8af615dc2fa845c9bd315e471d81710a5d13a672a8889190a582c2bd84cf09a219742744889ac16222442c88431bd2217c43d803b0af25824041497d8af615e44be561580760202444ce552c1615ec267803b04b633dc32e88891cb5584e13e8bf4ac23023422f560f8af6217c26ac4d501d60202b05d60f1c7534ce2bb85790206138a444c57b0aee16f466784231986127c24a8e491c160704046855908be45fc444425b84b63952274ce5b01da0aac661425bac16096c70584e910ea21643f5857b0af238ec227852d099e17742f0865d1cb634cc15593e3198513a62bd85770af245fc432845d08be164400884e90a02388a12dc50704b558360888028a68f210c9a353698aee303212dc50104b64c8471d85771caa113c5fc48678d9a482212dc5011c4638ec4338e5b26d2125c661825b2c1a583e2278e54ac1b582c2bd84cf0cba395212dc85910c621943fa825b060e494c69953699c76582c72a8d99889e2f82433c5bd092a2612333c57b0aee219c434885b111a133c9b4855684b715dc2bc84e309c2096c07e866706063662b05d60d2c16330ab06c48d0a0e3922b05c507055639242458e5aac1305b42978e3a9bd315ec2bc804300a610b46f456078cda0baa90dc0792435581639385b50c25580e67d8be0ac034dfc8c055ff88021b3c3bf52698c3e49a28c5c52b23151efe11180690f7d4f7e05093deabfb0174afe49b1936201ac4f949bd941a01a44de55fd8bae10f24d2c06f00da2692afdc6d50a4157e633d82fea69716e49a555f794be01a44f6467d8cfa19e43bf55f58da21dfc33e8522939b28c44e6806915f5533633986710efd472638a94cc9b4f03548e44da59b4e369410d46c98d961b242d555f38f2e0e8c6b44513884a144aaf8c39f24b957be36686f8abdb4f5c42693caa923054429494908fb71f6caa555eb8ea2103aaf4c02508f1579e3668520abcb0f9c95352d386da4b4aaf1c5d30efd576e5a795daabc3481c0f14ad98bbe2b62aefc24105995776113840cabb72f041eb8ba6abb305740c75195a32a048a378c5df0de1575e09e81e4abab02040268053096d574e21c843f00ae4602ae8c053010155b61c7956caa5318d43a5481d874235a20f6c1ef03da20721a8c839106a207c413952906a1573e3b1876d0df9573635295cb8ade1d2aae4c24910d551c60b492d723361c3ca3855c78db60ebaae2c2310829570e359874aab830ecc8d54d778d4a35daadfc15d076556f61d98364825b1b7c11f4127825a0014093553587b6296a5e6cae714be0f645764b9b871a0dd450e4a9b95362e6c1f08bcc95cb297457c83e115c92b1e1ed8ac6a9fb54d4a7e55bb953a2f5c2a98bd0ab7330cc61d8553157d56de58d8b210aa62992a79cc01177a0f9c5554d4d8b7235328d9c5b523654f4e01893d2a99f1b44a6754bb8f1253caa4ac37f2929205e0178816a9671b4ca5954838e2a52ea379c6d10de551a636c94828e1f175ca3444e5820613922b8c5710e1d51be029946eab3f567cadb837d071e2df2a02d405160556de5c58375177d56d62f085e517f955feabf827d04ee3f1aabfd00b04de41725e3c48f09023cca521d57f2b6a290c5e355b5871e0e4c51455b38a0e0d1aad8c03304e6092aad7c27704fa3f22821d04304e63fba81ed03d21aa09cc7f44a43871a290aad6c019003e020aad4c99d123614a44c8426984d256a2ad5c4bd1315565e14287f9107156368278ffb04e6441a134c2690c6a18c49ba5587803600840415137830a086a83ed54d20f9412687d904904e63fd225dd1370976303aac1c4c7163912ee89b84bb184154060be94dd8fb6101aa6cc0512af552d61048546a75f19a47ce5051a21241441398ffc8157070409580110155408e8118b0284d30b6413451eb871e29427e9ce6b1fa6071413f95849fa755c473e8f29037e3d8c5cbc2711ee51a7eac68375071e2e5a134d3af04d20b44117953b23d603ec0c8950129b1195e1ec8ba88a77561cac1827f04e2417a134c76f0ece537429d8269275e1dd4a9d82d11d4609042e895a7296a1a7a134c76f0ece1acc3a382d50eea3f4c1d886350c6217ec9d782d104d2195c2e792d7149656aa134d597048209a2ad5c6572266173c77342698ede1dd432882692b2d56a63b7876729b9569e2e88266ab1f563caa555a597020dec51555a3a0923b741388ff4ab4340d476282711fc1567e5768b0706f22b7aacecaed160e0e444fc453b8d661d9c3b7853b068e141c3a3453b8ede1d9c29d94dcab370bbc921453b8eea))))) (q (q (q (ReplayFast.packedGroup 6 0x30a43b786491b3a30b427884c70a86163e2af8c0a8b1b1c5438c85aa8ab319248c045578b721ca419595728a5b131c2648c2d05b22772274c75d03e207ec3aa938c89af037425b44d58eea12ac29144d1857e1c3a232c2d10e1d117612d84650cba117426b84d109d213ec26a44e989ae371a26ac5b11c5221846ec44d188ba135c12d846509a213a426a44d7888a113c6ea44d1891633dc708844f0aad117612d84650cba15ec2bc84d108ba13542458cf71c22113c37084cf10ba14b222ec4d108ca10b412d84e908a6113c26b8e1108fa124c6fa84e122d61172274c46504b613a4708850719c6138443288c5236636ea274c25b0dc2119432e85b11c4621d443d887710ca229c46384e10bce162c283869119ba0cbc68c44d59c52113c5ee44d184b6119432e857b09a2113c6b18465091e122c26a84fb1965135623e842d2321134623284d50916134226ac4d5195e134412d8465007e19742d8842d0e4a16346fa84970845135612d84650cba15ec2ac8c6f0076014c27d8e2909d2222c42d84d48ab3096c232858f10be223c27484d189f638a2232c4d108fa096c2bb84650b5a128c24f8495195e38a46fa8d7910a645d4447855909c20704708850119c5163e2bd858e8b5b119471a458f88a63202232c4d10b1e113c12d8e2310ea21e48bf8865111a138470f85ad197a125c70284651a6516b623e85771af238142498e450a0215640e08cf08b1f113c23e825b0aee128c24f84951c4621d443c917f10ca2234270858f1af237e46f785590a02070466c458f90b23292268c58f09a2096c21685ad09f6199c711887510ca13848c88ca88b5b16b443e492981ca00a243ec42d10fa2614286487d84b624a4711887d0fea10b42809191191631147058c90925310b4333d191195d134626885ad885a4dd22abc55710ea388c6ea85ad1c21155e421886512fa13846e844d18b1e24a4216825b0af6155c283850117ba12349b48c750cce13846358e1101da388c268885d90ba21e263ac5fd0bfe150a5eece291c2a388c72484e08aaf163c12d8bdd0aae31d47118e291a3e338c27d8e0b1caa384263ac87510fa21943fa84e118ea13ec6738e0b1a4931d666e8e0b1a31155e6378c751c4613ec43a855718d52f762a6848d17ba143264cc5ff0b552f762bb857917b9320607684d0925338d4216892926ea3202494c25b0b1e15e4370852d10ea21942708e1f10fa1fd42808cf11c1634b242cc465054e326242ac6610efd1f56019889288cb15ec2bb808f0bf211922d6c97d109245d4270458f885a114c22784d68ab70c9c24e44d7a6ea31ba216c25b0b7a10b426b8e4f089e38d226bc5ad0b2e156c6958e2f08a2110c63d8ddf0e461074717857709ae386c27d84eb1c82122c60644d78cd2135c2708e4110de219428387d5118a33b401a832f02061a4429581288b1b17d422e88550c21156e32e844f08a611142ad842118de3754708805309f638a424584e9111e583a2adc5ad0cd2113c68f84e10b1a21bc43285070fea23142ad8ce28b1b113c26b8e288ab700d42c744d7891633da216c5990b5a096c216855b0b1a19746ae88591b96378c4948d13236e342c2b18dcb1a26025c01f857b01960a940758cff09ae17dc42d88af2c0924a62d6858d1bc609fc2c9858d0cba372c2ad85ad0fd61fbc3f68865237245bc2f885eb0dc216246fa8599125258142708db49bc719746e38d2504fe164c3f787ed237245bc2f585892c0a37026e5c57b09021174267885b109d371e32e857b09161c94267885b115e185a42cc65d0af611f42508497099e216442f917f111e11742748df89ac7133c42f887b1c45357612d842d1aba358c37085bd1b8e35d45ff4dc78af615e460d8e1d1b5b19246c9c7950cc935d63ca95ee9ac7096c216858d0cba2ff26aecd1f0b32156c2c6865d007e31bc07a8d5d17c2122c2408e291bea025c4948dbb0196384439381bb03be35346714d5d8af611f424b84cf1bea21648bf845c97bf1924aea486380a6020a2c6c5bd1a5a156c2cd85ad1c6a00fc3708e2310ea21f443d88430fea229c4be8de317be33c4431802f04fe163472185ed1b2636b42e4915506aa358a5efc03f065e205c431cc8101ea57422adc5bd0af6156c6968c910cba123c267885910be45fc4478d791a262f8424984e91a49156e2ad85bd197a15dc2bc841d10c621942708ca909f632cc2458bdd97ba13ac5ef48638af221d49f28cae90c3171c4be86e1108651222adc5bd0b5a156c430848d1c8a218c8e5832f0a0e33c2431c5ad0ab621842de848d1c8a1fac43284fb09c2387a430c5bd0b5a156c2bd88630fd61fcc421886112fa13446f180eb01da320465cc03b2ba1218e2d6855b0b7a50e46e5455b8af6197424784cf10c6216c43087f5115e22a492986150c2e162434485e6885b10b465c841d0b7a393c2478be0885b16f472785ad04b610b423e84a1092e39046ff872508ba45fc4569188885b34ac2de8e4f0b3216b412d842d037635746ba855b1c8135d66f48dc70e4e304a2adc5770e4a156c44788b3054a18642fb8d749abb06ec24584811c8237fc49481df1c3633b46e387271a9910b601f8d2b0b7a393c2cb825b0af615dc2168089012e37fc2fa848108ca45fc45691a51b8d10b6727857b0af2032c07582d101ea371c63d832b23ee) (ReplayFast.packedGroup 6 0x11c646388eb00ae15dc2ba8471132e12bc26a843309562fe42d686d10b1e16ac2348c0d098e44fc61944d591d6015c27f845e895f15dc238899711d6015c2c784af0e3212c433a8d9c895f11c4257857711d6015c342875d0aea07c40fd875517f21354350869d0d3219d433886f316ea30dc61a8a4d0a564c2c1c58bd1290a0ff422988790efd1356238858f0aee265c6ce84710aee23ac5fc8433132e015c8c080dd13be13242668c0d186622342d5861d227d12be47580570eda1dbc8c0821109fe147a238c8eb08e213ac348447191d6119c238820b095e4b3c43e447188ce11c4475805710c21354339898917ba015a26ac57500ae23ac26a886108e22e445eec5bf0b552e4623389898036167421144d58cea151c104820d09aa5332475c0570aee15d42bc8c291322231c4758c310d3a1c443578d9d258211c42d58989096e174c665877e931315e402b88eb186215dc61488c70e22082c27f854691d715e446388eb185a25f62bb8579185225f42338c0b098e2fca4bec5770af230a45ee805691d7231c2bc85771852015c3ac81f703e21d544be8abb035a23ac0a481e50aee15e46148203045645644ee8c0b09922fca475c9910c922234a4181ad188a1c843428b710d6e1b2c4c4913f175618341ef872f11c623ac413883f0786103416f8bcf1722312e1ce8d68988b16342d584710a9125f6463857912fa15e42bb8c2900ae37042aa8c0b08ce2f7627f869092fb0f9c16b8bce918f141402b48a7836e1c741e8488f874e48620e8c38303a122362dd86649117103c9db86ea90fb037410b82110aea1dfc43e843310f6163c2c6487d8a461504258487b93062604264890c90d326dc2658b1c90c3194421984b690b3126442f46d18b7632622d6d4cd0cea19c4109851e8b1f16fc02b44f7874e0b6a22ec767096110b60d8802884b70e940ca405784b610b42bd857900ae306c4c58bed08ba13dc2c793750abe13ac36a84e98b1a13a42d5846d0a85163e2c7844308a231822c7cdd5088e31ba27bc57b00ae11742bc8c1b261a096a274c4f70b5911762bd805717da262c2bc8c1b08ba13a42c785ad8da252e222ec25b08ba10b436a8e2f08a231ec9ba803b0abe4bbc10492c88b1f15ec02b898b0af2306c12d842d087a16342d5801509d2108c23694de89d313ac12d405784b613a427580568a5b57ec2d5405788ba38bc12d852d08ce15e45f984e908a2015c27d871480af096c29684670af22fcc4c884e908ba10b42c7843f00ae16b22c7c651086e460463d80e1007649ca296c5790a5a2fca274c25b0af213a45f9858f08ce14b62968c0a8b1f15e42748bf304b610b42c7854b041616b62d691808b1f096c348857909d22fcc3b7918101ba2774264858e89d3096c22f84e90eea1dbc25593250a3d13a622f843304b610b442c82112302119c43084e90b19218612d885904224604233845d085a38bc2119375003631ec228846717c2057c51b886123224dd49f0953b155627440538caf191605c4622485988be10cc12d842d0a3e1db436884e1230211c423385ab09d3006c21144e1841612b42a5425b88ba10b42bd85770af221646148c1f132e096c22f843317f221a427084e90a3e03743b286d113be16ac26484cd181a30cc310866490d3216422e87750ece1be443c44e98aee21642bc8c290af6307c22f8bf90866096c4cb845d085a4604270851f0eca1b442d584690bfe30342638665186513862bb89970af230a42bd8c1f08662fe42ba821302be14648f98a4d10d230d222fc51d0a3608443ba84b684b7096c21688590aee30dc2bc8c2923362e4c2bd8c1f08ba2fe422f8c350d122dd4274850d09c24dd401d84930e3221e48c080dd2ba121e62bb8c3517f215e4614877524122934434c52b1c5d138612d842d10b215dc61b845d0af230a48cd8b9317f2117c61a868916ea13a4286857b183e13846068573232213244ef885d845647a2270c8590a1a124c27044e98aee047c0a18a4d06fe13a2270c57708be30d45fc88590af230a48cd8b930af6307c22e87550a1a1284270851f0eea460410180dd0322277c526837f231513862bb8bf90af230a40af953b10b9117e2bb85791852216421686cd0a3e117c08f850d10d2124c27048698aee2fe4606919126ea1324a9d89de88bf21642bb857918521b3428f8bf9132e15ec60f842d08be114427088610a1a312c249937490c32614020846b22c113862bb8579185215ec60f88590d9a147c10891810ece57ba22fc57710b215e461486cd0a3e265c2bd8c1f085a096c7088ce309c221a4428857b0aee261420f847d22c20224235845f1be9217eaf485aa89d314ac274485d88ba38bc2288443083e31ec9418dde90b315ec2bb85791852307c5fc8859086a217406e80e113be13246068577132e15e4614841f28d521762bb8bf910ba303426384c918660b644ef485d8af615dc60f885d230215e461488590866265c216846909da16aa42ec5770af230a44cb857b183e10b442e48598aee2fe44cb857b183e15e4614842d10b212dc42ec4ed1b3921662bb89970af6307c2bc8c29085a084406e95fb0a42277c3ba86d1099212c42d584691819214e23485aa8e3312c425987750422148a38ac4b109661dbc95d46918a8615143b792be8ccf2a1c92945ad8af226442bd8c1b0aee)) (q (ReplayFast.packedGroup 6 0x232c2ab8e3927563694137932890ef36e42828e390b1e36249bd8e0f060e21dc71987270a0e338468e886f8cd221ba43bcccf0a0a38e42c78d8926f6383c656850719c200c499b87d10fe2224c68e486f8b7200d49a486928b1f347416e885310ee389c1028db910de35b41db83ff041a100c67081e50386163c53648778a16389c3b58db910de35b41db877307fe38e43a38729176921be4378033054a32b2437c40307fe4dfc6f982a71c6636e416e83072732389c429c5050a0e0d12424c5011c1d21162bf928c905b19ec182482b8b3618da0d8c1b109e61512410c2c523a5206601c960c8c3317d42408618900b0fe40a787e28fcf081410981908f9b08241e847bd8f0e067c2a992a68ebf1b4c1b3836905e60eca3adc3d9242e067497e47558e2e52f215ec71323f50ade31e82570eaa0ada0fcc257069a0d3c0fc875b0579004e1ef80128ebb1e5c6254759835a15a48e682ab03cd1d56a91834e850b01a42f08257262a0a143fd88208ccf16dc33347318b3e169418194d08e33246401446ed8bc20a120bdc17b044a4ac2368c1092c0d1a463ba94d906cd19d62ff84788ce328a45bf837116ad19be12182ac815300cc129935b0151199e01986668cb73d247a88483222d18e687084a921d518a62cb843e8c3b090caef461ba5ae1c3ca3445c38d9e0d922d6d29f03c116561398d4a8b1f01dc1ff840114b6095c54240af806206fc057457b8b6e1fdca5744e38b9217aa218c3ff08020cd417e442b844a089c4d441fb8bee1862000c0011a4d07de11e808b0f39000611f842b1bb6372463b85930fde46e408385b303f607dca178dfb0b02114c97580010f4e391c26284cb0946301a215c1fb047e07dca178dfb199e391c30d93dc86a303d499743318b022fb2000c3eb0bd6228445588430fea45042c98001006a31dc6748dc90a02376c70b84310a1e38aa0fdc23f03f609fc139827d006a31dc6ac83311b5107de65a803303f607da127c659265d07de1278c77196a37246ed81f71bf6509472394af0fda45bc98d823e83ef093c63b8dc91bb615fc2c081f70b72392c27f8e171c560cce25484430a1e2fa20fbccb509ba07dc3d48dc2849f32d41278e4b0b720ccc6fd8351006645043f987c1285635c421593f723ea391a215d42b1ae20f0e23e83c181da51ea1a8c03303f50cce1278e4b0b7232d401981fb011a10641998033047245043f5879d03ee1372127c24f066715fc2c08045008e3802127ccb5049e0ccc2418dfa866711f45f7424f996a0ccc6fd942b1ae2022c27f8e170836093a199ccb508320234127c24f03ee0cca127c03304721e8c3de824e8667142c67441f7820604040fb41fb847e09f413f82731b5231dc096870d1c9607ec198832f26961b84715433199d2137466d8cb483f719ac33481f79b1a508470b41f38b7a4dda0f6c497034700fc06541a183620472025c5b304fe164c94293cc80270dcc16f86c10e121e0c34483510af607b440c88d111c62324199833128ce1bac398872f023e00d411c85af0a9a07ec415925523520f0c1e081f503e607dc0cd81a1034617dc9fe882d1042209432d85c30b1e179413f8273002604943e587cd10ee14bc27187e90f3a19bc287804a802714a42718013109221148ba842b0b29138e4978977045a0792009c01310de1f9c215c4e30cdd004e40280130526012c321842a8b1f00d48a087f30fda1f4c8b781250a5617aa0fdc6890e121e0c16f83730af6238c397860d0d822344375881906620d440f688c9103e0d3c9fe827303f620b431c865b163a2bcc3cc866483db0dcc16f81ec8af7206c413952a89d31c3c07395fc89c31aa434c85aa89ab08ac05f81e688e318a4332442d836a10b2063c0371909015e063857b17da163c4c58579183615dc60f805709d61414238913526ea4644a9d924b24f911c6275841f09d24b2436a820925dd07c61148190818f11c43b281f1018e1d8c02b84eb25de082464a44ab957e13344d741f1818e11c40f8857908e2231c4be8c2d0f2211c446380c70ec6015c25584ff27d912ae23885791816231c4be8c2d18621e645e78abb0aaa0f9c6e041f18abe4b0a063c57708e2031c0f8857918521d9402b84ab149a13fc90444ab8aee0e4c58d41f18aee2fe406384710aee13840f88c370f261e445e884ab186507c606385ad11ba20fc468881b08e21d8c2bb81f103f618745e884d529fd187623885770f3230cc26682d513bd138606385ad11b222f423880570d0a1d7c3ac857703e207ec3aa84e12a7230ca270c7910f3230dc2708bd08b5b015c342875d0eaa1bb422786ea89c31d8c46888d311ba206c45c883f0e5e135699983e707b62dd455e8baf2286532416e93fd172512ae02b86850eba07c43aa865d1115031e23884ab018e1d9c2bb8997186a1e546198bf90b1e131c2668c0d13be03744308853230112ae2bb85791851031e25580570cea16a423887670eca15dc2bc8c2917f2135428f919b241208241008211172629348c0846b22c21a8434e8699018e2dd461b8c35157a0e2c29594a489ab12ac2bb84710ece2fe42cd85a5181a13244ef80dd230211e400b84228957015c33a84710ece1d8c2558467118e151c9f6820900ae1a743508579299e30c46058abb16e215541f48dc0895f2aac51b812116c912ae25884e12301) (ReplayFast.packedGroup 6 0x21fa3eec24504860f340d583cf0e0a378c3a7895b12ba1f74491487f848a090c1e681ab079e1c143a78939127e24843eec2210aa61ef46ea927688b7091412183cd035624b41208243048a0f3410583cf0ede1c143a788f50b5216742d385a30fba413c43f904b122e25cc24f896f10be411c22d918112e1245e110927690ff1d3c43f47dd8e9e1f7443fc553132d1f7647a874f048a090c1e6860d055a02940cd87dd12e61e1caf247dd91ea091412183cf079a183415680a504161dbc30e87bd122e1f74403887f1b4e22c44b884592301245e052819b039a073c10e87db023e245c07a920691eb0b5447a4de3848a090412183cf079a1db4a4b4ddf8402473a6edc0c91bb308b494d4dd58c1a50b25dac24504822ed26e8c241048640741388fd09b8318dc1564d13848a090c68948f5933e24344a08dd11bb225546e0891b00d20b5c4cf8dd11bb225546ba899d12822434010801b13361e146ea807d1236088c47a4dd9848a090c1ef83e912d22fbc49648f584823a8c1b5861d048a178447a8eab1322095c475895e9bab266c4a0899f0b5209142ce88491b82267435b89550bc21a245ee913d03163bf26e8c9410042090400d82d7133637446e58ea500fa21244ce85e1209937464a080611b85372e4a0861d048a0084120801b04ae257c6e18bb500f9371e1ba8add12bd370e12095709b8309146574dbb8ad6570a6bac245074636ea4a5c6ad1ae92526122824111d625241cb83992b512526122824111d62b7464c95a8923f2b7464c891e926724cc1ba894a8c3b2524169861c88e31e442384dbb8d5a0cfa6dcc92d07b225a230ecdb9129218744cd898b098a24326dcc2d1129136d682090db04e63fb2460d5431182502a6d4d03b04e6433a6c6c241190b32147318e608c3b039c32a861c9b1309cc7a24d79862e071a337c0c90c5a19ba6b8d1051fee0c64846488d823e0c6c4464d6d8c6a03243374d139d6e0edc75f488d848a22347fe474f836e344a39bc64f05991cd639b874f0e6932061ca8d6887ab1db43b28c8107a1038e42080e306890be617c83d49ac709e413f8fc69abb077c04b88e89ab33004555855317f134ce2e485b304e617b2696c6cb0bb134ae3c3940708112ade1f28ab69a4f15ac3a5492b91fa2484036892a9a4b18ac3324b5d87c22d7268fd04709063c8268ec4ff0a893466110821f1395344e12282430e3a0f523edc221043e241a0bcc2250fb605e2685c3a718ed33fe3c7953e99ef1e5c6b44cf18d9e0d9a676c23107361052674c7132471339e152930499c70894aa545238eea148a670c791251d33761c3839316f1336e177833c99b303240f44cbd8452078465ac209032532ce06e84b8995f050c1d0833c839708840cf81ca995b02342fc829499534bec92a4ca5841e1dfa64cc6cf06c52fbe0d583cc952b2fbc54a4c95805e16dc3fb91408f9b0bbc1b183610eda1f32648c225071a552a645c76d0e89223e447888c990b561413f8f28990307fc8e74c7baafa14ec395957098ef08b420a47bf8f1217843df4c7585de0cfa637c15f0a3931ae104820103c9318632484b09897039c8984c4585de170a619c32b1fb1307e1cf92aa97df0f9c4374a9590de2a549b14be99f4a3fec197910a97bb2f74195888c97bb2f747b383151eb52f76189832d1fbd1cee39f873b0efd2f465b2852b14212f2e17783b2976f174c36c8722976b0e6c56e4baf8366541a009cae700262c225d1c3db265517ee2fd85fd0efd2e4e9f8857297230e2c5684b7f9f663d8418c8f82958f0c9418e90fe8c6718cc31285aa953f1e3c3804a91953e2b1c54883e7176d2b1e1ec8ac696a716649c54b4b82c62562351c7750ece1c0234bc6970d4616aa5a1d12722452c961f48ba296371e4c9e74a8ba2de138a542c08d015929ee7b183131fb929e625f8bca94db1bcc2d54a5b897e2c4a526cfeb0dc23fba4c4c2af0e1d25f61db93b90529126624c93768f3f14a40a8879f292125de32494f892b31b3428f492f852e0b3245dc37d16851cb639688bb0cbd24660ae947491d71b64a5148e38462576246ec3df05be4b6c98c92ca91b3007400b808091a7181429e847891930f449bf48c78fa6049a447c31906560cbc7c0488d911a0c5c1949090911b3e9c1888f8691171b3caf846f18d7e149437847b1829e1ec4a4a487987b2485a424c797111d163e13f948684b336e4102820d1092338412c88790b1e070c2828e2690f314140f2458f90f2163c5404879909233841948d1c90df29e454a8aa3151509664248ce10b1e0ffc20084031c720cb468e80350b7221bc12987eb0fe21fd444f88791c661c9c8d98b5312b22d2c5928e0f26f63624080866b076e096243cc84919c238e4196886f055621e2437cd1d1092338471c832d0ee61dac390874710de13ec7074879909233842c783ff040a08341fe8a7b195921264248d1c90ef172495c48498a1621dc424425984b235b243bce3907fe163c20092d91b120c4403b87730ed6100c43b85071c4d21de2dc854d0e52155c3a38b4b164a233412b939a8b1f01dc1098217040a0834183858f1b124dec70788771c4e36e443c8ce1066a0ce468e8da51c7209bc2ab85b910fb4e6c46648799a3a163c6c4937b1c1e21dc7138db90386040c18380770426085c102820d006a04ac3e887d30fe2))) (q (q (ReplayFast.packedGroup 6 0xbb4122824300c6490c30e83c512ea25a449682210d12243416c899b0c7a1e3443c883d107e073405282ad0c1a250490085e1133a1b3c6bb41cd88b6260c122824111d626442bc82210486018c9218969033a18741fd95550a9a15444cb87111082267435f889d077e40a479682b105560732344c3c512ea24b422d89830486018c0759513055a18ac265899a88b7091412088eb132215e4110824300c6490c4b4819d0c3a18d415680a50186243406681cd107a5774203878b06d632644ce41cd80c618741fd824504821f7c0fe81cd029a0da42a69294878b008400d8bb505aa01f46e189408567018c12282b285db0bb416b894105da091412180632486008400d82d512d224b44cd845b07ba25544bd8d7500fa0f144ce85e11d6d116e12082431b9640721e2c24104863ef2176c975081a0bb41ec892c85db103430e82af0482090c80e8fd1125a25040ce82211ba209bc1398eb3080e20f441a87df104e116c1e282db05da266c3ab80f5130648042478f2a8a6b0c649a642ed85da018a22dc2431fa2091483580630e42196416c862b055a41ec05295130b6e11f430b88b70fea116c490824d033a35e222dc24300423744b0a8eb2881b09141218063248625a2176c63505d90ace359833e8393154c97441c78d7e054444d40a78af215dc4c6406380c62502033c85126a9018e4cf81c900c6030c05388f500ce24940e3896507be20a44a741c787ca0f6c3a740678392018c47a82d905da18344ba861d0f0e1a244cd8981107618f42f188bd2a85018e0e480a711ea1874157824305b619bc3168925055a02940318927126223f43c380cd044e103441e87c9125603ba031c99f11ea25d447a87db014e187415782db039219bc4a082430c5a0ab4052892508fa0acc6af87bd107a1f240318905019a03bc6e885f9011e1b9c3d5829480c7357c41a8827107a1f243ef87bd11ea1f6c20c861d046e067492a9279038e023c373890d0202214406680ef00ce018c3d141c98566029c47a845b0e5e24e44a38937127e14d449d854f0392248439988ff044e120493a47338b3a169c12182d9017e3702397c2b3014e267c47a872f12d20f6c4ba472f930618de22c8241090612043c282ab2b19116e22d82b3014e23d430e82af0b3a169c121873305b618dc15680bf124a1cbc4a389371276248423f81c88e5f23d430e82af05b6090c2ce85a70c6e0ab405f892501ea1cbc24089828e5f1cbc7714733933e029c15982d91282090c3c387dd055a02944b483db0d1220f441b87c91172260c399848126551f7605382b305b2250422c88f50042006c15589830906363403e8785124a06b42b192288f0b090468f8d891e290ace05382b308b6267c1ed89688e9f20a44a64535928e0f6c49b445b91ea25d2159c8f512ea267c15987870d1220f441b87c9117214d44a0845b014a24b406480bf05561cce30e890d1306033411380ef09161cbe12092ac8e0b08a4aeb445b856624b412182ad11ea1e1c3448837117214d44a0854d048a16742d38241229a07a438282d90c6e116c1b083690d9e55c40c581490765116e30e824112be095c22d472d871a0e041ba893302762452382c1e90042090400d9571027a01f2344c24504821034204822506d625046e3891a8a6b1e1c15980a7048614d4399860d055a24b406480bf10f514d638489688567029c159819d12d10ace47a899f056620f429a42b391ea267c1598827106a14d66af8974856723d405381bb124a267c4ba89691abe20dc45c925524f2187438482210f0e1f243ef8243039215544a0898305661cbc30682ad014a030c48680cd01de01b44c042b3839215544c181bb004e090400d86850e4a0acc4aa82df06321a24446895f133a3d7c445814a85671a14110861d048a090c1a2833f023e071c05282ad0c5a14d44cd8257056648044af85e10732267229ac24108b7125482342ed8c3a0abc121917b055907266af883711721e1c0ce82431746375495340a7933e091412183cd035624b430e88f5048a090c1e681ab08b61f746f1887f04ae0f3c382874f04820f9c4b9855303920bb415685350c7e1cb4788849f014d1cb6122824104861cb478e8f1b1e4617e404793c30a0e3c0a396c3e707d2187401980a70c5a1f844bc87c10c7a1e143f98d5711261cb2053c59d0b4e25bc31b80a705b2241a3f0c61d055e0904121847d0c5a0b6c0759383015a023480f463f8b5216742d385a310b114d612183e70e9e25cc2a9861d048a0f340d587dd1bc621fc12b83b50b5216742d382410b4640847e48f271ee2022c01985350fd61fcc8be87c1195a483445890570c7e220c42f880b08fa237c056453584823f2479380331126142c83142ed85561d3c122824104863f34818902520c20bb482d85f9011e4f0c2838f7483931d3c47a83e712e6154c1f48de3048a090c1e681ab10fe183439382ad0a6a07243ed82d9018625e4307896e8a6b090412190210a0a409a0e4c24103923f242828fce85db16a42ce85a70b460bb20e4c5f70486183415680a5048a09042db81c9205a141481942ed8936217a0e4c74f11ea25cc2bb824504860f340cd83cf0e0a0ed430e82ed0a6a221c3f081c9278600d408080d104a6201453b42ed8cda45cc176487f92b60f9c49147dd92720f9c490445b91ea18743ee845b04ae) (ReplayFast.packedGroup 6 0xd323a8c0771b8a09cc684474fa9f62a5a39aca2313d20f6c4f543d5872a0f54a7083650ec6377a29cc66310a9144628885388e67005c00e809d00fa063489b472f806e4aca396c6ab0d3616aa38ec70f25ad14be2878171020614bc43a884310ca464a38cc66b0b6a1c9c2fb8693118a45f4408897c8e0f038407292f08de34fc418246e79502154c5ba46c5ab7e0da2361c6cd0df918de2c9802f0fd61fcc3f691670f6e45bc92b83490c6d1a2638385531a5507260cf81c88cdf0324a3e4641845248a409e8cb48c7f1b9c8bf88028c6f17b49a980748be345740c845ef80b64cea2e6c1b70e3a531a2d3c22b018215b494f81e28b0747e48b845799ffa0c6c7eb45778ac606b438245718e1e12d4afe4569898a26da289c5b9064a09f443e849c89ab0b4c9bf44bb856e06e222dc7750ece1bea218c5f10b0617ba20cc02d277510362e795e282730f9ca3f81390e690fee2b692e487f31b3ca3843c5806a14d21a7c1510a520d3a1dfc7911a490ef68008e98877726044ce852513210ee67c982731eb90dd67de95751d0d0d3e1129500869b01dc69482771a090be678f82731e710bb61068ca485cf101454a42df8f121bc215bc7112a4d0ace89a9602856306bc17c428b87323112125c39b11c509262d99612848f056c90d41ed812e07b20f9c49503e508de2af91c883df043c21840df855e187406f40ab806202aa0e8c4bb22650736019824a838f559c26b4155844a07420a9c27f297d03be1fc92f280c70f5c551402580c607342b7815300c607344a080ef130616a42d1859d0b4e1e4431591cd10be009431b802521e2122c8764153aad203be0e68d6d00c5009601280ef00c6090c0e680bf055a18d416c82d5048a490c4ba896907ae2554134814d133656ac4c1414d81ba4602077c0630486073405f82ad0c6a16a42ce85a70b46452c42f80a78ad21352012c94102a625d4206824504820f5c012836b071a0e3c48f836b039a0914499872d0679009620683d7121a089c30e80cd00c600943c881cd0b5216742d385a304860534053895f04ae18ac15691cd014a217c4c1895502aa03bc0308069097e246c4c582290276192492f918082ab089c3e287c7100e20ec46f8753081d029e012840d07ae24340a680630f22073431591cd014e06944cb414d8cde0732053c245048223ac05385a90b3a169c2d1885f1306091412088eb044e187406683fb12aa25244c8814d0f5a1f8c25f883510e6262c207864909621d44289414d848a09044758991029a05441b083971235054e16b802585ce009430e82450486018c921890512d607341168793055e15c42658966804b018c0e682e718ee0dac3c9822d0eb2187415780210036009440e8c811aea01f42b8815302aa240c48a89350566258a0aac61d0c7a0fec0aa88ff128a24fc48980cd0f121b0402b81a50e16088ca3141558c3a18f41fd825702aa242c47d89110aee1c2c96841558c3a095c31e88df101607bc30e863d07f61e243608057056e0ee43b041538042006c03e861d07f6243c4a18999123a25844d080cd0aee069411187b1076e0ac2012c063039a0b9c63b836b0f2608b43ac861d07f6091412082ed004a243c4a18999019a15dc0d2815312c223ac3ae8bb5132a268448e852902a2088c03492bc82a7187412280210482006c16f82571f7e0ca47b4902f04fe137c750402585ce018c0e68793045a1d64176861d048a0084120801b004a23fc485870b02a6240c16f82571f7e40bc2f0827f12223a84424807c82a707340318793045a1d6448585770c3a18f463b836b07f6091412088eb0eba2ed4484891111f614a435f87890bc22262012c61d039a0abc03182e7045a1e4c3ac82ed0ae2054c0aa895f0f121874066863d07f609140108241003623ac5da80a700fa009411182b3127e24f40d2870b038d00965da80270042009400d84cb0e3105560aa81ef8996261a0aac1cd00c61e4c116875902a61d744af41538c3a03342d485a30b3a169c42f8063039a31dc1b582df056e07bc4a082df0c3a0fec12282370482090c12b91c31a7a406c7df902b10122034146828b077609241238419103e07f41a7815502a61b14361918e83df18740668063039a31dc1b581ef04460dd412b91c32a460d321bac9451092244a15bc6c1056e015c1ba42b78c3a1c2c1de82b7127d0dd636087890c3a18f41fd889d104a203c47b84cb12750bb630e890112ae018c0e682e7045a1e4c157857109962542173c61d055e0b6a159c06905650b961888f688567178468942b18c3a0904121825700d23a7a0e6c2450486018c921861d07f6090417681cd05660ac416a8969125a250448683bb076e087c1ee8257019a255469e8d7512f626743d8891a85630ac44ba42b385620734122824300c6490c4b4892d12be25d41ee8955072a0aca158c1cd048a090c03192431b7107360e6895f05da1874122824300c6490c4b4828b05620efc14688f90e42008411b824100360aac4a0825720523f0c82782e705ca0b7c2db8955078a3a9407a807d2a2624344bd847d12ea21ac1ba8641248d0f162db861d04ae08dc13f802f04a61fac3f7879d0fd246e406980470c821b1430991c3101e17321dfc61d04823c8412b89408563018c30e82410486029415686351306250412b848d1a3e412c2b0863e839b)) (q (ReplayFast.packedGroup 6 0x1d0c082842904fe50122d3c0210aea1f72214cc870632316a205c1a5004209542a6812d0a1a102c26c87b116c906960108241019e10a4390866d0aea107c11f8643034a0144b0a85a70dbf11143de41a58e42033c2a682150afe081c107819109b6292c3de8e3d03c61c940d2466d8ed21ab4a04464382921534a0d840b0f79136e224844d18e110a62a6941b0ead102e222823e8553190c01082551a6a0aa42148d2f0e4a102a214c0cf092a2032205c4db0c86008412a82a91a4210a43e38cc90a9a1434a108d03020234d41f980cf083e1dc410a8769040e1d0c697840b11de4ce44658e510fa623cc6284643804215d612a812c89b7008412a812d0a9a10a428684d90f6110a6690802104aa0aa42808e571a363144287844b0851134ea2591850ec102ae2cf925a80430084690802109a6372468880ab09fe346c28784430851134e0108cfd015608542bf82070afa31440228d210a1613fc66481911a36040c016817114961a94a0c823f0aea06ec03ac45500ea134c092433185b25852010c23f0042113c06ac453088a190a010c0ab103a047c067854d040e083c2be858100420cdc06a833116c6048455481e301824daa198c16d09fe00d408f86df04e6033c2a6877b0ed215fc103820f0b020cc426d8a4b0d4a1ef40f184a30182199499743319b92507c3ed817110150356055881d023e1b7c1398215040e0cc406a8dc9032227e2198c57d16010356055881d00420b7427f80350dbe09cc06a8dd3066250949ee880489b7375c3ed942527ba38da06ac41b015620740108677019e1074122877b0eee17642d585f3006a16cc36f827307d608e406a84db0fd2330a06ac57f15fd008627f811f0dbe15fc01085951b16361c33680d517e519b610a82070afa3724a0f81911b0614cc51a402189fe033c20e841f0dbe0fac0108dc9283e19b48a88171183207f2336c57d0fb62fe2010cd43006a16cc36f827307d608e43bd87770bb220943e28e131b161e744428c3f083619b401087eb03761fa43de85f30f9120961f591511a6607f445083171086361c3fe8d808f3b350c10a820f023e047401a827304721f147098dd7110a106c02487eb13021e740448028903b33bc05546438c8631c2407c2cd05b51ff628787fc8f7b15f46ac47b18afa15fc3d891e70f7a337a198c57f066212a46fb8df10a1e2fca406c5811a2a3484254844317d9202e636853318cd1f1e2218b648ec316e418c95768eaf15fc6188c010b02109c612440b987a15fc618852518010fce334866b0f8e346a12ed345116d02ae11f896d0ec2102c139875701560974067803504e611f419782510fe21fbc44f91b910160fcc2c88669100a1c9432e8610900b15fc2be8d9523ce38821f9c3f31009202e01a8273065e09443f8889f0cd63504402c8ef1c6d02ae4b682ab01551d5e11f896d081609cc05587610eae373411f876112da02ac20582730eae1dec3b487770b02201433286f91b7a1b84a9848058946033a3abcc8d019e128c2a687570ee21da42a68747047e033c23e877b0afa125c2808665100a1f8ca228c368fc70cac3f148058afa39747068e251c7a1974299844f17f51f8e12687f10fde227c8dc87e18d2616448d2440b92da02ac12fcd35047e15343bd87710ed2333c3a186651a5e1c9432e8c3a815708fc3b0854d040e083c0558c9309ba070408f81e304be102ca198d3f047d097e52f825f18a21154690425f8afe160412f9432815708fc13980ab04b9097e530842714c509763b4857f0eee1be4a028e3c815708fc139836b0ed215fc3bb80ab01fe323437c8cb114961b840c58bff08aa311a07fc11f065e00d412887f1113e03bca108c9d1a8232c2077c54d0a1902ae11f827307d6033c23e854d0afe081c10784dd038200cc08f832f03c630fc128800d020203fc3f587f322ce1f4c3e0825d04be049c05580cd044603bc55d47c7a842340a3c5c5df0bc629a23a7c74f15611d5e39494468c8737246eb463b9b4a31c40b78ce48aeb08fc096840b84aa4a8413c8c5087ef479c6d141fd806a55e20d2c4a31c6d03566c3850f1b01033e3ab854d0ee2081c10780cf175203543e38ce703cd03563b88769041e48541538748819f1d5c3f08b6b0b02301c06a89d7034a15fc3ab8c0b0fc22dac06a89d7019e304435f857d181a1c2c1fb8581180e15d4321880505ae2f0c1eb8227070a1e2c998840a81ab15f4606870b0b02301c2bf8c0b042a1ddc16c82d105aa303c59a8bc3161618ec06a83d70f1a0e04969940b171a20d4403882705764b8c8d440cf8eae160460380cf034b2cd416987e2819f1d5c2c08c07019e15f460681a507ee1f845b5857f181615d4321880505ae2f0c58583d7044e0e042039247107a095412b81fd171a05444458a40900b1d5c2c08803980e1f8e2628c0e8fc31534103820f2836505c3e347dd9b7a34841958e3c8fb737dc2998e128f931a742d547c78eae15f46098c0d0aa62aca3e2cd8b062e34823dece25065e346a3d8c7b119f2332418c8cd08f632fac6cd83171a691d660e18db68eaf1d5c23f87588f5715fc2be853318551d5e9fb87568eb31d6424682ab194d1e8e0228047020d1e163738b7a8a5f011c29747618b6216cc69a4759891611fc70347578afa16048f1848b091a32fa3a9c36706d20e5c181434d9b56) (q (ReplayFast.packedGroup 6 0x14649574187807a06040c385a70ed2032c0e9849c8f47027c23c479d82c204723bfc20324d91dee200815d0435036e11780db043515e644785791ebd1dde26b95d48ee32c7458184c1136e135c58943d585de0f523b4c0250b4e00f409780ca8eb355bc0cb475781be0b3202cc05900aa086a3a6c20b23c2452c32684b68e8700ec041411b82361a049e4473d8b62458a18dc31b28951cee8b0814726e11cce04e821a8e5f1b3ca4e470d84420e0ca3c42cb859653c2381c7750ba6053421e45ef8bde1c0c0ba81711eb91c0e74581731cdd17beaae8e9486f3454c5678b7906f22b42000c0010bdd1bf600092b28dbf0004397440d8002103233ec0010e6514e600085388cf70004afc45fb800217ea33cc0010e7519b6000882c8c870004afa463b8002465a2d3c00129c91606000867c8aff0004a66457d800247b22bac0012bfd156e00091a289bf000491e44dd800219ea26dc001260d0456000811489b30004945449d800246d2214c00124550fde000874c821b000408643f380021dfa10dc00104350fae114937103250d4601c84de86971b2437e43338002074ca2d42eb800217bc21e423f8002090439c873d0c4248da06ac5a10cf2033e92d8368804319748de40018042000406a80cf093e086601d85bd084503be9848c10819f008400082190942124c07780cf1a4103be19982190042000428380ef047e128417594128667086401080010a0e03bc11f84a128220bae06a8dc90a1e37946508cd527a636ca077c23f0042000410c849301aa3724077857f0b0237ac1998e0c847f008400080ef047e13ec712423f8042000427d80210002086424984a108fa03540308e211be2508c65584a90bea4f2c8bf88ad234a36da10cc2190ed203bc3bb86f9047e1604175865d1cba1b846118c1085d7086406a876901de1ddc37c877b0cca08fc6e4858118721b846f58e5d18123834a1894110a1e389210cc0d5047e0fac3bd87690cca372407780210afa16046a88e3d1bae384c71b84170cd219746048df7285650bc2398d6f196217cc10c42a9a6da355a054c1bf0151093e16c82b284334d9445693d8840f494c019936c819f033c10c8e3681ab081c06a42158fda45bc9cf40d59a4231c406a8215047d086665886671bed0856067858107d61e8c13f88170b661c0c3f680eb22de093c2f540d581aa08fa103c21905521a140108001042a1da42bf82070eee141c0c886f914950aa601080010a0a321a12fc2bf055909260178d60843311443b4877704321be435680cf16c9086606782150afe081c525819102862d92107c4a12321063e3349364825b27244d589d4825300bc1389402819f03bc0948d351b9a0ca40678cf8825304a4686832f019e334a094c32b065a033c664412782da571a082c449085103fe00a92c681df00842828000819f008428380008043033c2858021047e503424e80ff02da08fc2bf8a4b01aa2ffa067c0ff02da08fc01080cf191a049c0b9812901de508471e81051b16107c19381010cd6156c462881105d60d2c728870c8253323407f812702e6008408287690eee1c0411f8dc9055211145ff80210eee0854096825506ce03fc3b4820706fe0e448e78b7c824f03fc0b68021043208543b4857f040e083c3bb8701025103fe0108219042a1da42bf8207041e1ddc09380ff023e1c040c981299496369207fccef01fd049e07f8cef01fe04b411f825f04e616cc5fa8323267e1fcc07e87d3192e136a07fc25f0042063c1fb8c8d01fe36c40938c9f02521f443f88894824f1dec3b48581199e19941a840ff87ee32340c78dc9047e097c2d9827d064609246a5933f0fe61fc408187d3113e049c0dd81c107e603fc3718ccf0d2a1c9440243f7831e37243bb80210ed21bec12f823f0afe50341fb8b790286292c06a8a3a87ef1ddc01087690df6140408f84dd047e50341fb8325063a37321fbc021019e086410a8207041e367c64f8da31b4a125c3d58da0831f1ddc01087690df6097c0c7823f18ba321c19286e316f20fdc0a1923287ef00843b4857f0eee1c045258c7087e708fc2a687710ed237ac6628ccf0e861b7a094c0210afe15f40e08031024a04a408183f71afd097e11f80211a0e136469a825f07e6324c26e81c10ab60c9c46388ca89b3008410a87690afe081c3bb850b0e02064c5258d20825300840808129061a0c6c6d8418f831e08fc646850b093a01840108215040e065ca068a50893b00843b487770e01063e01087690eee1c0408f84d90aea5084103821500c200840c7802d047e08642bf820f1496362c6d28101061a04a43e988cb09fe38f4335849c8aeb081c10a80610042063c3b4857f0eee1c045258e1289b3081c10a80610042047c0c7823f0ed21ddc26c80ef025a09e42ba85a70e02081c10a80610042063c11f877b0ed215fca0f8a4b1bae50942268e370cca197451c45a780421da42bf87770e02292c3ed457580420854103811f031e15f44ff4463a2fe219423144db99e6049c08187588853143c3fe8d671681102e16c80848553375c0b98cd4834b0dc45c04107820e0e1c1c08a26820f27e41c18aec820b086410a8207041e18ea010c02104aa0414083823e829700e40a54105834a0aa4010854d0ee208543b4857f0eee102c08f8e570aea08fc37c84db16ca169c52591710f7a) (ReplayFast.packedGroup 6 0xe4c5ea4bd795e62c7c1c88a0096f7041c5694b4796b20fa454e4a1d95862f5c1f18b7a94235304935454b8a9613ec3e541a5834a2d1c508836d14392d1e1bb8383168d302608b821a95d70e3439a8aea980f4f5c94991c4973b009498f4b7f930a3e3a5a8c13103252b965728c0695d70e345bf8a24951f2a3c5758b5907ba2e72575cdcf07c62d42547ca9d1b9e2a3a572cae507ce0f645754c0794d654d452e42fb85f60f3a5fdcc0117c22aaca798bbd28fe15545fad2a3039d2fae93d8f9f1fea0c5c8454bd1964229941f38af2945728ac2938bce979727bc2938aba96bb149c6054b4d8d5e4902592cb5d1699018e0318b2497032e0476f4bc7a6fe1d5491a4bb5a2c2147a5d4c3d9174d24f6920893c8fa312243e84ba39666095c5c54b8d813a0a8a53eca7d16aa0f9c5b44b81a2023fdc02590e296ff0f644a74b7d8db24b52422c84507e52536389894c92331b246bb40db923208bc02c80db23a52dc63c8874896c7192cad34b618d9224c439c83f288eb027c23a47bb8f7616aa5a1c1b322ed2536359894c96830e041c78b788e231c441f94b118ede1d22578cea71ac64174138900a95734c8c060924a95533b7422990fa95472a8c13d82751f852a8e746826f1d492a5654a8aa31ff209ec7704aa384fa0a047464a95a15e3f8413f8ec493fb27f47f08fc304ee3fe24fec9fd04fa09bc826413f827e04c40144409a3be1022542cee108923b5a53bc07718be09c46844a69889e110c8724a63835e4c72530c66514a3191432384e094734efc2384a358ef6027c98e4a2d9fce433c13f8ecc855300cc1544a27a6de094a505d4eb1415288e12a8267085301dc2144a0ba4c6490206cc0d701b24bc238ec71d11d527fe1389058933b1d8c3b7866492cf259c513838f14750bee17b82fb075110b6028925b266a39442d084290ef626742168029035e1c7a4fed03504e642ba4fbc02503ce07a401c929e93e324344bd49eb885a15124f4cff71dbe09fc88049ab8412028c8af49a191fe488a4cfc3c9022e0c124cec1b503661c7a4cdc40122be00a410d811706d11e8e21687a29333120c87749979d9e435413f8fe8926f030411591dd2a76492c07d84df126d26465008af306ee2b8248dc2ef1235190e221844f217514b6321852c9277337449d8381071228b249dc99116f1218e01d886282c7058c49d499584de419a4c8c393071e282a1a7c9fd15e22c541a78b10931b192ca6c498b87fe086a3cec2f10f390de68a983788d2f009434b8744930f1e44332876f2ac9260e3b5877d0cc926062d9888692fb1d949f3497b86ce2f2c1b44979892e47424b7c5b3005e25ba4bad15f22ba0ec2443c279110d25ce7e28e9092e309cc78a496f84fe51624b6c09f085a11ea4b5c4531d1d25a622284471d3124e649c955a91a32344375496787260e345df408f8bf2023c254939d183925964c285070949258e012802892c347ac515495f978e554a121c5bf0845017e1218183021a010410d805f013a00a24aed5fd08724df4363495b91d657f496b495794962f64afe88ea92ab27cc4fb83851409254680582811d2922ee13382650b2e4d7a1bcc37916f20e3c45d494f8e6a27c24a6c7910e8925262bf84dd0689251e2d994a6928b24341b24943921a49924a0c2110406064a49fc90d06d124f630585aa927713bc28e4939807a06523c1c783187524de06b9302926b1de4109852092674fac5a049318d921be2310c62f0c422432496c57f25d924ae23591808a331464256821a924f3d3c3718f528e5f1e5c397492580b20992491c1711da5248648683f2923f5284351872d07512476367839919fd246e1cb9264922f10a413549159fc612a47f24913823a00a20d2cb59034a28aa2fec5fd0e2e16aa422c8450daa16aa3decb7f0f7a52c48074911a6262d0a487cf350dc23ce2486c6d70da616aa327c2af0c3a194c327890b89c25282302c60507e524269288ee6920f141437f49058dea1bdc1f9490389ba455247ac02523aa237a479c8f502ea23ca28cc05b0a3123ee47d890322121b9487d49038dc61ba487f49018452078247fc90111fe3b82480c8ff088e439247fc44508a63b5a47ed0af08a63b1247dd0b3215e1b8485548f991be1db467f48f59cee05cc76e48f382de3e7a471cec52a8242aa46fc6a7118f1e3c3a248b984d64a7c8af821a9163082c10181e4913b07740eb821a8a2f145c1d9489b808a01ca44cd0b3065e3e22449c6a1068d223e3af83b0911b06340c285a6911706340c2821a910f01142e493a291070c9c7fe487fa7de1bfc2dd86c890fb4a7c10d487b81ee03c410d4879809a527a43ad211270521ce11581ab03c521ae8ae91ba90bf29dc994485997a22de242ac29f0c1521462c68542806300c43e987c1238d20fe2dc803527f520de0198a84905b17d42bd47c78f8e2de23ddd1b108f507de9c181f70f7520961e382ac903b382466b8ca31bda4f4c7014817984a130461d480d89822ae2405c5271861201639586168ffb0b5c1d547ddab2e103a3edcc01184a130c4f247cb8b1a15221e5c3cb0545118e38881b88257040c0e0803108c61f2c09547d1811a081a3e4c50f16c11f1e5b2852516e11f165b28b6f09822dda3decb7f065e0c5c84d446f88de15123d8c1b30f5d1eae4db84c316251da68b784308a33)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x237e5638ff50642403a44cc8991fc120967f390ab0656434a3afc11306051d0e18081eb16951c7e1198797239d1bde5ae8be086df33741c4836e8d930f741f48bb88d8f367425846a795ca2a4465f85e10afd16eeaa5840f297630e22bfcaa117420f845ed4407880e2f041f48a96819f033c20083a907621ab4067840126860ec21f9c6a718ee237a1a7d0971f5e0c5c80440d58dee15fc38f40cf810a03e407980f528ca561c16880cf07620ecc06a83370d421ad4431803b0a0a4dd44ba8e510d8e18cc1568cad094904e65f38bbb07ce2a9206ac0cf07660c1c1d8808505b20b4407c80f301ea56b4a32958701aa00e419a8e57005225d45a388eb00a61d7c36387750eee292c283834f055a2d8432d84a502710d3e319821881ab033c1d980d5068904e650f8caa81ab033c1d983b12936021416880f901e603d416c946506d60d64179835706aa086c06a82ad29e20a8c2cc860726ea0fcc567879a81ab218c04280f301ea56b4a32958700c208642de84950c6a20a463881b9133e4adca7e834e819f56b404280f501e603e406780d502721bd435683a928c21d0a203c3e507c62ac20bdcca5087d04e619b846f284e0d5c412821a81ab03541d486cf019e021416880f901ea56b4a329587007600a424e9461104a0c0c2d2929081ab033cad694652b0e035401c83350052014c09c94a10eee021416c81d082735194ac395ad007200a4029808501ea0ab4168841d12ca52843bb8b6081ab5194ad6808501ea03e416880cf0732561c01d8029093a0ab46438344819f218c06a850b01aa1ab41d4808505b21bd437b85bb01e6561c34c8c710d4a0a9c30682d101ea56b4067813902f629a4a8641398d5a0ea435280850dea1a1407c80f301ea0b64ad694652b0e0dac09c803b1ca22d1ca1393f11ab22d94581880d080e2a6209cc54d177a203409c8c0081ab218c06a4407a91a0f8c406417b9656523206ac2a7010a0b4407c80f505b256b4a32958706d6018401d82190b7a00a472886350c4a127c24a804f093a1b24a7a95e70df231dca5087811a5a18cc17d8b1307520354286811f080e05ec53487c5148e52341eb83e50a4e2eb20bdca4702f65232203c08505b201845a78bbd2a9e101c52388390fb205dc0a88bf2969f2d3caed8b68965720341f388168c9b15e43e240cf85b2513c91f8b2b0ade08242b6864d193a30240674cc3807601f24b8c9711e4132fe5728a910bc254ba658cab7220d32b60128b610142135c3ba8b469957402c8918f4f0cce4452612d0fd0cba43ea55bd0ef1e8a1f447fc499b956e266a5eec4cb2a3d2f2601d94aa94f329e44e544778cca44fc23b424d84e609320bfc62b02fe19925b6cc3b13ca13146124b6784e641a24ccc9991e892d5e78384831f350d3e824834e95333fdc7b88a7f84e644024bbc9770cc9241654c8b5714fe0f9c5b6471f8e3e241255bc02316ce086a2bccbdd0af12a6655b8bc907d22a6255bc3e3156d329e4b78ff8954354bc5504ca5a3fa1032317c2090c5d193625984d70c9a36423a6c0c90e992b3e31a8dba9413165c92649f396f228245bc8acf06fe27ca604c30329aa18ea089c1131811328e32385d88e73437418c908680272b7c0098b0683331ce42148198982b1b3c37c4a09872628225f2cad3071627e25ebcf931fd60c5c8434b0f97ae2c3a5b3c3690366509a587ca0f071a2d5a571d4f70cee262e08b811313160bfa56ccb7915b22b4c2f08b6695b3179456c4a1f97ca305458685df161d1806300847886df0dbc50f437199ba0dc45714ca18f1e1bea5ebc387070228a2388c7930e211816a6a857e8c031804302490b8c0219444854a47948e293a5c8cd9d09ad2dee2fb8874965708ac9244af79a6616cc9ed410796f6041c5eb8b5492ab4fcc3918651029924ee49d895515ee0e44a694af797222bda46ec8dd1655327e31e958e94130df45044c9d8b2e4e42296d2210a590d2e318834a99331e3c1a547478f1e1d1a33cc90d0cf124862008920992f3d340df8fae992709a4a8e4c8d8c4624341348678990f0f1c9cb83049627549458946d78dae496a640cc2b29552d765ae8a409007200c4eb4c778eda1d8c37c4b6196c24dfa5ccd3df114e4dfa341c7750ede1a0c6ce4031837e00c25b0c8a728512c4e0dc84f189e22142406caab101a2afa562c3e71731299e3c78b608f171e2c56285e514cd15a658e8569162531c66ce84b697cb2bec5f285e117c531b63b6876f0bb1319e4b3959c98bf16f424a937498bb0bbc1e88bc58eda25ea55acab5182e0f9c5e2482b8b4a20aa31cc019245d0d3e5728639069d267e4318bd892df25bc19483111f0925be84783171f4518be10081e0847f18bc11f40218b5e0082054c3290151092613f82488ea705743a94719862a1c622d6c0250b591a06226896e81ab1a0406a41fb8b6e07ea378c6770de11e0e3c4878288df19dc6a341b5836a11ba24dc49b1ab919fe33f899e885309542144c5b8baa0fca628c6d928e1311e11495e083fb17240fe4c45a356098ca5b4c3f86520cac7cb4c2b802e4632611c0e904353066114923b10d524f6012893c8cfb026433e4c0f813202742ad4b47a8c2266a50eca1d168e0f941f38a80981b0cac18a8fda97af0e34506436586ca53048af496192c22f5a4a2c94504820d824b0c961071a) (ReplayFast.packedGroup 6 0x1dc1fb48999fee0c94882432d865a220e6de889911063d7a44cc321063e3d9a196c899187e3fbc1968f5c99ff1d9467f4dc1a28e42b22fec5fd07a536f6191831d064a3e9a187cb79061e52a26ddc1eb0a192c0658090be9b73436486686e121a9037e06f82da9b6f3eb42418f0e85fb044c17e4a93a9da2a4a18ac3152ae12dce2ee87a695532dcc5544d079a0e3fc26d9c5bd0c6a26145d44db1842e1df48c04dab9a8e4cbc24a8da5896a0b6a5b9c44f08a23b82373c6e716e5368e130875683533e847fb832f2209028e0d480a29b4346042598651087d30f661e8b6480ff21e403f48b19162032a6cfc0512c2935b6011811d09e611e269ac20b0f4612ca613d15b189635b24f3c4b50e1e34d24edc9291b3a460225fc9db099612fc61349db93ce12f44ed4d9b8906023a6a3d3171a8d0b2616482649b2b57f425a8c40921b24341d54d8d88024d3a6c5d3c90b424f426c4c18b01fe0d426c3cd230382331a4b6c20b096e25b26c1c929096d30f65bb84cd137d24ae01489291255173e2e78722818f24a406384b2986f00949d680c6978b0bbc5e283ce86e307641b84a939826154461b46c98ada45321efc6c915920f7c54945538aa630f26a3cd4717fa132c4e84d8183ce484c5c6428f876e0a3a6bcd3f10e9d35d605b80c5005104be05b80c5025d09b61aa826c825f08a409785f0988349448cd8c40921b24343624d35896612c4072957a984701641ad8c2293b327644014ba98ade07a25d3c20b040607821e4c35706b20f24176821a958b34d46ba4ab1a65a2b14a888ab0958b0fa41ee8ba68e9f1d3c5d48d79158935fe1fe83ff00c535e61da83e10e9d35d61958d719dfa09c48334d6f980a0fa45574d358656348613f82731d5d0c5669a8d21062a34347df82791fb92c967fc886f9fea1b847fe42e784e639c2031cb2510de0b9c0314d6d8e1e0994ad3805509712c961738b2510dd359e5788b0297bb15b45ee4d6388664b5a5eec13d19b127665ee89d9097a27826aec9e5099630ea494c0e1125135461d182da90d321a45854a8d827a07a21ebc3d71519351e98b8be09a8712dc070867481b354ec11780fb01b206426a0ca4b15e134fe5dd83e3154934f60df8f628d8b1b141d5460587fa0b3c3024d35aae234846884d3399fe147a0edcfdd1f7e09e474441d583b6075410d4c8d880218c46464d2f9dd609c482a468d8b721a341294921a2b6493c4904d2d81da313a1e4c21b07921d7a695d15f06d134960df8f549a430c441958ec304fe42825e0cfd30a75270e50c806913852ea65d48bc09a3f1cd4572812d80de01a4096486790ce466c1d54d1b82be147c68ac7651a2919fe9c2867e9a2b1db43ba88449a2745541808159032130366068d708cff099c492867f0851344674e901704f23f3a686ce9d062a3a22684cf63065a405a683d0e504e64112682d1d7019d340e41783f0981b30348098311213d30ce6818d05062a30ca682d09b0622403a681d0ff21160c647fa4cff8eda1dd43bc88449317262c1804cfda602456c56f4cf9872e0e540674cf395be456c6254cef9fee3d7c0e08f1499cf04f49134ce59cc20a0478c4cdf85de246c3b683ce8caf2f0c32b8ab288c7099c214871308c533762cb859f0b4238b44a1446384aa01dc1338265124a10a400e801f08c5335e13d82812021335613b82811d5132962b093de977301142e48ca494771b943748f56864f30442928c0a861f28ec193830f1f0128ee7d3830d2121136626c8bb91475334e8ea874485d7000410d82eb01c200a2668c90d24b933166628c7e8e6702643994a3b89b228ea664c2d718cd331665f8c569657007c07481128d971b2c5954a61804a2982656d48b21be1ca486b416782ce32b265fc5f70fed23a60ef88e8995b0394a8a4a7d880e29f24f9c6491111132626489b68f571eac581417f804a1e440bf49ab842226aa04dc09b04351f3e19687ce86e304dc0e980010051087e10f89a886df0dc41b789f28aa7154c61a4a2b94562ef2655c2d30e1d329690f85ea97cf4eb4a654be58d3a1abc2d54bdb8f2a1a8c3324bcb8b4e032a57fcb0713f214a457f47f78b6e1fdc1294bbf9daa0cbc73a457f8afe0e4c39a4bb9853e16aa1b8c37113e529e653c8bc2975b0174508438987122bb45698385160d2e865e58aaa971750a41564b698bee325252dc4fb094928be5858a5b136d1f3e39387ce944b0d1c50a494fa6de450239ac735129e28bc1ec8a248aff54bc2bf49f5803e27d2580d0c30dc2431a29bcb090a6e2c0221cd5fd0871237e0898300904b237c4124b5d84621e648e7426b82be4b5cafd826a96ab080c8e0438996822efc1c48b54969f399479c827f1e252d2e32e8430968f24341b34439a8d210e49be85d306cd2b7e32a8ade96571b3421f4ac7958e27e2516c37b07262e2a4d9c0ed13652546516837392a209f41b94b13aa7a3d3a56fc0e705992b1e56f837f160d28ee93f85aa940b2c0c5008527162d0df650c837d147527d600e81b900b1243e48683628d2b044c182468f987a14a461845878d2a161c347438b921e3cf21b9c27b1de90dc61b88a0506e627d21b8c38b06e12a866ce814c93bf154c4ef4a0d953249424b2c96519ba28ec1c48a0c9533466c8ad851b0a3a1754a3a499f8c360994387826702ce57ea4b2cbe5160d)) (q (ReplayFast.packedGroup 6 0x1f1a06dc24501fa479a060c0870a1a01ec0c2822f0db60e9c1cf802501b6165c2de841d0e964d0c07e854f018213bcaf3931d05d6024c04e82ac81b7021c286839f03d606141d38579004a1b6c03d807905b24dd49a194a118ee210407e80db09de24ac3e240db83d615e43c280c183d6030403180da81fb08bc27988e12639036e8828ff71f420f1484640c183d608bc07988a7022a086c27c81b30b524c72043c5bf0a161414043819526ea036c06083ea81b716fc2858087032a4dd428284ff01fa036c35985bf032a4dd416a819500f608bc0c9802522ba06d405a808902ba0b64143828d1ab21a7c6e2878b219d0a1e075869f215a3fa486a8f911e6e16cc05440db845e064c0ae815f02b20b64a7b80db2b8a0de41238bd7047e2faa095d01104de417a06dc22f032605640ae94f7032a057c109820900f605b416c8a090d6e036c8d8812b051a1882095c1bd050e04ac3e395af1f690a360af83bb0a4a06d48ae4287a80a0a32123cad90f8e433a095cfe9210a43547c8903d1a9503f616c85bf0a16021c0ca9375045e064c0ae81590422082403d82470a0a13fc35686a50d32482c35194f70a8e1c7c1e88063004a24ac07e8d590f8a2fac2278ca681fb1bac3e240878a0a142c0438511010e142c2df94c526e9021e04385050a1608bc07e83a70d5a1a641cf8287030a10b4012812b069d1bae6df8fa111be324a1a7c34f1ab21bac5f5844f143a329a1a7c6eb069e3ed42278a7d1b9110b6143818501fa14141cf86ad074e021c012812b0f0a10b2095c50509fe4c84973812a885b00940c2842c8dd74eac6ef442d845e03cc2168d7f00c6086c35ec1b314c510b688090f9089e2d920bdca8508aa112c87240fd8d7a009416c83a10d420cdc18380870a0a13fc28585bf0f360a1c9ba8185034203f409580f5280a14940bd80771a4609cc71f417b81e601ec03c937505b21e6c012822f043605ec0f989550c4a0b44153842d0f5e53f46e9417b81e601e401284a5013e4c740d7817b18e22e2a095c4ff0a16332c09540fd804a096409580fd1f5e4474804911f21f2040c2d987a901ea3d320d0d20918de378c699412b845e23840d0931c81fb0b643cd8d5901ea096403d8079045e0b6409580f301fa086a095c02503e604aca7e82a70f5d03f612c8079004a05b4252809f263a03f40d7817b29fa3ffc87e8f4123fe3e7a143c0250a1608bc930828701f51af604385bf0d6e1bcc282850b05b216fc50486b70b522d4c626822f05aa0eac486840102ba036c0c8820b1ad618843e385250d7708fc7da45259ab2154c2928c310fca30a2310c1bd1ab2154c3c294812b6a4c42043c5050a1648fc0434511988e0304993428d9f5e4474804911f069e040c9ab4287845e4c9c01f80b50be1021e11786b30d4a141427f850b05b2021c16a83ab10ce05740c8807900f60a1c1dd87c7047e266c7da428787560b645ba81bc847f501461685e11bc906f61a78ad9223d021e16c86a5010e08bc34e86b30a0a13fc28585bf05aa0eac433815d03224dd403c807b037a0eeca028c2d1bd2266c1dd83ab08020dac143823f0c421b12143d4050f8e0eec0ae84010e421a1411780c301e6086c2528a35035e2a3c06182d9185a11f403080f305a2086c2528057033611641438bd5185e30d45d98b3d07ea502c3c6870b0c7a20f441a889710661442143d4bb050e1afc29286eb1556535c5de4287979e264c4c78c2915762eac59b83f528161c2c3ad828d0c7a20e441a889711821fe435d86bd2b920a1a0dec3ab0d0a0b640de8b7517d506f656c8b7916ee2b5c5408b591f6206f4ab64c2d97fa30b42928c389bd356d46f2c5e317fd378e36a944d00a611a438140878a0a13fc2858ccb010e08241059207004a35aa6efc0f311bd2dd6122899b86aa0d64079840113351546540855116e9375e0c8815902b6009410fd26701f5028605082ac843b087410f4dd585ae0eca248c53b190a1244abe485190a2153a6e5c02309de2ed266ec3fd1b952b0e92d8cdd26692af6325957a92274a7c489454f95262acc561854f15791ebe1e693c50f5d2f2e0c4803d030604ec5e54c5b84ce569c8fe8c5a981f4bc4607829d08024b626e9d0f9211a43d48719101020a412a607cc0f25e11cd673b8fa304fe3d7a096c12d0e6929fe8258a7f1fed37467fc88c321ed373e87f90f31fea230c7cf4dc19ede09c473c4cd78ede15225cdcb9b2b49226666b8ef904fa3a5a190cdc111320c8418e90129b8f31146e3913b07fe13726e6cfa31ebe3dec73b8f070b660f026e5c7e7075937267d08c939fee0c5c846412ba1f243cc7a090eb02563e7a643c5b32a1e17b21a5c6230e7e0d2a199c20d06651f8e39387e2988b4bfc1964c37965a30da546c56f151909362d9824c91730274643471785b2324a053c1ad014d0086247802085930154164471187fa1c42216c241085918de13c863680bf062c02f458d848222e22a5c58d0a950bee38b82fa946b08bc51a433383fe0cca3f1c5b50fc52b0662294688d2f1e3c34b469f8d3e562a28cc7790a3124461b589108aa7154c5604dc7865a517489d49ab93562d1a6e2cae1038a070c7824dc3819220a261fc0172879051e0a3919c95c33e2485681c11e610dfe58f8ae106fe280217fc30105fe045c90a46d38b421b4ca6843f784aa) (ReplayFast.packedGroup 6 0x3f7c0b687e71d86090492d8597266a167c4a1909b00f20e6c16d86590baa1f947c380350f52428c0c6815d0b661fac3f987ef22fa210c3e987c12372026c005800d101e3cbc15290910af241b409185f7052a0f84309480f891e02bc848409b8e1e424c224933529b201442e382411b2e10bc253803b095242544b6809b184520062d982150d611f9e2d9827f089a011c2fe47e583164992041c6cf194102060408079010513ce07684f28f7b223461547a99a0a062c7c382ab1e5e42441a28579037e08645ee8a808f4703fc02680150666076424e479b892e46423c8c79107d20f9c568479194b20f9452e43cb908a0f2a1f7c801105e0fba281c5030a3d029e3cd862b0c6a519404282ab0456029c33a81d110f21e420ccc78f033232623cdc62b0c6a351c11580bf0ade452407d47918ade27da3c5c75b2b9616fc3c580c923211e2e5d4850b2b951e16215840e8ef70a94407475f8eca322a3adcccf1b651d463c886648e4301ac4da471f8b6e253a043c08718951c2e0198a6f27c51c0e7608eb90e4e3b0a379c039032504ae81e95af02551bae52686e90dca405a36bc079076630541d443c98792262a36ac59b0b2e318a0f5c1eb26424b9a0c7c41b031d136e52592f124c112ee26d84ba8d7f0e342074529844a14a435f839127651af65878aef13f60e0c56a42958bee0a5235dc0790d2f0b54067468b96422ba4532864d9952357a0dec2d9291a01e416c8a4706ee55140de8b888c53533c6d0462186ee0e0c5a246078ece2c422fec02f1aa516c63f38d4e8b5b006400f80808b530e8404240e9809a03a223ac47520a6443a2cec43314d9156e1ae82668aa309e4a564547829e2e220eacbf31712538c5d2414589d6153a09ac22b03ce04d40a281d48a6f14dc7848c968a6f3e7c7a081c121f114d691288a70ae5146603c8a368a2318a421144a3894612843a544f98456492c0f0416b9d3205c47b1405b80b605aa279c65d110d134e1aa898a89771d7c1b444758b8e172c82e4157970e28cc0ab8a1883ab2e740ea442d8ece1dbc3a2415982b22d42206c3610dae49921f5c20b2a0658021ebd00b0cba40321e5c40d087d0f1e2a7853a836b06d41f183d6850f16dc14341b383662c2a1a5c74106950bb638988c6813b0274176860707950f1669f8b5e87771d24303871317190d3e3c58a5f155e178455643018482017401442ff804a17f217ec899132d09d666a8ef904ea417a166c02523aa1d1a146cb1b0975091e33b82fe848b10d496b422fa4ba1d948e741b5aa122a5a0d0c3c705f90606686831106563b0a03dc2d900f503ce58195b517fd03064b78a7b194d02ae29f8474813f31646418535189d021e92882cd15be2e7a03dd1e903a101e614680f500f20304043945680f30a3405593750b2e01e407982d505a2474c9ba859d0b36166416c807b00f20304043822f034204cc28092f1013e06049048c6f0e060bac3d18518813f0c0c04f8bae8303165c39181810dfe16742cc836106f2003ca02834d03a234d42ad41a18dfe166c0c9815902be05741808379001e06d412340ab869e141c0998143083a0a3403d8079018203cc16880ab048a239c607809f094a2ebc31292d9158626aa04fc07900f6239c1228a35013e4b641ff855a81570b4416a828d069e14040c081430182021c16c86ff083a02ac1bc83bb24121d9401281a08777050c37f913b048d0d3e0608087068e0304117819302ba057c04382d90dfe0b541bc832d048d02ae56e80ab128904ae095903c85d74fcca2686d524110a36146822f0182065c0ad8159004a499a146c22f018254ec0cb41858dd24482060c18501ea061403d8079018204f411785ac830b030405f80c1027a08bc0c241158b620452143c287202a16d480b42878b6616c42d7901881b315445b540c18182050c283818b023e021c01280d9014a333c16a80c30e960dac50e8aa917f508fe5ca81bd89822e3a0d9d5831605030611780c124c2375a0c2d26101f50456370868a81fb12049aa40c1818213ec0c2808701fa0c1c1d28397068a06f410c80f301ea08bc15682d1022a1de49c09209036506f60438345072e0e841d28307004a0b6427d8185045e127c249856b083a12843cd81a101e606ce16c82ad05a2045412c94050ea208fc40e8cb71a52199c72641158436044c45c40fd85aa009416c80c109f601ec03c8087045e219c07e856b26ea08642cb8599087e04541d580f30ef634d40e8411598ee1a5a07ec08705b2363406084fb10ce009403d8079030a08bc07580fd075603d4079877b0d7a018c0d99375043216642cd87a3022906ce27d808705b2127c3cd822f02da0ab41688dcf2a5a1f1c8cf8578822b1d7c2bc8ad9196103f60438d8d018200940c294a101fa03cc6b5857281fb021c24f849309420534012822f05b20ab4079821b013a4c74089864c81b72bf45828a5f0a6e2bea060c07b030a021c117850d01820e5c01280db09de4c7c98e834526f62d0c9bc40db810e14341a2937b01b5030616a80250182021c2868185075636341a48115037a03f208ac07b045e13bc98f931d22ee28d40d98b8318a212d44ad40fd810e143401280fd01b615e43c28114837b1c84043850d05b2036c0de8ad90f8e44947d8900b09a642620dec0db05b21ef40dac23f23e1045616c81bd0d76))) (q (q (ReplayFast.packedGroup 6 0x11822f7c651096211342c4929d006a175c57886db094e17042cb91410fd61fcc3f787ed22fe1f048dc916f0bde2c4c8c88ccf08fa558c9aa92eb054a41fa2f7c483106e133407685e91de91626776845322290dfe73d84531f6101ae22686512302080c1088191096210cc2eb8d4101fa11343289181040608440c884b1086605341b5842516062c5c58f8a0106fe01ac4db437fa91e1e7a07ec44d0ca246041018211032212c421985d30bae053425a85a30b3e165c2538b470b123a8c1bf80fd15fe17ae228844f1da103f6751837f0bd617bc76690cf217e156c2c98f350fd6333c152917f21a203f483945eb93f2268cac884cd119e0b5c5014589a7de1c043cb82da8af71e544bb444d8ca212c40a68cb8851f03ac3b8424da6aa213440e404b8a66121431f40439f72012c7878ccf1f763ecc32e8043089e2ff204dc65d095212049758223115d012e0258e831ece00ec7dc809b00f209341398e511eed093604d80eb051e3eec052824d1b6e3ee47b385b328f6113204dc28f1f76012c7418219093e3edc052824d1b6e3eb47dc8f670b66026c7d381c50e150a3e052824d1b6e3eb47b380331f7216cc32e8a87180e38c4075809a849b012c7418fb90086317c7dd848f0cba0a3c7db8493049a2f8a147cfb900963a0c7b3803b051e09cc4a18f76851f3ee432e8f67091a16cca57857b0fda16248b785eb049b113c7d9409b80963a0c7b38fb904e6367c7bb404b9f723d9c126824101363c3c42d8fbb00960dac2de8043051e3eb42ff81f319320cb41a38b790dd23eca147c85b1f760a3c226c2a71efd0a3e22c8fb91ece164c3f987c101363c3c0768db71039012e7b38f97049a16cc15385931f4e3dfc3f5808b22fa0a3c7d4844d00950a3e38791e5055e0a3c006485b9f72026c42d8f0e85030a043748175142d216e7b3858d84fe164c3f6916f08a6243204dcfb901360aac32e8fba81373ee404d8fa910b600fc67a82ab054a3eec7bf8f670bee093413f8c950bae0174240848b1f5a3edc04b81ed03ba1c3c162858c90b70b447b3870f049917ce2448c06808717cc0218e831ece09347dc45f380863a0c32c8cab1f52026e7b3809b1f71010e02183318c5a0862021c85b1ece3ee419880511eee014c7d480430cb23eec46f82730b66138c45088ab114a210c3fa91b911464f8c8e28615094e3c3c7d685f312f1216e23e885b11c23c3a42dc47d04323eec16c8cf5066201340278b2d113a122c7db45fd812e009401b8c37111a457444e44cf80f24ffa111c85b099d046618383b2809709fc023802f0bfa45043d2804b0136088c3f5878902324d1a4a1c051010124362d9865d091e460c2bd48e1891e08647dd48df88923eca460c4530b6600bc13c804502a62304718424d88a63ddc02288df049a3c3a46fcf7704f217241558fbb0b8b17149d448c18fda132c54548998616003244bcc010aaa2aaa446d517170a0134027889c898726fc2618b6e910b082c10181e28ee7221420183fd0ee601e416d47738a161dcc1ff876b07fa223405f80f505561d1444b94fd14ed225e12c876b0ef21be4811488da74a22163b5877d05561992419cdfd1c991e0e65690b3215a1c9485846d7aa160b5c3c1412f804a04ba27bc07909ed0d0615283d284671e4c119430f86820c3a26ec6310c460b54012873f00f21b5c4988c8d076108ce11991ce879313741e4481d80664e0a407c27328851f962fb895323791ea632e8fea8f4700cc1398af68e3f0cb45bc46f3867a142c19f46d38f624852179c2f30da518de005804305260abc8e9455b88a626ca214c76d0eca10a42ad442f8406084437943519a864fd210acd150a3503be0778a79071e28ba024c5c90b66011431b400d9fbe003481990a100923b0c2298045042a3cbc126c0ed02a508567ef90a1001a40cc13985c900923b0c155859321461fb48b793a880934284024844f213501267ef821500663cbc02482ab2145012610a8fdf214216cc00690330b9209cc32e85eb11561fd4024908921361bfc3748bfe80933f7c0198f2f006a3e1c024800d206642846cb818b06a21e8c183824c842b3f7c850800d206609cc2e485b326ce428432e90a30f5244ec3d49089001a40cc85085c91fbe09cc10a8d608093003481990a10b923f7c13985b301d61f948498049088a1c7c407881d110a1fac3f680f5108645bc797842f183a17ac98d84a7212a12f485184952b62461c836481d8e3e3f7c01980f51e5d203e38f90a10fca424c00690331fbe09cc07a8f2f2886428c3d4913a8e3f428476184530e3d1f9603c90a10fca114c4318ec28fcb01e4431871f9fbe03ac006903321423b0c022815287b7129c8b6400da1423f7c3f28ec304fe00bc00682bf20da0abc16982d1059e164c6d587eb214645f42fb82912122197457a83db0e3d1f9600682d11b3d184ea20917d115a0082006c00d1d860f86028812380760202006c00d21423f7c09185930fd6210c2c784c527a900368508fdf001a3b0c04d81238e1e424a006d0a11fbe048c844827d001a16cc92d8bf10b823cbc9f187ed22de17a410ac6e92135048e00690a11fbe1c3c849809b1d86014406782d51985026e2d9827f0b26113410a400d9fbe42842d9816d0e1e424c3f38ec324b64cd42ea87e51f0e00d4006857904a5003638790932142) (ReplayFast.packedGroup 6 0x1bc4d3473d84f21cf240dc3fd08020ec240bc42d0ea12006880912b0e4e44a23f0c7e1038607047a247e19a4a44023ecc069146d1f5e9da85868b530b542d447c58e4e16d43f047b9abee26b23cfc05301011e462498b988f030d6c4924749900e206c47b472f8c7a0aea2c5c985068d045637081150b1617a22fdc5ab23aa17ec3a4470d913e23b2369c48f1e32122c7aa86d309163d5438687811e1a1cbc44a47818916141c7aa4005800a094a397c5b709ca3d3a386c5051ead1b4e27d8f4a8d7f16dc35f46b989021ae235fc4e511291ae624591190d72141c7d546b9a22a120480180350902122c88c850522360cbc2da825309ca13ec88944e58fe2227c3f98035065e19a4272943e8c8707bc48140e7804a1b4a043c0e7010d006600c8dca89e3168427841878ee6061a199c20b066514be225852e8c7f18d4071460580764a0a2f7c0551041174e08b88b88b83337c5e245bb978255c22d1c28b18b9017e0c4805e818f00dc0634371807a0dc2120c2411241136601284d88af71014575452d926a14b2278c59b09e1151e16b86048a4f0094669451d8ace376a26ec4670299111e01987f688731124400401380262b4a1e2c649049d0ef61de896912d50e461c890bb088e3b421c8c44508a63b1a1b1c07907510c3e47d830e847f2a8cad042218f222be456d83e314d506666e28ae11e6e06fc7c840e381c60d8c0cc40e38c5618c4211898504320d8c071801500322d7c1108afb143e55c43528d8b0af108860ea8bbb06d618ac3c58aa50442183411f82d11b5506661c8862b12fe18c43118afb033227f21c8c1d517761e2c55282210c5618341c8807905a251dc50f823e872318ac6a3436383aa1e2c07183c4847f2eec5f18c9f165d038e0ea8bbb0c562f8c3c686310c1a108c4c2878b0d6600645528347044236ac03c8a3115f61afc41d88bd05a22cbc31e9543143e13741cc80e283ab0b5c16a8d4682fb205c600414f8a3e14742e9843c81fb03f403c8d05029e10e496b414f85b20b54a468079148e07541c682251a0a03f40308363072208fc0a7852710721f64321817c8a4f0b6420785bb0f021b34380439186c60b4416c82d5291a01e452381d5071a0894ac3946501fa01842bd8839106a1f6440f880700760e442a3817c8723458403c82d9148e52acaf386b928aa2cc48d78b8886c701e443141d580f203f443180792b0e519416c80eb0ee21dd45e440fd85b201e452380fd06d6075416a948d037a0e341c183910f8a54c448e86cf0a4e0d8c16e82ef0d15149e16c80fd05aa01e4523948d071a4fcc16c80eb05a253643b843038d5a1cba0eac0fd00f20b6452381d50a4e52341818b028a4f0b640ea80fd00f2291c1c68b0283ab0b6416a81d529190c0e1c383930f8a57cca9841d585b201e452380fd071a562416c8b1c81fb018416c8079148e503c16a948d01fa089429392590fb220e4671806105b201e4523940f05aa523407e82250a4e49643ec88390fae21c40a88c212bd6517a07ec07905aa033c07e4177aa0a2ff207ec0f500f20b6452382d5291a0894a07815103a201842e0880d0456168c3e2857b10721f6440f80fd02ee047c37f856d10e64dc434c92e10606170c0ea45a380f20b6452382250b46503a2e0c07905b20b54a468061148e0894a07815106fe1f142d1c47f24b21f6441c857b99c62ff223fcd6514950dfe11283e329ba1c3207ecb5b24b101ce2a684a50a9d01ae1bf8651230201ac07e844d01c212c421985d3086e175c0a684b50b4601cc2bd8d671aa230f41018211032228dc6a38d77180211fc5d0812107d21cd458145858cba325223fc20304160324981407386fe19448c08203089a08440c8847f00e6445477785ef1f5511fe2538651096236c40a6843708664604105820301c21134108819100d60dfc2cb85a30b3e299c2eb858508fe174c66781e10b82351c3ca82d70df213fc35685050a8a28746ac90ec8b83333c24f8b0315e23214ab8853b038a2e822c2c5d7054e0dd4581447f8db6175c23f82ab0b8216147378e710f46397a2e0c4831cd2321450245858db617049aa884f22de18fc57885851d2918fe2d18be126062e845028c85037e55c223fc6db0ba6175c23f802d0bde2bc415585c10f3e4d5442b884f0f7245bc31f8f171f8e03b444d479f89063c5c4608f2488ff1b6c2e0879f08fa120c23f8d470f2a0aac37c85051e151e7e9aa8857109e1ee48b7863f1eb2011413c8ccf225e208c780463f84fe16162d985ec80e71944258837f089a460410182110322129c2c280731ec60a9c7be8ccf1e1a120c076824c80e7175c2cb802d0bde2bc482e8045054e41fc039847d090646447a74073a6aa215c3dc8ccf00e603b47a745ef82e228da2c2c37f0ca24604101844d04220644070820b096210cc21b85a31dea39fc6678e6d09062f8424f93030bdd0dfe3289181040601ac22682110322082c258843306fe11442278eef1d3239fc2c28ccf1cda120c37b849f03c617be77c858983822e822c2c0350ca212c4228844f1dde10dc219814d0b2e129c2bd8efb262e16dc22784510b0a39b410780c91df22e840e18aa88b0b17d424093cb2bda45fc266919886ff113494e806b094e0dfc01a85890bde16142dc95610b664494ab18ef50a0a333c88f8b1308fe070404680ed1bc2)) (q (ReplayFast.packedGroup 6 0x942118015002e07441e588d30ab10816313862d130907f6070814683a3093c0e841ef808a1ef4a9041e3882206241d94191941e0db450d411d8c4219c208ac045045221f2082c6270c3e1e540128930813f00ec3cf407d804a306203bcfa31ebe01f473b859300fa1cd403b8fa51cee3d7c04f8fa10916114c32e85b70fde1fb48dc916f237a4c6c2718f7b1f3213447b6409f9ebe01f473b802f0e6a027c03b8fa5004a19742298105022a3e6c27d8191091e3c1c01f81ed012e14140eb80431c624f7446087ed1f323db48b7915b060210c48af811d0dc647947c4419180ee3e9432e807d0e6a39dc7af809f136a03b478382a516d23dea08ac0771f4a197403e87351cee3d7c2fa8481192904167af80771f4a11f424984a11f3620b4783407d9ebe027c03b8fa500fa045424984a11f363c1c9b988ad22fe32e408293ca822b3d7c04f819100fa11f403b8fa51ebe16dc7d081e31e0e125c7cd85f50cba07bc02187250c2222bc8b788b3113e04547cf41ef9f423e7c22784ff1f3a01f40f18f07092e3e6c03b8fa50cba11f47af85b7013e026c8e28f99115a1814175917f07b5078e7af809f00ee3e9465c8d9f1f32203c7b6419184e6367c7b6407d813e32e47cf844f00ee3e9432e803b1ebe16dc04f8f990b8e064498d85e704e61b847b6804300a2141403e826b1f4213fc2458f9d0a1e302a0c8c5c7082e01dc7d2865d1ebe16dc45088a5237206447bd91bd26ca122c7d0850509f64ebc0214191808a22948dc803b03c63e247af809f00ee3e94012819104e619f47b682bf00a2496c99a802926e6167c3da835506b635b47cd41919ebe01dc7d294430321078e2278f5f00ee3e9413e86e928863c1c0f180771f4a3d7c13e931b114a46e42e3865d0b6e46f4643848b110614147d041e3854a3dea0c8c2a51e0d027e7d181911cee00ec0f181911cee01dc7d2865d00f20b64431809f1609078e03c82d51ca2033c7b682771f11064603b8fa50cba06442d780eb08a6078c78382d10056221c7b6870f1f32163c7af41e380c201dc7d2865d05b2030c39a8b0c832301dc7d28191091e3c1a0c8c0771f4a064416880f50e1e3d7c39a8e771f3200bc9ee41919eda03d47af88c11ced04162548f9882030acc316932e813f11147cc40778b7a01147d18f5f00ee39dc2c987ed22de1fcc3db87eb10861cd42d982ab1e0e00cc15380251b9a4e9c2468b5711823e647d085ff1eda456c9278cab0cf2126203bcfa31ebe16cc1558f0700660a9c7bd803b0f3e3e6403b91410fd645fc62f8f9b16ae4e8203bcf5f1f4609f41398f891eda1aec6cf4075863a0c2418f8f5a808b01dc03a804504260ffc10284010326142c0a18acb188a2de203bc075008a0d34811825880eb314c022c077013e4eac0808d291a02011401d84ff0f3e096468b81051a1d01162858cc7272a34a46278191191e14146c3807704f2011403a82588323313c2858cc70b7e084c3be82170ed60814667879b04b20644332918102e2291a080c09f0a161df43b58101199e199442685b08203027c08081e32756142c03b83fd188632dc64d8c89019e05b42ca41e3813e1414102850b041a078c3bc821309fe147c08081ef040a09641098c4918e606442c441ef87fa033c03c93a50662260a080c09f00ee09c403093ab0a16084c102877909fe147c12c819114961b6c0f78ceb1b1e05c4080831710bd07be017827108aa2bda04fc81b111a027c03b8e5304e60ff40f78c83019e20dc03c80430f3e4e9412c8de70cb210e20f7c1fd03de39620fec0771ca609cc43985bd054e333c2118d7b078633020f7ce5300ee172413985c4813f2234439881b013e07bc4388c79005e07f4726883322821fbc8dc87f1113e21cc11d8e3f0e4a14543b08cb71b1e1dcc9bd850c8477141c27d8ceb10b609620fec5bd054e333c0fe84231ae632dc23e947a83fb333c0768cb683df01dc11d83fd019e20dc0b6807919d61e7c9d288c3112a37741988e190fd6105c2e5883326f61fa43358d8e813f2234439807707fa1724139809f019e01e49c493a504b20c1c32c86e1270d027e03b888d04e621cc40d809f03fa310c0f78c49065e20fc3f987c104a2092463f4251806616f4153842318ae11f424f9361038231ca0f7c03300ee09cc0f78c591ab60c643f8889f05c24d42124c03307fe100c306865d091e199c662937f18c907f6446802f00ee011413985c910e610041fe82592686115437082490bda0c1c45483ad0f6e1e8204fc0770b9222342008773013e07f412c934319ba1b84183824883fb1dcc03b8c49065e0b840fe409f911a1dcc99e807704e621cc20082592686337422a86e1060e312412884e518d24dec04f488d9a522274627888d11361dcc6638d2900ee09e4698841904b122766948d31103601dc20084030f3e09649a18d0f0dc211245d18b069137115412c488d991e313c69491dd1a5a114c4e848738b6634da438c07704e609c463c41018202040c6c2485b89ca386242bcaab278227ba40dd3430426081401d80410322206a426c07704aa1df410b83fd01ea1dea411c50f10450b86370825883ef21d417081f6906f062c06748239b5e4d021dcc3b91ed5208649484b28e7b33fc5da4075805a05c403a4419808a1064370873c8833115420c473da43a1cf240ec9cd00da) (q (ReplayFast.packedGroup 6 0x1f1c54a86310462473c3b2801303ba00e42788233083107760ee832c82b308c40ac8143032a14cc4fe8caf11264cd415f863b060918c63189593046218c403c81430f5a00ec184463b8462473c3b183d302861eb2318cb5d2b8a01e431844f190922d74ae2807909e218c661e85939802162e1f48aaa8aaf35bc5bc44f191f62ffa187c15f0efa1482009c84900262ffc28588fa802708c48e7876524ca2124ae28079032a1eb446c878108ea2ac400989fd245a28241874475832a009465e803710d5106603c914f29ee16b40ca43db8e0e2502154c45508310a562858076846746b44a1925c840b0574a2841dd846214cc4a08ae28157081403c8025031616f42808041130a04f40998dab0c4a46b41d384df0b7a36ac0f98025059e4cbc41089db184e13c410b870b0a4a2bc2041c2a9039a41e203ec23300f201f401287410106323403e823300f200941a588ce8153346454e407d80fa1d04318863500064dd4283858b065a065442c407d804a0d2a007c6a50c75000e0548ecd08ea03d4001847d055643440128037001e027c2458481219a42fc61b80ab00fa07741ed400388ea003c001820f2199000e23a90ab054a41cc15590d11fce1cac0fd88ad116645f444f8593000600d414a80e3076a0edc8418cbb21a6155c28090c88b273f9c23a82a520e60aac86881fb116e1fd42db90ab1036094a23acfe701523b3479a80330b260a9c86890cf0cba11d409145939e6a41cc0548ecd219e0ab42c9808100a6014485b903b088a366c62f90be8b2702a401d8ecc88eb3f9c86785b301523b340298051216e11d46d4844526cd02a686780a921a2003c7f3858d0b263cd43f791b925d61e6c85f40a9a34e018400780ed054e3f9c4a89073215616ccaa6808b015211f45bf44f3805616bc22984f290370ca4412880f8a16038a346c5910d191cfe2bd8a9a8d1328a45228689147d1c864e6881d0e4227ea15bc78f056d0f2e4d289b082df05bc0b890cc834b03d41e540f18a864fb40f640839276020c0d2409181e202444584611860e1844196470b8e1e14ea021c3290656010a340c03506524e62264c4c91605163ea579285121916161928898890753f4881848121d90f0649986d087730ffc0d684e284830a6c16d419989a20ab2071c0e31e0a0aac0cc85bf1036010a0ccc0e31e0a46447ae8f931f2a038c78284971f1a0a947bc85851cea038c782849701ea21b466683b910f21eaa071cf5d1f26038c73a81991f2a00ec04f8f8b101e250c7b540e39f26038c22980ed00563d7413f868113023e2c7b5870f19560b444dc40e388a603b432c865d1f2a16f47ae83c11f1a12540f985ff01c61234460858f1f223dac7c5873f04810f067ae827f0b66120c1e0870a905b0abc8bc4199807606644a183b88e170a9c7bc4199843211f47ae8f930b66333c7828c5f1f1a086424f81990e15208e11692cc90373e3c342832d068e206a033cd450952019c42345858bf209fc240858490371a147c986ff26b120662aa8bf51abd1f5e3eb8dbd177d1f5e74593bd1cdd1ef616881ec868703b42db93e30f4a1fcc005834285431694104821122c215f415083d286630cc477347b7973626423dac4fb23351eb60ff8cb48f4350d4975479fa086437213bc2771f9d1e063b183d08a6708c40ae8d3889cf171c411441984f21062002c32b0b7219a42ab8533118a233443287f5000a139a3bec079004a057c8ec92090326014c46c88188ef300745d647738aee12623b5cad316120f9457647618e4e1f5cb02474785ee0d1237dc6fb2b9e1cd63678a228e670e54628472f933e3a8a193c32717c11bf6012892a82e705cc491431f807a0c7c5f346e3935e277c4f244c389862d9236fd46f2a2d1a56403882725be1cba33ec3370d4a133a33dc13d149519e601292408c3b0abc30e920e8cdb040c2f6405780ae1eb231dd5cf0e8d18861aa8a228c230f242bc4371804a0dc2302c3291aad0c7e065818303120c7a0c3c0f5186d031667f930c80fb061c062807c8c0304f465e45fd9da6123c7324531933a14c22fdc229004a48ec2f845ed806a465412941f1806e075c184413b827604be0f8815b240e08a409781e08b9700dc49c405980b210022e2d2950bb216222d8d1b925d5169e226872318c102ae10580ab1b221694638426f8b4e09bc13e90648b4f405413b8fcc8b2b3c6469e8ff8808b01143c04589808a17ea2c0c045111515f602286948a7301142fe4515808a1ef2275c0450e6512ee02284ba842b011410a4135808a04d21e4c045079113960228bca834301140d044e3808a316a1b8c04506e1137e0228d1a81ab011406a449d808a27d224cc0450c01044e022811280bf011402f4439808a2112218c0451291100e022892c8803011448b43ff808a249202cc04500b10ff6022887a8003011400043db808a1bf21e5c0450dbd0f0e022853886db011433d435d808a19b21a6c0450c750c7e02285a6861701142c04309808a15f2175c04509bd0b86022849c821b0114086421b808a086a135c35d057e02720a5d5ad029509068b2824084b34bbc27594b484a3014c666424f86160c8c7c24249808a30240118b2a8477011439982a2842f2c0c4db84cd1639084e387957b09ad08361558205174e198c33086270c3e18b410684b703a108360228ba703d2) (ReplayFast.packedGroup 6 0xea402d80df0b62086a02dc795055629849f44059804a016401e81d903be4a5c98f8929029d01660ec81d3027a0524012803d043617040ec81d30436142c09e81a503be4a5c012875d0f2e31dc37c95ef1082016402d81ef05aa333c4be85688b830ebc2d8c0b722bd15a65b68c7b0ad10eb6ae083ac8b47401413f8ef083570ffc0d583b888eb04f4114923b08e915fe16b807917ba351a097c13d025d15f69898911000515de27d8ede89e740d48578ec509e642c2033cec5214e41bc8578067214913d601284f48aeb1c6c42a41c987d207222a8c5b7237901161048044812b005c04a42b78d4a0ada0d0c0150ef1009e10581a08033009c00c4333807a0cca222c2d528e5088e2228222847b08f43f2428d8f260a321eac3d50b81152e1ea85a2870709fc2a8409b889e026a137c26f1b690dfe1c1837e826b04d4a27440d82ba10322a3c0250f5d139603c84e4834307fc0d043619276233c17783608a2b119c4f342778f3e145413e82768a731b8c6ac84cd2b7114de2bf8ae48a67132458542378afa0d120d8c025265e107423381b1046e107c4ed45238f523fb228ac995202d13d6216869d16990f2e1e589bd15a50b86170808089df1d6cae544ed8a0e15e224cc17101c504760e88649093212dc07282d9023a58545aa82d7221a290c001449985b232e46558ea31615113685d86e121790ace505875083ab074426b8d4682df1b1c0e8411d8dfe16fc28584ff0d5a4c9c9ba84230a0a005c00d81d50dfe1a940ca8685241604743b286bd032a000c07186f712b2096439d854f15662414767816f0d110476351920b0e0215d4366811d0dee000a06dc0db041a187c31582d7054e16f42118017130a4dd401286630cc20b64159844d15522f82226c657120a4fc4218867500d616aa06dc0db089a07cc0ea82db096a200a226c0db262e18fa06dc2ab004a0a9c2de82d505a24dd44c2924b289e036c90a863f0cae2aa206dc5bd084600549ba951d193a07cc0a682ff0a96474c21e865711fe55c406d4095804602543ab44278b621fba20cc0e3065242c20c8c5450a8608248d0411d8ce204740c8430f852e0ab20c1c1830312086a186c87906190a8626b80fc846716fc33b8678842b292c00141dd9a8e318415941c1809e23f2091d161005224a421a85230971031e04f8c5f29e902d638795a7096d013e20c804f018e02d4285850500ee048c0f486bb013e367c0ee87ab14d229fc55587e1038225c2091c0f5016a141427f85bf018e013c20c803b004a0a9404f85150246125c0648d9f010a16b4040818d009a0b8410a82330ede03c40dc92052482187416d4233854a16fc3bd897d133a1764078893d240a06e210ac025082621241d0854704661ada091d327016b031c05a8123009e20dc0a7c2d7265d048e05a80c703161a5a05ac0c70d76027c03b804f0832367c0e8932f0f56349c9f4958d1a0e414482487db08861c9453f8bff09f61b8405a40c7809e031c20c80fd17b64cba063c419018e141c285874b009e23ec280803b004a048c00e805300a238ec4fe8b1516462c64583842721d2439c39290e2818f027c063804f01ea21b44fe87aa818f00ec20c804f02b616fc27f8505029e020402889fd280a01dc87e8ff5000643cc29b9561018d053e0128e3b003a0094987814f0a360854100876d252a2d4c150833c83df12cc48584b6818f0c8ca5340b5a1f6441c7fc90f70d7e4422027c03b004a013c299830f0eea1d9c3b780b5083a031c040801d009a21e424c80f50a7203c2063c025009e14cc18780b5083a1d9c3ba803b0a02056c04080f50a2a07bc43c8773010902d601d879b041e367443c80b50a1a13d427689291b4102d63cd887923221dd401d85010d0602d408785cf018d0c3e02785330076009418793750b32027c01284b109ae360c8db8c370aee18e2187c03b0942125c43c830f096224ac28684ef089a1c8a299c04f0b7e1e6c43c8ccc816b48245da80b50dbd013e02785bf083a1444299850702b61aec6a34533809e16fc20e851108321d2c29990f922063d0c880848f089e54da299c533091612347a345338b9614cc8838d9921f9172e8848d9921fd14ce3928c128a2300ec278c2d917bd013e01d842309e2119c2498419004a027c0408777009e014432486071b3a242ca6785330a22530c33d81dc8a6743e453f94048a2356e42928c2489e300ec27844198076317c20c84f190f2020220cc2190c5a0c32187c879029a46043839230861b03f499743098c522a82182c769115d056e1a3815a8467181c2e241dda09255420adc8fb0dfe1c7a085c07721020c8c1868fd6802708c48e7876716ba0094009815b02160774666801283bb01e45ae8231239e1d9c009802502b6556c444932e82b7005c2e54013828208c48e7876510920094119815b032a476caad850b002645140a18c450f8d004e0ad92990025056e11891cf0ece2d74012810b0101056603c81950f5a0c220a0c04100760652085c079003a556caea932e802705640ca8141046205640cb815b032a042c8e78765061e004c3b380251dce1444495937c82b308c48e7876516ba0b3c001807903ba00e4119933502b1077603c823116ba0b3c00187ad0a660ffc0acd57f042d004e5ae88490c62004c07990fa802718c411891cf0eca2124187940502b2))))) (q (q (q (ReplayFast.packedGroup 6 0x26b44e489d503b2273a013c14109ee0814285818b074a009c03c932f187a085c0ee82bf062908160a0820502b3027c27b930102b108160978027028213dc1d38079240e23941d2815903ba0afc61e821701822facab8844f0369056603c932e8283050437f850b02b1009e013820501bf142c37f4027840a043c1cf83a500820e9c03c80df0306009c26c420580f2307c2dc8677040a0e9437cc46f0b5a344a102c5b90cee064c35682048b731bfc60f84b1074a36ea26cc1dd265d12c6483801b09b2364c25841bd8b7206f2258c50700f213649978d47092612c48c0809f24c10156980805489b31414a5040178046005c26c46df883a29b2366ccc90429096612c8a4a8d971c9c1e346c980760b8207bc0f707fa457c1ff46c780f20bac07f46c5887a03ca35ec3071df639b477787d11d311a5e03c82d9146e2ef45988bfd17da4be4671468f8d1e294a2efcea305a222ea21ec5df0bc62c7a02ec05d1b2a10f4235830086c70d8ca9d83688d13141c3a546838b6e094a33fc3550822104c33f467b89fe0d1233aca11119d189631a86568c470b5c106862b15c9172e00d8dac86130374184456f8ade123c24690d68adf3cec2458f3684f709ec5a7453da30a4d4438185868a670164a65450d804a01042808bb50a3e1b2461f434b989a2d4c1a544d985321d5a264c01d002e0202217c9a9149e133451b441594a601a44f243c980f2575421784b6843f142c0ca4201840208440b0821e878f16dc51343c58a0a12921e1c50503d10d2e4878a12846f0e5411b426592760852126cb830d8907f615e801b082907761cf8cfd09ed06c607281fd110906a6600880b14a505f67a08edd0ab643ea091c9f1076104061e480c08157104411a40a388a22bc200dc0ab0b7a006c01286350c5a18946678495093e4cbc10b84b513ce0a9c16d84130822040404f870b020a079c0f491490146069c02085010a16048c498867b15e104160d8853882034cbc4f3821709661c5407291490a72585429d40ab8036351c31582d7041a086400d80ab042e18b408b40ab803602ac3168daa815716f400d8d4703a226141e280ab13ce156403595710416198c26c94fc815716f42118017130a006c6a381010cea041415380ab27e2145c0a6d4fd2ae104062de85050202125406d81170846005c153867527e253f4554889713d1040628585050b7a006c012810108fa132467d81dd09fe12d4385806b10a1040600d80db0c5a3694080401b80f20a9c16a801b019e333c23e8495093e18d492582d1264605340be81a915ca074e5548b028353492c16a8d1d03a505f60758079054e0b54667801b08fa125424f8635019e492c1689323029a54ec9f881d309fe06a20a6c2d500f2006c067849f199e492c9918635092a11f42de82a705aa01e406782d124960b64126850102fa15243b7814d02de203403b87e11cd633bc110c45304fe2c0a0bec02524960b6407581d32b6e05f4110816f15ca1d5455041d380f20b6407581d2849b0b5403c80cf05a254ec92582d901d615140d481d3839a50646ac95b90bc601bc2608eef1cda3a641268eb6839b0b6438589e929ea05ba0d4d5b7035228144ac90228353447c804907d1e9905f60d490771fee07347a1416fa91a20341f3817c8037074c2de84230036188c16c85bd0846006c132882b26ee05ba132c1d30b7a108c00d80150d9635dc2e541d38b7a0b64211801b002a0b5403c80cf07660ec438b82d103a613ec646919b193a4ddc52591d3087e32cc578959883a701e416c82d50b7a0ecc38b81d505aa01e41d98ccf2a4a16f41688985019e1c3c03c81170b76215c57841178aaa14ca007c00f2b9e231a007c0250696003a053d5cd022e36ac68580a6822f15bc10681d2821b0a5c56f40b5841607fc0868117068902ae055862d03a102ae31686490cc60a9c169862b041a02ac16b80790a6602d450e957113ce10a4655805507860d441cf853d0a82100c28640b580f214cc1cb80552ae253f49f88573078d02ae020850b0a0e16f42118a39015501561328055016901fe01d807e8ce31c3c8ad92511582466a31fc5a91b1103d607a803725aa320231dc411079118e61ed8c708c63125c2584629845a208c02c92128c47188c48c44ef8d6613ba2ffc5990b4a17fc36345cf93521334527457d881a4cd217fc2ff203200ec040912d00a22d9a17fc2ff0076341403c8531842e2f7c3d543d3804a14c217fc57d0dfe2c7a0dec5b71f81031e47988e280cf019c06380fc80cf16f415582d105aa0bfc0338423002a084c0e8406785aa0aaca9d924b0b7a0a9c03c847d0c4a18d424f8495157253d40de894500ce0f4c2e78a9511fe2c0a2e7c07905b22b943a7873f09822a421e9c2ef07a6482c49d40678722019c3a782ef14f906f6a7a82d9101a06f4a46817d07ce019a17fd53b249600942de82a700f20bfc75185cf08fa189431a849f092a2d1c55c8ae51342019a2e7c2d91d4606ca2e5c2d9105632742de81f308462a84a4942ff87a631b417f45c18372000213dcce504fa09ec73641e59ae234420d6c22d035a376402c81e48b6313242b4c47d0aab0b640d945318c7230ac01d8051005107666af88812489074e3528530834b1554a3f83e72549053e46783b10005016601281df03a6076409e803d02924a5c02c80bf0766) (ReplayFast.packedGroup 6 0x6c0628fe102ea114428c805c805b3fd40278e8d08a2011c01585af0a1601dc2df804b1fe618347fa804f1d1a19742978ff1005a3654620879b04bd00b60278e8d005a00ac7fa8fc32ae205f2023c02b1ffa012c7f9860d10de197402385071fee1d2c3928c0503b2300a023cffd0cd23fd40278e8d00ee011c08184e71fe1012e025850100ed012e025811f09fe011a025c4ff1fe200ac7fa85af009e3a342808077005a0a047f0817109f63fdc225860d1ffa2c943a592870e4a0aa46028fd7147a3f0c12d811a808f3ff40158ff5009e3a3403b815b05524a1c7e191e51fad00ae027802b00fa011c02e9106808f011cab8807d009600ac07b8ff90b6e011cab88ee1005e45043f5917f00fa2c74025904d21de1ae404184c526aa0232041cff9005e45043f5917f0f4e0a94260935520f1012e306817a808f2aa47fc85b700fa3b84017802b00962c7404182a520f217dc8a087eb22fa45fc02387a5099613149aa90ef01ef125c43440839ff20d0c7a2404b8c1a01f47fc8ee1005e00ac54a804b00ee020c7a280ed01ee4404156802b057e0b6c33f80c10f222ada07bc5b70c1a23c415687c1057e1fcc16d82530cfe0302041c04b00ee3fe454a85b700fa3b84017802b054a41e408582530fd645f48bf80f701061ae424581ed220243ec0dd84fb02e219b487b40839dc200ac9aa90ef092e07b40978082821701dc03e8ff900560c1c060832f23ca0d5436a910908de464400f8163092e4cbc043943a8097012c7fc40f78056129c06d90ef117e12a4157870f21c9036e24b89d8808f011c31b85d721c901f67fc80c5220e16dc4ce8ee1005e00ac03e82d701ee0ab406d847d0d72122c04b81ed220204bc23b88e90a0a1e541a283b302b503de16980c5220e196401582a51e8a03b42f990ef09aa1e44a8c88a722022dc437140db80fa031488386591ff23b8401790790bee32fc64a804b018101f60629107133a3b847fc802b05a60b5c03e8f45054a41e406d86b9091607b488090fb03be13ec282807721ee4f1c88440db8bee19640178cbf192a0c1c54a957118aa1e54310407d85a60314770802b01da03dcab8870f11fe2742038c0c500b900ae06d807700fa01c466791070056122c8808505221213ec6e840db805601c4667910709160cca03ec02b00e243ec0278ccf220e122c8808ee102e2141c03b407180560b647a286d31332123488381f32202006c03e402b80563d14667807101b601dc061804f1dc201e4041c1f7148101c68838ff90b6e013c77080eb00e21e943d38047209a11948724071809e2aa2015c0a5010605ec01590791ff2020c88385b7009e3b8403c80eb152a55c426882bf21ca23fc02380db00ee042c03881f782e243ea085c307018219fca0040db9ff2013c025402b9ff2020c88385b7009e3b8401580eb011651ec2fb8b7b1692081c54a9571076a0abc183870f04da43948478417008e07da046c2a520f1020e00d804f152a3fe4770802b215e036c24a90ef011a03b41539079010617e443a8323064a042c1da807719764422199c507220105ee7a280f79ff2441c0278ee115520d0a025ca950036441c2db8ee1005e55c428585010a0e43ec88490f7153227a43a5872501ee012c7a2817b0e1e13441578b4920f105ee0bd90e50a1e2fda07bd1090036441c39290f70cd216dc1838693119a1fd4341404b80b2010400d9107004a0a9483c804b21de025c3de81ed00f20ccc07b4145828a11f4198c2d903a2192401d95d4828b04742058229027a00940a24315818a25f2185c1bf15910ace062913e843700dc2784219818a44fc0e8420da04625840014205818a009415941b186d61ba49f78b1e82fb11540b88bb8829f0314156413fa37e1b2c3f885910e19027620e8678808b011404e821a826f32aca3440e181c22ef2072c6550d2103865ff8c6700f20384acf838906d60e3c3d5811701ca51a46558b7c81cb0314072925112fa4972072c13715ce19240129301282a12dc10580e5027e1dfc2068acf0cde0b74584864d14bd04de062897d123503865ff838f042d031616b86630cc2006c012861f10fe18b4313813703a2045c25b80e1018a08440a7852d152a0f24366414f8c560a9c1068d7881c304dc324835118c1031609b8c610c920d4425b80e501c200942ff801b0b7a086443f80c509b60cc20a2c0b9032504de30f8627003619c416c802510fe0b5c1558137010a3a8c8118003029e05f449d87cd0c4504de313801b0c5a04dc0a281b10b4e2d542ac41b1a6be10ea0a2c20d0cc6198430f8627003619c416c80250c5a18ac0af84df19fe0c2c0a2953324d204ac21987aa826f198c330861f0c5a189c012813709be10e42a0859d08e504de30f8627003619c416c802519a2198c33082a710fe0b5c316862b003604dc2018143032a0cf446c85ad0de211e209bd45706f2371c3e3800280bb017431a8d4680ff27142668b9480bb4cbc0f9805d10f2585202ec05d1a8e127c082801b05fa085a02ec05d093e351a02ecccf03e6009400d8d47265e06c403f84b30ca204dc280805c826f333c0f4407f8362460202ec41f265e04f409b807f00ba3a8c10b41dd86ee0d4a085c10b003601d2085c50b03b901d6085807501c60ca41898fd483bb006c89d41d99b264fa40128a5081bf009c0c480de8283)) (q (ReplayFast.packedGroup 6 0x32fa084c02b0cba2aa42f34009805616cc2fb8615115e45bc45b87f52ae23a949c786b11c62172403b8009047a17a4343812881173acc2fb860d005616cc11c848b091e3b7c73384fb0a0a3b6c7728edd1552106c33486e10a263b14045957110ee3a92045cee5005616cc045834906aa3ae418c853d0da1022e015915b1dae171c20b8ee500363b8c75985f70b6608e4084816700ee0cd475c866b0fd2228409340218116105c2e3802082cf3b9474688950fda45bc8ad801b1dc6049e76b85b5005623fc32e85c70bce046e3708edc8213006c77182a51d1a058c77285b7021201dc44a87eb0fe2204444f8167024e3b6c08d8eb90cd623bc2bb4127912a1fc444f943f024e230a0b3c34906aa0c6c75c4109854a058c7598ee500363b8c2808edb1dba059c75c810902de0d246a483c11026205428787ff0fe23b5c341882d0e1d05be76e850115323b6c8ad88ff0f923b5a0b3c0591dba140454c8edb00360d548f292d91dae141c9f8850f1dbe1d2c37341639dca006c1838319065e3ae403b835523ca016496c88ff0a0e4fc476f874b1ab100a620880288273006c1568045857e10a416d83950822104c16495a700890086247865d0b1a00cc2d985f7004232fc11e88ad060e45f4149935d055e0ed4171826d1d7104d638784d1055e184c75941298a163b92091c79527de482c1698734821703144c340fd87020e1458f40f984a221b465140dd8b7e1ada051c67705aa0e6c37c408380363d1c2d78f15055a04a43f38f2109a23cfa039c07d126d012e2338cd709b900a61ca83fe802b00a403e82d10096119400d82ad05120dac03982d52a76492c09a82d9004a020c00a8acf172205bc47f8696802b0b6421180152af60752041c04b0052006c156807d05a20b54a9d924b026a01e42cb85990b7e099c8e992030a2e0d5400e82a3083a141ca4c85cd173215542a781cc809700a400d82ad00e601f416882d52a76492c09a82d90096020c06e957d190a55c424780f90d56107432b8ab305da071455a853b0cba141c73e80a3027103e603e957100360b640128bc711ea2a840b740dd85b22c7404186db003601f406e802b0cba3b8c7fd904f1e8e114c3d140dd85aa01f4a9d924b026a009406e92b50b5610742aa40dd80360fcc572408380360ab403e82d105aa54ec925813500f20b641d8854b26fe020c58e8b1f2ad6006c03e80eb005619742ee843d1dc63fec3d3904e810701f492580792a760ec42a5801b026a0b64abe8c852ae2123c32b84a5010615ac353408380fa321400d957d01d60c1c35e80830cce27fa041c01b00fa55f424789730bea1b743e188b7234a14140f2404b805201cc2cf859700360b5403e953b249604d403c82d9004a012cabe8c852ae22bc424780830cae2acc5208123038a06fc1f9853b156a14d432e833502d62e5c73e408380fa2bc4ab8807905b22b3c0b780dd10c22e8451583e70351012e00d82ad00fa0b4416a953b249604d416c8b1d00965624581404b85b22c742cf8597003601e401280dd154221849bf8a05024630941f98bd0805300a4025808305b201f47518b1d0b2e167c012953b168e0b54925813500ce155489c8acf17a1020e01482d901d611942e8877100fa54ec925802900960ab42e8846509ae04d454a82d505b205bc03e828905a20b5447c80f707221a5a025c04b0052167c2cb807305aa01f4a9d924b026a0b640128b471d46155431a806703e62a840b781c11605019e03c87b680533594039807d004a00a431985551d46012e2328066805301cc03e82d12496009402592b50b5600a413386b518e900a6156829d05aa01f4a9d807906c23a8c03e807905b200942df8347067e043c020802901061074acc408382ce0852025c2ad00fa0b4416a953b249604d49bf804b0b32455c151801d23a603e4751946906ce1dd48c084410105012e03e82d1055a01cc16a953b249604d403c80250b56180c07c804b08ca2f644a8808385b20a3a025c34905b201f4a9d924b026a01e40758ea306ce2c743b2808301fa14dc015843d0cba3b8c7fd904f005e012a07ec6b30a4d020e16c808281f301f403c82d904ce233c7518083963a55ac89c407380fa0b4416a953b249604d403c82d90b421d5407c807305e6099c04188cf1d462c7458f80fd055a15bc89c937f094a195a07ec2d900fa3a8c58e80fd179a2b94263862481fb01f4075802b1d8a3f8481a88fd16e5020e2d0807d05a201cc179826701f2492c3aa859b05aa54ec09a869b067e0b3416e8ea3010501ce07c807d24961d542cd85a50b420b4416a953b026a01e40758307004a006c156937f05461f2c2528089003a474c44788f500e6120c32b8f431fee081c88140f980fa492c3aa85a50b420b4416a953b00f203e400d82ad054600748e9888f0b4201f416885a524961d5407c801b055a0a8c00e91d32a764dfc2cd82d5026a0b64075802511ea1a6ca6794a10612574c0b795710ee103e6a8d86772b6503de03c896081cb13cc798408d8d9e0684a60807d08ca080467840838d162bca03ec07923ae1aec07c807d013e1b2410480fd05421dd422d80e52a92233c001407d8d7601e427f85bf01fa0b5406e83e12b0e027c63881ef08be1a74350834b042901765638a2d06f9012e3d99256808f1974015402d809e3a347fa802d1ff6) (q (ReplayFast.packedGroup 6 0x27aa0efc015097d077600a8c3c83b3005425541d5802a351a0e7c0251b05073600a8d5c8397009449441c9802a270a0e3c015042d070600a8d1e836700945f241ad802a1eaa0d2c0150e41068600a89d2833f009471d419d804a1eea0cdc025123d05f6012886a82f700943964179804a17c20bbc015093505be00a8d1882cf00942704163802a10aa0abc01503d9055600a95d482a700545964151802a4cba0a3c02525e102e601280b8826b00549844129802a4bd2093c02523a9047e012915e823700948ae40cb802a032a088c01505b5041e00a823481f700544e040f7802a271a06bc0250b55030e00a89ba817f00544f140bd802a274205ac01513b902ce00a89e080fb00544eb407b802a271203cc015135d019e00a89ca80af00544f2404b8ac606b200ac04b002a01f411580fb01ae0094a9d924b05d6051c27c404b817e005600a802500f2019c16a805707620ecc03d801b00fa030c05e80b3054a25d41fe804b2afa55c41ea865729fa122c29d856103721acc05a404b85a20054061806700f20b5402b83b10e1e074402592b7038d03ae12e81fa80af019c07b801b07e601ec00a80eb00ae0a9416880c305aa01f4083865715664fc454985730e15041e03d806701ee0e6400a80eb22b6015c15282d100fa006cabe80c305aa122ca7e8b930e1503de16a807b00ce006c03e82d101d61c3cab88a8f01ee0bb450e40f785aa0b44075870f00f601f4ab886a5143903ae00a80c303a2135c99394a080f70b6400a80c30365015e03e80a4802b005402b404b809601f403c8a4b1211015e03d82d50096287402b407b80f6019c069c01b0d4a31dc46340a5800e00ac046c27f005901ee0338015099d012e16c804b17f9015e03e8aa88097012c03382d506d6074406182d10d2e0a2400d82ac8097015c03e885d011a019c1b5807905aa53bc5de954b106a209c41e87df155628dc00d82d100f60c1c09084cf07521b3c02582b70d4a2fe417681cb174a0fe42a691a91afa0b7426b925106c5012e03e805700ce01e416a807b060e0ea442e8aab146e04841688b310c7a2c0c046836b29de2ef4aa5883b117a20d4403883d0fbe1e349258c0103922fe495b804b17e62f840a88819112e123c1bf92e90cbe07d413c82ba80f7015c03d408d95560b545de83e300f700545b2404b8abe012a032c71d1495015e012805701862f8202bc0b3017a019c16a955706d614646718839103e11f405282d9020e023402b82d1166218f41fe81b300ca1ec40db8435038d019655582d52aae146403e8ba501d60f64032800680af041c5f9805705a22cc202bc63d0a32054416c847d1556019c16a955706d6338c41c881f106a0fd411280a500360a941fe81b30336015c0d280d3180201ec5c480eb2486566c389867d118e133a075caab00ce0b54aab836b0a32338c41e87df044a006c03e80eb174a35541ec848b000e48040a98ffa811b0b648b0915f05a22fcc5c48b3100f606ca039cfef04fe4372033c06700fa0b54039808b8bd6000a033c2d501ee019c04686a300f20b6404584d7148d0426861865d2189041e03e80bf10b901ee12b81dc80e70b6403980c32ab201ec08382d917fa1e3405f8aab0a32029403c810916ca12bca74815501c6067c0ce854d29962fe45d281112641042616c80c300fa09a40ea8127022d041e16c95590a320e340d9407b85b22ff403980c3017e53ccaac878d15561464052807d022e324441e87df17c2225c6aa8155039e177c5b2811f19b501ce03e8025020e08ac039807a820f041c16880790212085403e80790e5e0832084c07d023611940848d6514fa08fc58141098f1e046c084810705b22ff403c86a50d86055c09489f915da15545028179159e51b2094c07d024f1194751411b85a2046c352878f0df601f416c80eb08b63a8c3b8411b820e01f4168924b2a76049c6b2811a824f005453e8079020e049c03e8003047e2812093c07d2a76579a084c10700fa0b44925953b0d9e2a7c2e182dd19e20424145811b80f229f412a811b100e12bc59880e31b4e1b1c1098bec823701e4a7782d9106a05dc5de410980f253bc3a78bbd04aa0b645fe878d081e20d46008ba5104e1c2492a869514e1041e03c8015020d022e16c80eb0ee2135c1c6948c810b3214247957c804301f40424009809e001e74680090056001c1538ee30cba2aa45fe400981160dac004802b000e0a9c771828905ae0b4c1528e6702120084ab8827309a23b5c47f87a11db24dfc2498ce1177a2cc460089d1019a1e1c20482b480430a9c7718e67004200aa084c02b054e3b8c0849571004104261538ee309a222ec76b83550f422e6476c408b952a00ac00382a71dc60a9473380219552163a004c2d90056001c1538ee30cba0b4458e957117fa1c3c47f40079d6600ac0038ee3003601c454a80eb199e399c2b4954c800f3acc01585b30cba17dc0458615001222b445b917d0fea001c0848a950b7e00ac76e811b1dae008404d8e670f363b6208dc02b0b661c3c8f282af1d7245e42858253062e01da084c02b0b66197430a88b70fea1ac414a4007805616cc75985f70cba022c30a88af22de3b9408d800715522d2a003c02b0b663acc32e808b001217dc30a88ad115e45bc772811b0212171c76b8811152a04d48ad91e51cce0d2475c8163000e) (ReplayFast.packedGroup 6 0xc01f810b018a038c0b8811b04860cb43c18a2482371414196834710b1014606382a50cb2565408d8fe5214e00bc09a80e306520f1c3658050826b429c06286590a0e142c3c190c706560f1a08dc11b05a6000c10a872f2045046e01f810b018a04d405d84a10236065c1018559054e087c3c1413589020472095cb4116b104a61c7822481f7285407d806915b50426395872905fd03d622a84491dd1036e20e80d681973be4225911e815f025c065409b82220afc06482ac811f4fe40884027837e02bc00885ec8017031c0e6800b004e023c04d803b092e0c34040409b804e023c2508497013e1b6c0018227062a0514085802101ea036c04d85250a9203c428087ac8137435404d90b881b7000c58090c3218213fc22785431ab1023e013808f01b604740ea40db8916120486085051601023e01d8187012e05f40104027811e009c08e82b7091e141416840278db6009c010808f0926027c18a92d5028a000c01d83e1099209a4651812b040a10742788525054e11b4392819d04ee142c3d6408f804e008404f807102a2096c98084b729b20754249841d08ce19040e3828b0256498c136402780e2257c04f8027011e01c428284a503a9023e03883c50239009e0018287089a1bac1688b010952199c8b483088017000c0e680c700e2002c04f808f004e04247f290c3216a257c79985b7089e171c2f388ab114a1fd48dc8617009e1f54028c72b218e141486040278076009c27883150631009e0a8809f260200ec08880210afe08c4ae28027163e04a4249846708d6154c08d812b03260144473857c811f027c04782ed092e061c0a280db0d924c041168110811f027c005800300e204247f290c3216a16dc22785c70bce22948dc808f163a09bc4f38267054a41c48de848b03be12c4860408f8006430c22785b700e2042485a85c70bce22948dc831518c24fbc15281350aa241c2005c00300e217d4240808f0a463fac2d7809f089e116448a8fe30b8e088c2f3884f11421184421800b1145023e04781c50b6e013c182826705f2199c0198a870faa0ca44078308860b01c4047804f013e1164182831518c20c669f7825c860b180422c8305109208c48e7845d2a610c16240845902220ab498082970cae12942589530811f071404f8003011e026c13983e1206d023e152809f090242ec83a8443011e0f8481f41c58902000c18281c521ba1f8c02741c580060c142db81c50c32141486a872b009d07162db88b70fea0712182c65d089e0c149754309a1ba1e8404f90bc84df40e47f2827321850736063803b00e20f841378268838b450401a880e82ef16bc2139140818f071476a80711da605dc76480c71d9e001c745868101c600142808eca838b01c476981771d92031c76780070a16038c3408e8a82ef001c18480e3039a125c7328ed100e23b4c0638ecf02ee197440288b511220714395855c839b031c76780711da6001c3958177023a142c3a581cc86133b4400380c71d9e070c0388ed30e5605dc32e8309092e399440288b70fea18147454309823a2acc3c58c16818f141428380e31daa01c476980c71cca13ec76593d3000d031e07180711da63b542da81770942065452082a5018e3ac474587d70e4e04e20bbc0711da6122c24085fd1d9e3b2428284fb02ae05dc76a8ecb0376038c00387271a9a3a2a0a5c0770296001a11fc4e5047d02e605c8ce681a730fc0fb400f8d4a034c00742f3818a24f2176c74d02ad0bae0628816839b073460942e3818a4fa20bec13d02f90a1e306828685b7031427a423f80b208fa16cc07123f50936062866484530bfc77f4227818a2672107c071129907c62da87ce83af04f42c1419997ba0754029c2270962089c1148053033207c409d4199827a240403882292492057c0e882ad05a60faa0afc56d044d014e113856d044e08a416c805303ae00040cc815f087e165c107419980a645c410d81d080a70b6409e82d700e208a49248ba70c5e4a6402987fd176e0b6c0cc824c85b708a44338a0d087e168425d42d983a2192409e82d9174e12da16cc227027a08a401f81f10bf5089e382813d03d233640e8821b240d05be0388d92815305bc11380a880cf1334033426384c6044216accfd02a10616190818516f10b461c58a3b124d06166dc818522561b9488f4055a2b60152166c14304950b2606f8194833719140cd42bb818a25f43248889007e258c08f82f119560da215bc0c50ade0472113c22700f108d63038234856b197435c4139806a03aa00ac0150271011600a804481b7005406d4071802a01c20a0c0150281009601286de8553005421742a7802a1f6a151c02512250a8600a8414820b005408241a3802a068a14ac015079503d601280f4851f005431f428b804a18e2055c0150155029e00a80a6850300542e7426d802a14e2134c0150a61099e00a83d284bb005497b407f802a01fa12dc02507b502a600a80a881e300540784241802a0902124c0150dc508fe00a831e847b00946ba4239802a130a11ac0250b8907c600a81f0822b009408a422b802a0922112c015258903be00a80ee843b00942c44217804a24fa109c0250e79083600a87b8840f00546a84201802a156a0fdc0150ef507de0128d2a83eb00542d641f3802a1e12074c01501d107be00a821c825b005409641ed804a)))) (q (q (ReplayFast.packedGroup 6 0x255c3248d6308d210d437e842101ad022e0298cf9072a01f400280c5066e0bbc6938007105253f202ac41f00fa001406284a508d2192437e843701b5014e067807d00aa014c0728649056611c43cc80dd01162874027807d01ca192423882b30f32033c02a805301ba022c50e802b062a49740b680052ae2001c041c4530402020a072c053019e06b407280211baa3a8a072c31500a6015403e815d06d20394238823305d5039616b808b035a014c50e804f2ae103761d9946904c9022e09e808a80a70154067807d000a031418a80e501ba0bac09184a507c2047c15985150f32014c08b8a1d03d204f48a695bc822f0f840158117000e114c569405380fa001406284a5023e0acc3cc82eb019e44ec60683b300a628745548d58823f0014062811e82470374072807d0926279c2768238823f0b4c5b082ac81bb039402a80cf00fa042c5048b530bde037432482b3096e1e6492891ab004a0eb206ec10b01ca08e40d682a701ba09343cc822507ca045e1f080a481bb08e4067810b16a6282402a807d000a0314325898d157a037400e859b0a0a142c252819d17d6481c03240e5819e01f4072867701ba0b6c23840e59956045c03e823905661e644f384690c920bac02a835f06aa00140629301096e080c15680e50476492450e815a822f0bac02a8355019e0cb465582d701ca09741129453054d039608786490082073a045c07d000a530a02ac0cf0ffa015403082d706f2002a02ac117019e1ff403e808b00aa2d8c0d6824d08e22a543cc82a707ca0892045c0cf0ffa01f400280c51d4606b432482b308e21e641bc808b0ed6039208bc0cf0ffa08e402a85111d462b5a07dc03b02a9032e0658ef2819f033c0b740f58e4e03c66888d2103c9033e322864702ce0b8a042c49318c101f606780f500a60cc408b8085072e0b5c07881d1184e55c407d820f00fa195a07dc0f101ea0214067839703a2309c0298331022e0b5c03e8bc315660f9c60940cf823e033a03ec07d01e2001406280fb2afa321427d85070a0a1ae424485a312e634bc35f8dc0821354942828344819f01f452580f505ae0ec4067810900fa4b5c8cd8cab204613ec07d410980fa4434042807d12961bda042c2d701ea02141d987950752305435486990cf205ba042c085021214141024109866201f407a82d705a604bc042850b240e498427f886701e214142a281d10a9e192425c870b023e5012042c1170662048c07881090109048e19880f505ae01f407882e303a2156419392610a02219a03ec07d018a03c4002865a80fb047c198807d161630445f085e500da3bd208fc7950431047600280c50cb23bdc7348eed1d2a17d422340f581e203d4084c9e703a103d619880f1023a0314002865b12be0c5404281b127de0b5ca44845101c103c6078833101ea3a8c08b40f585a60cc407880f5021232ac1de812308a2031c16b88bb133e2f64a0281952b2604ac13e850b064a3bf2084c11701e20cc416b80051d4609ec09180e1018e03b405e40f581e20cc44a8811681e303c4324816f01e20cc432482d7022e0efc07a83b300a6287405240f581e20c5408b82d7066200140628109055a0e5c9ef8055010a49bc1938af0819703d40659110821303c400280c5055a13549ef85cb0b9a0ec2042c005018a021207dc005018a124207cc061001503c60029187029d016e0c08006806f053c002c005004203ec16b8053006e0c5411382a501f20014085804f02ae16fc50e86a105e500de0788005004203ec16b822500a6016c12e810b054e074401b8269018a013c25083e702122aac2f2880081f7016c078800500c20b5c028800a81e3086c00240ef886208da069c0ef2b6d02ae1ae8395069902763ec80bc811b0164a1b80d2803f256c4ae4005803e032404682d7000a016c1d8803f0486007c02c851703a2027411e824514962bc408b409d85ae016c0d3805907620ecc178867b0f39007e07d80bb05ae04a401f82a5044e12840ab8005011a042c0a2801f02e6027405580f10a02047c1cc8063170613fc052857915ad047e27f8517029a06b2055c01f0156047c1138315093a06e40008ca302fa223c20e82f282fb1b6c1cc8063014a56dc5c0409d807e04a407d80bb023e0b5c1528227062a001404682fb079e0d544bd809d02dd05ce0e58558828b03ec16b8129011a00140a286490c6205bc15d83b2828b03ec1138129007e0a9405d896305620b5c08581ad026b53f40524129800a023416b83b102de191c0cd40fb800a0b5c0d1808d0216016c1d883b3213a53f400380a50b620692046c00505ae042c029808d17a2074a046c0a50216001416b805329fa089c04680fb054a0f3c19a92068237001c13f802a81f7089c1a0408d80b60b5c0eb810b143a2aa4003802b011a2c0a002c0050f2a1a8c12640ef9ab201b4124400585ae001401f831501f6055c07780bb00a219248c089e716aa19d2077c0ef13e6068a07dd27112c1014612e81290359001608580c5023601447f690b1218a001407180fb0a0a13ec00190df219605cc46140fb818a3fb420c80e32162031c86b81c301f613fc86d90cb04fe251a07dc0c7018a1e0c1a38a8324e203ea002c5070a02142c86b90cb000a437a08dc03f018e042c0628157012e49c4001811b0a0e140428583710f06067c347411b892e) (ReplayFast.packedGroup 6 0x2e40108171018e0ecc01580711df6019c0b1852b0dde1c9c277812282e3041c07cc06f00a902e60cc801d01f202e20b7c2b52af905a61b5847512c1059614b8cf282c305840b2823d0c5d03ee14b80ae80cf2ef403380fa82cf24bc057415f894214ea0adc517068d056612f80ae82ab104c31d411f8db6047a0a8c6ad01b502fe19f913b01b5023605f808c829f0c8c03b414d8a9a04120a3c33709a501d619e807501b503be0a084130822184407780da81db56dc07682492832154c26287bf183505162f18e9882830cb41a380da826f1c4c954413580022a32099c29507d20832095c6b92029047e2f2811e82532abc553852913d9018e98080b2803f1b6c00780631092007a093c29b0e6d048e02b84cd010902fe26680be823f10f4085409b9d32197474d4005800a026a047c005011d04760028158822f00141644115800a0b5200ac005002901160028044822700145fe40df800a037a088c0050d89041600281048217001458e4107800a0a0203fc00500fd03ee0028bd281eb001412040f3800a13da076c0052b7103a6002820681cf00140fd40e5800a03ca06ec005069d036e00281dc81b300140ec40d3800a1a9a067c00529cd032e00295b4818b001454840bb800a52ea059c00502a102be00281108157001455f40a5800a2e52050c0050165025e0028bb08127001459d408d800a30e2045c00514a902160028c3a81071abc16c87930ce608d2040c17108aa27b2035c3b526f1014e393802a80a32c6c3c9839b06d9008e3c581a2803b00140ea4001807e0014000856b03a90006002805300e2003c3a58607252a570c357869d003a00041d983af059e1e4c15e8411043a014411a808d004602ac089822b095a01aa011c8eb004501461d783b3059e19fc38792d70a16008e0028a4b17d60a5456c8ef48003001400e80710e961a7435795c30c0e014c152800f0002008c08883ab02ba0204162826304c201440d98115015e11a40a84081800a49840fd402380020074038874b0d3a1abc94a860700a60b3c3c982bd0e221044125857f043a118c2ec8081004605e2040c57f00fa02ec8c8407d8b82258a000c01d00e21d2c34e86af2b864a543038053054a003c02c823f03c604cc05d814700fa0b3c3c982bd0e2246b410e8463037200042ec407d800a04446d183aa803b01c43a58053043e014c3c580710e96570c152807d003a008c0498097017630fc07391ef284e01d406c82fd15ad01f600280530f1601c43a595c3252a0a94007807d0a160204123808317b225440e340838e1e13a418082cf020e044a040c36500ea0dbc14a80c680fb01c4ae19295001e3a8c508836f2046000a02ac005038d014e0028071010221b4128804d03aa0014693856b0d5e1a7430382350f2607ea028c1270c16035a00fc3df16f1006600282a8801b0c44006400585ae089c18a801f0032014c06780550016018402880052b26096400140518032014c28295b2800b006400f8055001601f40298acf00a2034c00280c5094a3cdc86a845901da114c0a04055819e1a7a028c05100f9007e00f801900a6033c02a821501f2564a00fc10b003e01f40298051800a20a200fc05505ae020c067801f05ae01f4042805080ab05a436c8521003204da00fc053003e0084a59801903ea0b4c20682ef07c20c543a9401f8032007c02a95b705a6186c06782d701c2032c041c0cf0032494418a925d12c1015600f80830359007e02980cf00aa022c00f409d97b20dca045c083019e0b5c028408380fa4b0c159405584ea32ac06782d70196038200fc553071e0e4cadd82cd2831006603e80cf00320b5c1d8815f02da014c002801f02fe53f402780070056020c03e80cf00320b5c1d8815f00a605fc09a401f800a014c06282ad00fa007c19b8227114e0f440ff820904160154a1483c480ab033c00c82d70762014c32484b7013e1d6200fc2d3003e192407d808b0032014c06782d7076201540a1834480ab01f400c864900a6033c16b83b1066a0bdc17a926100aa12da00fc07d000a0314169808b094a33a4156829d05ae033c00c83b102be02a41b58225035a09741539429023e4ec40db82dd1072007c40f8c7b014a09541f395471511022e0298ce9000a0314156829d053e0a2416b807d019e00641d8815f01520dac2498143083a107c27d83450e8e035c10982dd0ba601ac11281ad04ba0a9c9d88839106a207c403801f014a0f9c54481f9259629ca01bc0f52af9007e074858080330064029839719f20e54067807d000a031400f833705e20d541ac835705de20a469381c1083e00dc26a8a5b02e6147c0d68a4b2b45007e0298397019e007c5ec801919f20014062808b1dce027405080da813b279c04e81ac81b7022c113807d083e007c029803709aa182415f88c90b9a06bc23d8649039d022e03e841f01160c540fb408b80fa014c1cb80cf003e2f6467c941515e206b200fc07d003e022c20f831506d207dc108846b0ab1022e03e835b0ae249442eb94cf08d2036a00cc05319f200641a4830700fa11f400280c50cb204747348e951dee022c0198cbf05de135475a408b80fa11f400280c50cb204747348e951dee3af492980330fee32fc3f585911d6a204417483b509a900660298397019e01f400280c517b2292c36c816923360064a678a5b0116)) (q (ReplayFast.packedGroup 6 0xc195800c8007001406d8015008600bc27f850b000601e4039402f805e00ec02182cf000a036c0a086ff01760454283803924e2025c1904043805e001406d8411008619dc28580cc8087023c017c015000a036c02184ff0a1601e4017800300e703b4071402f800a036c00a80430a16034401d8355075204bc0ab8c270165000e15580790016000c0718419005e02a419485b7228200ac85487f302061f4c09281bb02ae05dc8534043802a0aac00280db015e0a940398043021e140402c853310ce055c04380b28087010c01580f917d219740854015800a036c03d850b00f20054071805501db0ca407c4015800a005403d86770a16036c20880cd80aa033433f82c5028d01ee00a800501b603b40a08071021e140437f80bb0a0e061401282cf055a01ec6ac8d69045a4a246c087650e623112076c015011f001406d80ed01fa015401d808e81fb104c1aa867f058e190a076c00501b6010c06bc0f900a9005600280db002a142c03880af04be034602a80cd81f20ca405c4015800a036c01d8015003602bc12f8055011f2b1407c401580e6001601d8005002a0ce419b819500aa0b3c4a8872f08fd0056002808f00aa03e419a8015055606f4202830700760a94167867f01e202e4abe803715e20dd444a803501d61fc444f882f0b0e0fc437081bb02ae1ae2047c0050dfe0b3c0098114800b001419b8335002a0a9405782af00ce0aac183805501f2023c1aa82a50141023e01d80f1017255f41ba8035112a17dc3f587f322fa1f4ca0e82910022121a002c03b2b260054155803b00aa3a8c068808f000a4c9a047c01501a21acc00a815700aa00ec068850505fa16fc33b8339015e3a8c16380f900ce0aac0668cdb011e05942ba915b01ae17546b284ff0a3603b2068c03b00aa3a8c07c806705560c1c0a0810f07ee141c0ab82fd0e96033463a87b700161e0c017827f21b634ec86140cd825a03f200ac30700760334202807101a20cd419b8015225e06f402a825301f202e401b8c850fe206fc68140d180760344a2b83390329034606682cf01a21ab408a40d18076015406682cf1d46034408ac03b00aa3a8c4cf8a4b12a103463cb86fa819b00ec0668335225e0c1c19b801b037a094c3f791b90fe2227c0ac805501f203c4abe80370f8a161c09f85e10da50336057805500763a8c038825e815b033406880ac81fb001c2bd80c681f300ec08d40b9807602e2039c0db00ce00ec37f80fd018e015454a832b00e502e605c827f05cd01e618e814e80ef093c5eb403b80760152026c0f900ed00ee03182cf00760084031823105c207d42648849004a013c038804d055a15fc08a80130226212403c83a10bc2155a08ac0710f260a3428283ba80c7027c03140f9862e40a2026c02101f201840268849004a044c08f83a1024209cc32e8114824300842bf8078823f0084009804d999a013443680af01ce195405940f986d609f4666886d009a00ac18e80db01f202bc07381270ca603840bd845a81c3009407040f981f2008208ac0db023e002c00d81211d5a56340c58114824321b400d8120823f036c005801b023e2fc4090c00706520c441958e811d8231f4114411f8036036c756958d2b5a0ca42998f748203040406d411586523dd2086cd6501b5041e11692e481ef0b3c0494069804228dc05e8b0300d20e3406340c38ad60072049c093159902ee03880b58a161a22049c0b501ee003c59f8a07015e03dc0618069020e002c1ce809308220e8c59a800f022a1bd459380bb021a03242b694c3229a140a08ac0af01ee030c034810700160e8c1ce809308222cd400787972bde2c9c086c0db015e2cdc05d851d07f6237459c40bb81b602ec53a410786f60e1c06d8b27015e0c0c07b40bb817604840a540938186132c04940b58186024c26580b481ef009459840b99ec63dcc1388e7e816b02d456680af166a15fc0798025074202e406d40d998f6142401b40b994e202e401583dd07d22ca409b8c0081772cfc1f48a7481732ccc2f08112816b004c057403982ba08c40c98231235a08bc01c8942815305d424c40a1822a02ba031c063015d005e00b80ae812f07ac6ac808d81be009201bc0372ae101fe2f081a080f74c840f5937f032101be28580be80db068458f4057829a0072012c057004a008405c808d023e03640838055003a07bc295806f07263b4403680db072a2b3c03f86d711b501b6015810700aa01bc00e802100e20fa409081231cfe142c6934057804a02e4046811f015202bc0338961276205c441c884b020e02cc980852b084a115a012c08d00ae019c02a838f017602bc05c80a9023e03640598025014201b43ee8255021a00ac1ec8096804b00740598057015e12d4234930101720234054805500ce0e3c9d8883911aa0b7c26680b50866009202bc0550172023408f8057002601e6015823107420a3c06d80c10146010c68440578172036407c808d023e02e40b980db0056015c03680c70736104c11883e900f2029404282cf08c6536c0494079811a047c05c80f902e6036c01584cd00af01c40508079059e1e241f483dd0186015c07b8b1b19da1a1403d86c10e9223420b9c3a1002505a60a180da81f30dac00940b9817215fc07c416380de006207cc021011a047c083852b01f23bd205cc08d02d202e4083811f02d2) (q (ReplayFast.packedGroup 6 0x4187403382260014183803194fa00be0238ffa803f000c0028307005a481c930802f004a0ef4079839f0c9e007c8ad8166805f000c0168005080e06d407d92148053000c8048e9708aa4042013c0031d36405422a900c804702141f480aa802b000cab880c103b60c4c00a40178cfe0b141638154802b39bc13c8f588023000c80a8053202d001602a80db000a16a4031800581b6001419d8015008a00dc00883a3004a02ec6004011808a55c4057829700220e940078149002d004605782c1054a0114642802505320a5c0a480412ae20cec19a8023076200cc008402380060104abe833b0312017c098818300fa1d3c3a585650a7e195c2448972802b000c06d800506760cd400a957d2ae20dd40ed871901e1005606d8015059e0e54014870f2b4e082c25b80b2802b000c00280db055a016419d8335015e00541d2800f18ee235c01680178006005a00ac00501b60ab401e8059066a050c0178547001a0004008400d800600b2002c0db000a0114006801507420e8c15283c315e214142dd8856802b003406d8005015e0a5c07a8045054a1ab42df83372ae2009400a86b30e9d005609d862f042e0ec2006c00501b60114578800d015e0a5c0788037068a0a9464295712afa00d45678023004e0e649bc80311b8604b2006c04501e200dc1a282a5190a55c4167841108260e841d183950126174c0f0800d163610b43a280ef01324a02006c003002a003473786e1061500d600180db000a011401b82a5190a55c4abe80af052e00d43c5874b0cae12246528972806b02bc14b80db008a03c41a282a5190a55c4a7e81bb004e1b6c1cc93790b0e232c3e080b10063000c73793d31d25009e0128c008047000c8978397074a04bc9bc80d30b2a3d8c0f89006802f04b404d80c48023000c09680d31d31001606d836b000a0b3c1d083a3072a009402440058006001406d8505005a0cdc05782af00223a6c7448e6f1d0e3a5c1db85f705221cac0e183ee802302bc1568027000602bc2df82ad0a0a00fc01683370d661ab404884ff0d4218740738011005e0ec42a3835b025a02dc1514011800600b4156812f240e055c1e6865701a604aa002c00301b60d14156802d0022001425180c90942009c057867f020a057a008c00301b60d1474d8e991d2a39bc74e8e870dc21c9c2fb87610b0e176c46288cb119a45f40c787d310623a4c00882af015e10141ca806b07d900462fb809305260a448bc82cf0022121c0334005868a0ab400282af015e03a433f83a1072a2bc401b80f100020056018800d80063f2c0b5825714410016156836b01260b3c033800d002a00143fd883b03e61e1c1504015801e10b4011815b002d00161b58093059e003400a80350732001201ac15b15e200dc078803187061b8452b4015800600b41568283002a095421680950045005600190150506405c80582550e4e05ac56f808b149212f4520400d81260e5c002ccfd03a1000e038800d0a1600140018074801b001400180be800b001406d8055002a000c07c80310746003c00682a50d5a0d1402c803f02a6151ca7e400d80aa0014006403181b6000c01d8025001a0a94018957d06ea16dc2fb804300b2214c1a280b9007231ec01a813902de0f1a021c03b06ea00fc00a815302ae010c2838501000214ec0f68d58808700540d1808902ae00ecabe85f70b6e03e406d8003068a02e42828035278631ec29d80eb090a1ae413f8eba8063003401f82a5004a03e406d8015000600c40a985472322165c00091d3059e1d3a018c03f054a000c01d813b00b21e2c05b8bef10a60d1427f8c6b054600bc1678413072a012c271402fab0202ba006c2ad01b60114006814900060422006c03b2afa321492987ef23721fc444f80db002a003419d848f007603c4abe87c501f1003607c80b9037e123c559400580aa003400280f8801b000c006827f12dd0056001802f002a0a94021803107320e8c0504031802a010c02a836b004a00c416783a1072a0126049811317fe006405e8285171100c60578027892e12d40594015800600543798026805f01bc03a4027802a036c0178055007609f413f80c6802b0ab40218045002a00ec013800f01d20e8c6008055052e0b0c14d803718f603e406a85670e9d009e1568043008a0c1c00a847d000600ec01882cf052e0b0414c829b00ce015407c8c852afa16dc92987f30f82009c1d888eb00921a1419d85bf0172085c0df816102510126001803b068a00dc0208c0100671d7c0fb4027860e11f40b6802701720cec020805f0262062409e807d0e9e1594a944031808a0c1c089828906d600ec04980af0c7a0e841ca805501f23214abe803324a61fcc3f787c1237202b415c88090ff2207c026803100aa03e4049811300921bb412b8b88809b015413881a103924c5400c40058a160012021c0db0086000c026850b044225ba026c0db000a035a00ac2ad08fa009400a804500760e940b8800700aa0c1c36d8c852afa00cc92987f30fde46e40248031867600c405c4049807655f407880370d1a469200ac0db004a010c0b880f3074e037c12f80148087000c01d805b0a16003201cc5bf0f3500be017800300ed00be28580030b0a1ce200ac0db00062fac4b7800d08aa0124001801506520b9200ac00300990036001803b000e0ca41888e72800b) (ReplayFast.packedGroup 5 0x80050016001c012800d0005001e005800500aa0084000800919ee003c54a80230b26058c2f180068017001402a8021000200440128ea30006259c02e80f713120272001c11300aa002c03f80028023000408640098012019c002800100d10026002805500ce00040b1800b071a0062002c0050012000408b400580122124033800100c20044002800a802305a4000814102a200260008013004a044c000807101c2000c32e80088003006c000400d860e2592001c0031fd500260018fec800f000c74c400587020152000c0071a0a000408e80248003001c68280010afe001c6828001000a019c00683e5026a3002000c0071a0a062c00280010736002401482cf266a027c28280828013001c6828001088a062c0c68061000a0c1c60080110146030406e83e9001100460038005002203741f4804e800f005400b8003000e005400f8413082200741d3839d00aa05c474c85e3059e024c0d58e8504ae029200ec0250029001e00a8007002f003c01240078006005400f8005004a0e9c02a8171000e05140114015804e1e2c00f8c0102260014013857f002e01542088413073a0b3c0d5957d0c1e00dc00e850915e20c1c00a8ae30cee4b743a186f6803b007c0138c01002e01541ce8413082218a463d82cf0771005e00f8027180215fc089801d003e0b3c0028307075e015400f802b006e005c0328c32805713f48cd8a4b005d007600f8027180215fc00e801f020e104c2088005060e01541d780c9055a31ec0f3914d09d60b2c1354029860e10b40288578804f00ac0138029001e044c0028307075e00bc3da8a4a8053007c013800f00561044002830703fa000c02a83af059e1ccc525900b1d2a032c03640278056007c2098005060e30040168029073a015401380ff0a12036463b8400804f000c0158c01022600141838027008e04cc04d402d980200ac002830700ae000c7fb81331d2d00ae01580b5005900be00183d6805b007c1d3802980520012015c01f074e00149308029018600141d380290226104c20883070c0e04440804029822630042c581110055009e0018e9b202a40347fd8f6507d2020200fc01f003a15b40018005060e007c018802f00660074013802d00521cac00180a7075205c40648cd90d9e3a5428681a8805f00cc0018113003e001401780a718020f940334033806a00c6097801f800600c4007801f000a00cc016800300ce01540b88145019d00ce0018031001e00ca01ac119000900c600283070766007e00f808d0003000c0028307022600040078030800300141838035000206d4006403594fa03940154001815e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33780 : (runProg 6 (evenMask 217) (s33780,get4 s33780 0) p33780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4677 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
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
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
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
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h82 h84 h86 h88 h94 h98 h100 h104 h106 h108 h112 h116
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s33780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3522,(R (R Z7262 u82 82) u116 116),(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R (R (R Z4933 u48 48) u84 84) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5785 u48 48) u100 100) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2738 113),(R Z6620 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3735,(R Z7567 u94 94),(R (R Z190 u84 84) u100 100)⟩,⟨Z990,(R (R Z5111 u48 48) u112 112),Z990,Z990⟩,⟨(R u40 Z1927 40),Z6023,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2958 113),Z6746,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3994,(R (R Z7727 u94 94) u116 116),(R u1 Z414 1)⟩,⟨Z1285,(R (R Z5272 u84 84) u100 100),Z1285,Z1285⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z6182 u82 82),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6884 u82 82),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z593,(R (R (R Z4574 u48 48) u100 100) u112 112),Z593,Z593⟩,⟨Z1405,(R (R Z5604 u48 48) u112 112),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6416,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R Z7096 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3577,Z7303,(R u65 Z26 65)⟩,⟨(R u15 Z761 15),Z4990,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R (R Z5832 u48 48) u112 112),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨Z2787,Z6668,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R Z7631 u116 116),(R u65 Z239 65)⟩,⟨Z1069,Z5146,Z1069,Z1069⟩,⟨(R u98 Z1968 98),Z6068,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u106 Z3001 106),Z6766,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z471,(R Z4122 u84 84),(R Z7845 u108 108),Z471⟩,⟨Z1301,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1301,Z1301⟩,⟨(R Z2240 u108 108),(R (R Z6216 u82 82) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,(R Z6921 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z630 15),Z4722,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1432,Z5661,Z1432,Z1432⟩,⟨(R u113 Z2531 113),Z6464,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3320,(R Z7124 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3620,Z7341,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5025 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1817 u97 97),Z5891,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u63 Z2824 63),(R Z6691 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z288,Z3832,Z7663,Z288⟩,⟨(R u88 Z1158 88),(R (R Z5188 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z2036 40),Z6098,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u63 Z3025 63),Z6816,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u106 Z500 106),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1337 u94 94),Z5509,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2338,Z6246,Z2338,Z2338⟩,⟨Z3220,(R (R Z6987 u94 94) u108 108),Z3220,Z3220⟩⟩,⟨⟨Z689,Z4825,Z689,Z689⟩,⟨Z1469,(R Z5716 u100 100),Z1469,Z1469⟩,⟨Z2594,(R Z6519 u94 94),Z2594,Z2594⟩,⟨Z3378,(R Z7176 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3694,Z7393,Z141⟩,⟨Z960,(R Z5065 u84 84),Z960,Z960⟩,⟨Z1894,Z5995,Z1894,Z1894⟩,⟨(R u88 Z2889 88),(R Z6714 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3868,(R (R Z7700 u94 94) u108 108),(R u79 Z341 79)⟩,⟨Z1241,(R (R (R Z5243 u48 48) u84 84) u112 112),Z1241,Z1241⟩,⟨(R Z2104 u42 42),(R Z6150 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3085,(R (R Z6836 u94 94) u116 116),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z550 79),Z4458,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1388,(R Z5545 u100 100),Z1388,Z1388⟩,⟨(R u106 Z2380 106),Z6286,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3247 63),(R (R Z7048 u82 82) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4898 u48 48) u112 112),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1510,(R (R (R Z5757 u48 48) u100 100) u112 112),Z1510,Z1510⟩,⟨Z2665,(R Z6592 u116 116),Z2665,Z2665⟩,⟨Z3458,(R (R Z7227 u82 82) u94 94),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3539,(R (R Z7283 u82 82) u108 108),(R u1 Z7 1)⟩,⟨(R u79 Z747 79),Z4966,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1628 u24 24),Z5793,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2745 113),Z6626,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,Z3742,Z7577,Z194⟩,⟨Z1023,(R (R Z5123 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1934,Z6030,Z1934,Z1934⟩,⟨Z2978,(R Z6751 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z426 1),Z4026,(R (R Z7731 u94 94) u116 116),(R u1 Z426 1)⟩,⟨Z1289,(R (R Z5276 u84 84) u100 100),Z1289,Z1289⟩,⟨(R u106 Z2181 106),(R (R Z6190 u82 82) u94 94),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3128 63),(R Z6896 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z603,Z4619,Z603,Z603⟩,⟨Z1409,(R (R (R Z5613 u48 48) u100 100) u112 112),Z1409,Z1409⟩,⟨(R u49 Z2514 49),(R Z6430 u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z7107 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3591,(R Z7321 u94 94),(R (R u65 Z34 65) u97 97)⟩,⟨(R u79 Z785 79),Z5003,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1782,(R (R Z5853 u48 48) u112 112),Z1782,Z1782⟩,⟨Z2793,(R Z6675 u108 108),Z2793,Z2793⟩⟩,⟨⟨(R Z268 u22 22),Z3799,(R Z7637 u94 94),(R Z268 u22 22)⟩,⟨(R u86 Z1112 86),(R Z5152 u100 100),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u40 Z1978 40),Z6079,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z3005 106),Z6775,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R Z483 u42 42),Z4147,(R Z7849 u116 116),(R Z483 u42 42)⟩,⟨Z1305,(R Z5444 u100 100),Z1305,Z1305⟩,⟨Z2252,(R (R Z6222 u82 82) u116 116),Z2252,Z2252⟩,⟨Z3196,(R Z6929 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4747 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1441 u84 84),(R (R Z5676 u48 48) u112 112),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u113 Z2538 113),Z6480,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3325,Z7144,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3647,(R (R Z7348 u94 94) u108 108),(R u1 Z104 1)⟩,⟨Z879,Z5035,Z879,Z879⟩,⟨Z1826,Z5958,Z1826,Z1826⟩,⟨(R u127 Z2840 127),Z6699,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z293 86),Z3847,(R Z7673 u108 108),(R u86 Z293 86)⟩,⟨Z1167,Z5192,Z1167,Z1167⟩,⟨(R u40 Z2043 40),(R Z6104 u82 82),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u127 Z3045 127),Z6821,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4354 u48 48) u112 112),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1341,Z5519,Z1341,Z1341⟩,⟨Z2345,Z6260,Z2345,Z2345⟩,⟨(R Z3227 u94 94),(R Z7011 u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z693,(R Z4849 u100 100),Z693,Z693⟩,⟨Z1492,Z5724,Z1492,Z1492⟩,⟨(R u49 Z2598 49),(R (R Z6524 u94 94) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,(R Z7184 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z158,Z3701,Z7397,Z158⟩,⟨(R Z966 u84 84),(R Z5071 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1900,Z6006,Z1900,Z1900⟩,⟨(R u49 Z2920 49),(R Z6726 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z3878,(R Z7704 u94 94),Z349⟩,⟨Z1257,(R (R (R Z5254 u48 48) u84 84) u112 112),Z1257,Z1257⟩,⟨Z2109,Z6156,Z2109,Z2109⟩,⟨Z3091,Z6852,Z3091,Z3091⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4498 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1393,(R Z5550 u100 100),Z1393,Z1393⟩,⟨Z2384,Z6292,Z2384,Z2384⟩,⟨(R u127 Z3251 127),Z7055,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4909,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1519,(R Z5762 u100 100),Z1519,Z1519⟩,⟨Z2669,Z6599,Z2669,Z2669⟩,⟨Z3467,(R Z7234 u82 82),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R (R Z7287 u82 82) u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z751 79),(R (R Z4975 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u88 Z1649 88),(R (R Z5812 u48 48) u112 112),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2774,(R Z6655 u108 108),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z221 65),Z3747,(R Z7587 u94 94),(R u65 Z221 65)⟩,⟨(R Z1045 u22 22),Z5135,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1944,(R Z6035 u82 82),Z1944,Z1944⟩,⟨(R Z2989 u42 42),(R Z6756 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z441 65),Z4042,(R Z7791 u116 116),(R u65 Z441 65)⟩,⟨Z1293,(R Z5286 u84 84),Z1293,Z1293⟩,⟨Z2192,(R Z6200 u82 82),Z2192,Z2192⟩,⟨(R u127 Z3153 127),(R Z6901 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4678 u48 48) u112 112),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1413,(R (R Z5639 u48 48) u112 112),Z1413,Z1413⟩,⟨(R u49 Z2518 49),(R Z6440 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),Z7114,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3604,Z7330,(R u1 Z40 1)⟩,⟨(R u79 Z790 79),(R Z5012 u100 100),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1789,(R (R Z5859 u48 48) u112 112),Z1789,Z1789⟩,⟨(R u86 Z2797 86),(R (R Z6680 u108 108) u116 116),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z273 u22 22),Z3813,(R Z7641 u94 94),(R Z273 u22 22)⟩,⟨Z1141,(R Z5156 u100 100),Z1141,Z1141⟩,⟨(R Z2024 u104 104),(R Z6084 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3009,Z6781,Z3009,Z3009⟩⟩,⟨⟨Z488,Z4186,Z488,Z488⟩,⟨Z1310,(R (R (R Z5469 u48 48) u100 100) u112 112),Z1310,Z1310⟩,⟨Z2295,(R Z6230 u82 82),Z2295,Z2295⟩,⟨Z3200,(R Z6971 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z657 79),(R Z4770 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1445 u84 84),(R (R Z5702 u48 48) u112 112),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2543 49),Z6492,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3345,(R (R Z7164 u108 108) u116 116),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3665,(R Z7352 u94 94),(R u65 Z117 65)⟩,⟨Z888,(R (R Z5052 u48 48) u112 112),Z888,Z888⟩,⟨(R u40 Z1836 40),(R Z5964 u82 82),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u127 Z2849 127),(R Z6704 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3858,(R Z7680 u108 108),(R u15 Z314 15)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5224 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R (R u40 Z2052 40) u48 48),Z6120,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R u127 Z3056 127),(R Z6826 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4386,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1364,(R (R Z5528 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2357,Z6272,Z2357,Z2357⟩,⟨(R u63 Z3233 63),(R Z7029 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z697,(R (R (R Z4864 u48 48) u100 100) u112 112),Z697,Z697⟩,⟨(R Z1496 u94 94),(R (R Z5743 u48 48) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2633 113),Z6579,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3417,(R (R Z7191 u82 82) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z163,Z3716,Z7426,Z163⟩,⟨Z973,(R Z5092 u100 100),Z973,Z973⟩,⟨Z1911,(R Z6012 u108 108),Z1911,Z1911⟩,⟨(R u113 Z2940 113),Z6732,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3883,(R Z7710 u94 94),(R u88 Z382 88)⟩,⟨Z1264,(R Z5260 u84 84),Z1264,Z1264⟩,⟨(R u106 Z2115 106),Z6163,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3096,Z6862,Z3096,Z3096⟩⟩,⟨⟨Z580,Z4522,Z580,Z580⟩,⟨Z1397,(R (R Z5573 u48 48) u112 112),Z1397,Z1397⟩,⟨Z2394,Z6336,Z2394,Z2394⟩,⟨(R u127 Z3255 127),Z7064,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4920,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1526 u22 22),(R Z5774 u100 100),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2673,Z6608,Z2673,Z2673⟩,⟨Z3493,(R (R Z7239 u82 82) u94 94),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R Z7292 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z755 79),(R Z4981 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5823,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2778 u22 22),(R Z6662 u116 116),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3767,(R (R Z7624 u108 108) u116 116),(R u65 Z232 65)⟩,⟨(R u86 Z1052 86),Z5139,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1958,Z6043,Z1958,Z1958⟩,⟨(R u106 Z2994 106),(R (R Z6761 u82 82) u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z450 65),Z4086,(R Z7812 u116 116),(R u65 Z450 65)⟩,⟨Z1297,(R Z5301 u84 84),Z1297,Z1297⟩,⟨Z2235,(R Z6211 u82 82),Z2235,Z2235⟩,⟨(R u127 Z3164 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z617 u108 108),Z4698,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1424,(R Z5653 u100 100),Z1424,Z1424⟩,⟨(R u113 Z2526 113),Z6447,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),(R Z7119 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,Z7335,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5018 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z5869 u48 48) u112 112),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨Z2806,(R Z6686 u108 108),Z2806,Z2806⟩⟩,⟨⟨Z282,Z3823,Z7656,Z282⟩,⟨(R Z1153 u24 24),(R (R Z5168 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2029,(R Z6091 u116 116),Z2029,Z2029⟩,⟨Z3018,(R Z6807 u94 94),Z3018,Z3018⟩⟩,⟨⟨Z496,(R Z4210 u84 84),Z496,Z496⟩,⟨Z1324,(R (R Z5499 u48 48) u112 112),Z1324,Z1324⟩,⟨Z2321,Z6236,Z2321,Z2321⟩,⟨Z3208,(R Z6979 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z669,(R Z4781 u84 84),Z669,Z669⟩,⟨Z1454,Z5707,Z1454,Z1454⟩,⟨(R u49 Z2550 49),(R (R Z6514 u94 94) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,(R Z7171 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3689,(R Z7374 u116 116),(R u65 Z128 65)⟩,⟨Z934,(R Z5059 u84 84),Z934,Z934⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨Z2859,Z6710,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z331 79),Z3862,Z7684,(R u79 Z331 79)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5232 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2083,Z6139,Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R Z6831 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4419,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1371,(R (R Z5538 u48 48) u112 112),Z1371,Z1371⟩,⟨(R (R Z2370 u42 42) u48 48),Z6280,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨(R u63 Z3239 63),(R Z7037 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z708,(R (R Z4879 u48 48) u112 112),Z708,Z708⟩,⟨Z1503,Z5751,Z1503,Z1503⟩,⟨(R Z2645 u116 116),Z6587,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3434,(R (R Z7222 u82 82) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z172,Z3727,(R (R Z7441 u94 94) u116 116),Z172⟩,⟨Z980,Z5103,Z980,Z980⟩,⟨(R Z1922 u97 97),(R Z6018 u116 116),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u113 Z2952 113),Z6740,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z3959 u48 48) u112 112),(R (R Z7723 u94 94) u108 108),(R u88 Z396 88)⟩,⟨Z1273,(R Z5267 u84 84),Z1273,Z1273⟩,⟨(R Z2135 u97 97),Z6168,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6878 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z588,Z4542,Z588,Z588⟩,⟨Z1401,(R (R Z5582 u48 48) u112 112),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6343,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z7070,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4927 u84 84) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5779 u48 48) u100 100) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),Z6615,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3510,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,(R (R Z7269 u82 82) u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R Z4934 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5787 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2739 113),Z6622,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3738,(R Z7573 u108 108),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z992 u24 24),Z5114,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u40 Z1928 40),Z6026,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2961,Z6747,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z415 1),Z3998,(R Z7728 u94 94),(R u1 Z415 1)⟩,⟨Z1286,(R (R (R (R Z5273 u48 48) u84 84) u100 100) u112 112),Z1286,Z1286⟩,⟨(R u106 Z2172 106),(R Z6184 u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6885,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z594,(R (R Z4606 u48 48) u112 112),Z594,Z594⟩,⟨Z1406,Z5606,Z1406,Z1406⟩,⟨(R u49 Z2509 49),Z6420,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3265 63),(R Z7102 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3578,(R Z7304 u116 116),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z4991,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R Z5833 u48 48) u112 112),(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,⟨(R u86 Z2788 86),Z6671,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z244,Z3794,Z7632,Z244⟩,⟨Z1075,Z5147,Z1075,Z1075⟩,⟨(R u98 Z1969 98),Z6070,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨Z3002,Z6767,Z3002,Z3002⟩⟩,⟨⟨Z480,Z4138,(R (R Z7846 u108 108) u116 116),Z480⟩,⟨Z1302,(R Z5312 u84 84),Z1302,Z1302⟩,⟨Z2241,(R Z6218 u82 82),Z2241,Z2241⟩,⟨Z3192,Z6924,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z632 15),(R Z4734 u84 84),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1433,Z5662,Z1433,Z1433⟩,⟨(R u113 Z2533 113),Z6472,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,(R (R Z7125 u94 94) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z7342,Z88⟩,⟨(R u113 (R u65 Z856 65) 113),Z5027,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1823 40),Z5954,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u63 Z2826 63),(R Z6692 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z289 86),Z3841,(R Z7664 u116 116),(R u86 Z289 86)⟩,⟨(R u88 Z1159 88),(R (R Z5189 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2037 40),Z6099,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u63 Z3031 63),Z6817,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u106 Z501 106),(R Z4242 u84 84),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1338 u82 82),Z5510,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2342,Z6248,Z2342,Z2342⟩,⟨Z3224,(R Z6988 u94 94),Z3224,Z3224⟩⟩,⟨⟨Z690,(R Z4828 u100 100),Z690,Z690⟩,⟨Z1470,(R (R Z5721 u48 48) u112 112),Z1470,Z1470⟩,⟨(R u49 Z2595 49),(R Z6520 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,(R (R Z7177 u82 82) u94 94),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z147,Z3696,Z7394,Z147⟩,⟨Z961,(R Z5067 u84 84),Z961,Z961⟩,⟨Z1896,Z5996,Z1896,Z1896⟩,⟨(R u88 Z2900 88),Z6715,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3873,(R Z7701 u94 94),(R u79 Z343 79)⟩,⟨Z1242,(R Z5245 u84 84),Z1242,Z1242⟩,⟨(R Z2105 u42 42),(R Z6151 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3086,(R Z6837 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z551 79),Z4462,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1389,(R Z5546 u100 100),Z1389,Z1389⟩,⟨(R u106 Z2381 106),Z6287,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3248 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z719,(R (R Z4899 u48 48) u112 112),Z719,Z719⟩,⟨Z1512,(R Z5758 u100 100),Z1512,Z1512⟩,⟨Z2666,Z6595,Z2666,Z2666⟩,⟨Z3460,(R Z7229 u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R (R (R Z7284 u82 82) u108 108) u116 116),(R u1 Z8 1)⟩,⟨(R u79 Z748 79),Z4968,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1629,(R (R Z5803 u48 48) u112 112),Z1629,Z1629⟩,⟨Z2750,Z6627,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z3743,(R (R Z7583 u94 94) u108 108),(R u1 Z200 1)⟩,⟨Z1037,Z5127,Z1037,Z1037⟩,⟨(R u40 Z1938 40),Z6031,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R Z2986 u42 42),(R Z6752 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z434 65),Z4030,(R Z7732 u94 94),(R u65 Z434 65)⟩,⟨Z1290,(R (R (R Z5281 u48 48) u84 84) u112 112),Z1290,Z1290⟩,⟨(R u106 (R u98 Z2182 98) 106),(R (R Z6191 u82 82) u94 94),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨(R u63 Z3140 63),Z6897,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z605,(R (R Z4634 u48 48) u112 112),Z605,Z605⟩,⟨Z1410,(R Z5615 u100 100),Z1410,Z1410⟩,⟨(R u49 Z2515 49),(R Z6432 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3271 63),Z7109,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3593,Z7324,(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R (R Z5008 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1786,Z5855,Z1786,Z1786⟩,⟨(R u86 Z2794 86),(R Z6676 u108 108),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z269,Z3800,(R (R Z7638 u94 94) u108 108),Z269⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z5153 u48 48) u100 100) u112 112),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2015,Z6080,Z2015,Z2015⟩,⟨Z3006,(R Z6776 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R Z484 u42 42),(R Z4150 u100 100),(R Z7850 u116 116),(R Z484 u42 42)⟩,⟨Z1306,(R (R Z5450 u48 48) u112 112),Z1306,Z1306⟩,⟨Z2262,(R (R Z6223 u82 82) u116 116),Z2262,Z2262⟩,⟨Z3197,(R Z6935 u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z647 79),Z4756,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1442 u84 84),(R (R Z5694 u48 48) u112 112),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6482 u116 116),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3326,(R Z7149 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z113,Z3654,(R Z7349 u94 94),Z113⟩,⟨(R Z885 u22 22),(R (R Z5043 u48 48) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1827,Z5959,Z1827,Z1827⟩,⟨(R u127 Z2841 127),Z6700,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z295,Z3848,Z7676,Z295⟩,⟨Z1168,(R Z5211 u84 84),Z1168,Z1168⟩,⟨(R u40 Z2046 40),Z6106,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3049 127),Z6823,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z506,Z4370,Z506,Z506⟩,⟨Z1343,Z5520,Z1343,Z1343⟩,⟨Z2347,Z6262,Z2347,Z2347⟩,⟨(R Z3228 u94 94),(R Z7024 u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z694,(R (R Z4855 u48 48) u112 112),Z694,Z694⟩,⟨Z1493,(R (R Z5728 u48 48) u112 112),Z1493,Z1493⟩,⟨(R u49 Z2610 49),(R Z6527 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,(R (R Z7185 u82 82) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z159,Z3703,(R Z7412 u94 94),Z159⟩,⟨(R Z967 u84 84),(R Z5072 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1901,Z6007,Z1901,Z1901⟩,⟨(R u49 Z2921 49),Z6727,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,Z3879,(R (R Z7707 u94 94) u108 108),Z353⟩,⟨Z1259,(R Z5257 u84 84),Z1259,Z1259⟩,⟨(R u106 Z2110 106),(R Z6158 u116 116),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3093,Z6857,Z3093,Z3093⟩⟩,⟨⟨Z562,Z4502,Z562,Z562⟩,⟨Z1394,(R (R Z5555 u48 48) u112 112),Z1394,Z1394⟩,⟨(R u106 Z2391 106),Z6316,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3252 127),Z7056,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4910,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R Z1521 u22 22),(R Z5763 u100 100),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2670,Z6600,Z2670,Z2670⟩,⟨Z3488,(R (R Z7235 u82 82) u116 116),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,(R Z7289 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),Z4977,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u88 Z1650 88),(R (R Z5813 u48 48) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2775 u22 22),(R Z6656 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z225 65),Z3756,Z7604,(R u65 Z225 65)⟩,⟨(R Z1046 u22 22),Z5136,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u98 Z1955 98),(R Z6036 u82 82),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R Z2990 u42 42),(R Z6758 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4054 u84 84),(R Z7805 u116 116),(R u65 Z446 65)⟩,⟨Z1294,(R (R (R Z5288 u48 48) u84 84) u112 112),Z1294,Z1294⟩,⟨Z2214,(R Z6203 u82 82),Z2214,Z2214⟩,⟨(R u127 Z3154 127),(R Z6905 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4679 u48 48) u112 112),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1414,(R (R Z5643 u48 48) u112 112),Z1414,Z1414⟩,⟨(R u49 Z2522 49),Z6443,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3294 127),(R Z7115 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3613,Z7331,(R u1 Z41 1)⟩,⟨(R u79 Z792 79),(R Z5015 u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1808,(R (R Z5863 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u86 Z2798 86),(R Z6682 u108 108),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u86 Z276 86),Z3814,(R Z7642 u94 94),(R u86 Z276 86)⟩,⟨Z1142,(R (R Z5161 u48 48) u112 112),Z1142,Z1142⟩,⟨(R Z2025 u104 104),Z6087,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u106 Z3010 106),(R Z6782 u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4198 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1311,(R Z5471 u100 100),Z1311,Z1311⟩,⟨Z2300,(R Z6231 u82 82),Z2300,Z2300⟩,⟨Z3201,Z6974,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4774 u84 84) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1446 u84 84),(R (R Z5703 u48 48) u112 112),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2545 49),(R Z6500 u94 94),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3351,(R Z7166 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3666,(R Z7365 u108 108),(R u65 Z118 65)⟩,⟨(R Z889 u22 22),(R (R Z5053 u48 48) u112 112),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z1837 40),Z5966,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u127 Z2850 127),(R Z6706 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3859,(R Z7681 u108 108),(R u15 Z317 15)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5225 u84 84) u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u40 Z2053 40),(R Z6128 u94 94),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z3057 127),Z6827,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4387,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1366,Z5531,Z1366,Z1366⟩,⟨Z2358,(R Z6274 u108 108),Z2358,Z2358⟩,⟨(R u63 Z3234 63),(R Z7030 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,(R Z4866 u100 100),Z702,Z702⟩,⟨(R Z1497 u94 94),(R (R Z5747 u48 48) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2634 113),Z6580,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3418,(R (R Z7199 u82 82) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z164,Z3724,(R Z7429 u108 108),Z164⟩,⟨Z974,Z5096,Z974,Z974⟩,⟨(R Z1918 u97 97),Z6014,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2943 113),Z6735,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3884,(R (R Z7718 u94 94) u108 108),(R u88 Z385 88)⟩,⟨Z1265,(R (R (R Z5264 u48 48) u84 84) u112 112),Z1265,Z1265⟩,⟨(R u106 Z2116 106),Z6164,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3097,(R Z6874 u108 108),Z3097,Z3097⟩⟩,⟨⟨Z581,Z4534,Z581,Z581⟩,⟨Z1398,Z5576,Z1398,Z1398⟩,⟨(R Z2398 u112 112),(R Z6338 u116 116),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3256 127),(R Z7065 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4923 u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1553,(R (R (R Z5775 u48 48) u100 100) u112 112),Z1553,Z1553⟩,⟨Z2700,(R Z6610 u108 108),Z2700,Z2700⟩,⟨Z3495,(R (R Z7242 u82 82) u94 94),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,Z7294,(R u65 Z22 65)⟩,⟨(R u79 Z757 79),Z4982,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5824 u48 48) u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2779 u22 22),(R Z6663 u116 116),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3773,(R Z7626 u108 108),(R u65 Z233 65)⟩,⟨(R u86 Z1053 86),Z5140,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1959,Z6050,Z1959,Z1959⟩,⟨Z2995,(R Z6762 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4106 u48 48) u112 112),(R Z7816 u116 116),(R u65 Z452 65)⟩,⟨Z1298,(R (R (R Z5303 u48 48) u84 84) u112 112),Z1298,Z1298⟩,⟨(R Z2236 u108 108),(R Z6212 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3165 127),Z6917,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z618,(R (R Z4710 u48 48) u112 112),Z618,Z618⟩,⟨Z1426,Z5655,Z1426,Z1426⟩,⟨(R u113 Z2527 113),Z6448,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u112 112),(R Z7120 u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3617,(R Z7338 u108 108),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5019 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z5870 u48 48) u112 112),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u63 Z2814 63),(R Z6687 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u86 Z283 86),Z3827,(R Z7657 u116 116),(R u86 Z283 86)⟩,⟨(R Z1154 u24 24),(R (R Z5179 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2031 40),(R Z6092 u116 116),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u63 Z3019 63),Z6810,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z497,(R Z4218 u84 84),Z497,Z497⟩,⟨Z1330,(R (R Z5503 u48 48) u112 112),Z1330,Z1330⟩,⟨Z2326,Z6242,Z2326,Z2326⟩,⟨Z3211,Z6980,Z3211,Z3211⟩⟩,⟨⟨Z671,(R (R Z4809 u48 48) u112 112),Z671,Z671⟩,⟨Z1455,(R Z5708 u100 100),Z1455,Z1455⟩,⟨(R u113 Z2572 113),(R (R Z6515 u94 94) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,Z7172,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,Z7375,(R u65 Z129 65)⟩,⟨Z935,(R Z5061 u84 84),Z935,Z935⟩,⟨Z1873,Z5980,Z1873,Z1873⟩,⟨Z2860,Z6711,Z2860,Z2860⟩⟩,⟨⟨(R u79 Z334 79),Z3863,(R Z7685 u116 116),(R u79 Z334 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5234 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2095,Z6140,Z2095,Z2095⟩,⟨Z3071,(R Z6833 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z543 79),Z4426,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1375,Z5540,Z1375,Z1375⟩,⟨(R Z2372 u48 48),(R Z6282 u116 116),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3241 63),(R Z7040 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z710,Z4881,Z710,Z710⟩,⟨Z1504,Z5752,Z1504,Z1504⟩,⟨Z2654,Z6588,Z2654,Z2654⟩,⟨Z3437,(R Z7223 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z178,Z3729,(R Z7442 u94 94),Z178⟩,⟨Z984,Z5104,Z984,Z984⟩,⟨(R Z1923 u97 97),(R Z6019 u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u113 Z2953 113),(R Z6743 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3974,(R (R (R Z7724 u94 94) u108 108) u116 116),(R Z401 u104 104)⟩,⟨Z1274,(R (R Z5268 u84 84) u100 100),Z1274,Z1274⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z6170 u82 82),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨(R Z3119 u116 116),(R Z6881 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z589,Z4550,Z589,Z589⟩,⟨Z1402,(R (R Z5583 u48 48) u112 112),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6346,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7071 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4928 u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5780 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2727 113),Z6616,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3512,(R (R Z7246 u82 82) u94 94),Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R Z7271 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),(R Z4935 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1606,(R Z5788 u100 100),Z1606,Z1606⟩,⟨(R u113 Z2743 113),Z6623,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3739,Z7574,(R (R Z192 u84 84) u100 100)⟩,⟨(R Z995 u24 24),Z5115,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1932,Z6027,Z1932,Z1932⟩,⟨Z2965,(R Z6748 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z421 1),Z4002,(R Z7729 u94 94),(R u1 Z421 1)⟩,⟨Z1287,(R (R Z5274 u84 84) u100 100),Z1287,Z1287⟩,⟨(R u106 (R u98 Z2179 98) 106),(R Z6186 u82 82),(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3124,Z6889,Z3124,Z3124⟩⟩,⟨⟨Z599,Z4611,Z599,Z599⟩,⟨Z1407,Z5607,Z1407,Z1407⟩,⟨(R u49 Z2510 49),Z6426,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R Z7104 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3579,Z7305,(R u65 Z29 65)⟩,⟨(R u15 Z764 15),Z5001,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1765,(R (R Z5834 u48 48) u112 112),Z1765,Z1765⟩,⟨(R u86 Z2789 86),Z6672,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨Z247,Z3795,(R Z7634 u94 94),Z247⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5148 u100 100),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z1974 u104 104),Z6071,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u106 Z3003 106),(R Z6768 u94 94),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R Z481 u42 42),Z4142,(R (R Z7847 u108 108) u116 116),(R Z481 u42 42)⟩,⟨Z1303,Z5430,Z1303,Z1303⟩,⟨Z2250,(R Z6219 u82 82),Z2250,Z2250⟩,⟨Z3194,(R Z6927 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),Z4737,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1436,(R (R (R Z5668 u48 48) u100 100) u112 112),Z1436,Z1436⟩,⟨(R u113 Z2534 113),(R Z6474 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3322,(R Z7126 u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R Z7344 u94 94),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5028,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1824 40),Z5955,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2834 127),Z6695,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3842,Z7665,(R u86 Z290 86)⟩,⟨(R u88 Z1161 88),Z5190,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 Z2040 40),Z6100,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3036 63),(R Z6818 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z502,(R Z4246 u84 84),Z502,Z502⟩,⟨(R (R Z1339 u82 82) u94 94),Z5512,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2343,(R Z6250 u94 94),Z2343,Z2343⟩,⟨(R Z3225 u94 94),(R (R Z6989 u94 94) u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z691,(R (R Z4834 u48 48) u112 112),Z691,Z691⟩,⟨Z1471,Z5722,Z1471,Z1471⟩,⟨(R u49 Z2596 49),(R (R Z6522 u94 94) u116 116),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,(R Z7180 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z149,Z3697,(R Z7395 u116 116),Z149⟩,⟨(R Z964 u84 84),(R (R (R Z5069 u48 48) u84 84) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,Z5998,Z1897,Z1897⟩,⟨(R (R Z2906 u104 104) u116 116),Z6719,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z344 79),Z3874,(R (R Z7702 u94 94) u116 116),(R u79 Z344 79)⟩,⟨Z1247,(R Z5247 u84 84),Z1247,Z1247⟩,⟨(R Z2107 u42 42),(R Z6152 u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3087,(R Z6838 u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z555 79),Z4470,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1390,(R (R (R Z5547 u48 48) u100 100) u112 112),Z1390,Z1390⟩,⟨Z2382,Z6288,Z2382,Z2382⟩,⟨(R u127 Z3249 127),(R Z7051 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4900 u48 48) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1513,(R Z5759 u100 100),Z1513,Z1513⟩,⟨Z2667,Z6596,Z2667,Z2667⟩,⟨Z3463,(R Z7230 u82 82),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3542,(R (R Z7285 u82 82) u108 108),(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R Z4969 u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1630 u24 24),(R (R Z5807 u48 48) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2753,Z6628,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z3745,(R Z7584 u94 94),(R u1 Z201 1)⟩,⟨Z1038,(R Z5128 u100 100),Z1038,Z1038⟩,⟨(R u40 Z1939 40),Z6032,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2987,(R (R Z6753 u82 82) u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4034 u48 48) u112 112),(R Z7787 u108 108),(R u65 Z437 65)⟩,⟨Z1291,(R Z5282 u84 84),Z1291,Z1291⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z6192 u82 82) u94 94),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3151 127),(R Z6898 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z608,Z4674,Z608,Z608⟩,⟨Z1411,(R (R Z5621 u48 48) u112 112),Z1411,Z1411⟩,⟨(R u49 Z2516 49),Z6436,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3273 63),Z7110,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,Z7328,(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z5010,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1787,(R (R Z5857 u48 48) u112 112),Z1787,Z1787⟩,⟨(R u86 Z2795 86),(R (R Z6678 u108 108) u116 116),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R Z270 u22 22),Z3810,(R Z7639 u94 94),(R Z270 u22 22)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5154 u100 100),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2016,(R Z6082 u108 108),Z2016,Z2016⟩,⟨(R u106 Z3007 106),Z6777,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4174 u48 48) u112 112),(R Z7852 u116 116),(R Z485 u42 42)⟩,⟨Z1307,Z5463,Z1307,Z1307⟩,⟨(R (R Z2263 u42 42) u48 48),(R Z6227 u82 82),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨Z3198,(R Z6960 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z648 79),(R Z4758 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1443,Z5697,Z1443,Z1443⟩,⟨Z2541,Z6487,Z2541,Z2541⟩,⟨Z3327,Z7151,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3661,(R (R Z7350 u94 94) u116 116),(R u65 Z115 65)⟩,⟨(R Z886 u22 22),(R (R Z5047 u48 48) u112 112),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1828,Z5960,Z1828,Z1828⟩,⟨(R u127 Z2846 127),(R Z6702 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3849,(R Z7678 u108 108),(R u15 Z308 15)⟩,⟨Z1181,(R (R (R Z5218 u48 48) u84 84) u112 112),Z1181,Z1181⟩,⟨(R u40 Z2049 40),Z6108,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3050 127),(R Z6824 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,Z4374,Z512,Z512⟩,⟨Z1362,Z5521,Z1362,Z1362⟩,⟨Z2348,Z6264,Z2348,Z2348⟩,⟨(R Z3229 u94 94),(R Z7027 u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z695,(R Z4859 u100 100),Z695,Z695⟩,⟨(R Z1494 u94 94),Z5731,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2619,(R Z6532 u94 94),Z2619,Z2619⟩,⟨Z3413,(R Z7186 u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z160,Z3704,Z7422,Z160⟩,⟨Z969,Z5090,Z969,Z969⟩,⟨Z1905,Z6008,Z1905,Z1905⟩,⟨(R u49 Z2932 49),(R Z6728 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u40 Z366 40),Z3880,(R Z7708 u94 94),(R u40 Z366 40)⟩,⟨Z1260,(R (R Z5258 u84 84) u100 100),Z1260,Z1260⟩,⟨(R u106 Z2112 106),(R Z6159 u116 116),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3094,(R Z6858 u108 108),Z3094,Z3094⟩⟩,⟨⟨Z565,Z4510,Z565,Z565⟩,⟨Z1395,Z5558,Z1395,Z1395⟩,⟨(R u106 Z2392 106),(R Z6330 u108 108),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3253 127),(R Z7057 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4911 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1522 u22 22),(R (R (R Z5764 u48 48) u100 100) u112 112),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2671,Z6606,Z2671,Z2671⟩,⟨Z3489,(R Z7236 u82 82),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R (R Z7290 u82 82) u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z4978,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1655 u94 94),Z5814,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2776 u22 22),Z6659,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,Z7611,(R u65 Z226 65)⟩,⟨(R Z1048 u22 22),Z5137,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u98 Z1956 98),Z6038,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2991 u42 42),(R (R Z6759 u82 82) u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z4070,(R (R Z7809 u108 108) u116 116),(R u65 Z447 65)⟩,⟨Z1295,(R Z5290 u84 84),Z1295,Z1295⟩,⟨Z2229,(R Z6204 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3162 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z615 u108 108),Z4682,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1421,(R (R Z5647 u48 48) u112 112),Z1421,Z1421⟩,⟨(R u49 Z2524 49),Z6444,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),Z7116,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R Z7332 u94 94),(R u1 Z43 1)⟩,⟨(R Z810 u112 112),(R Z5016 u100 100),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1809,(R (R Z5864 u48 48) u112 112),Z1809,Z1809⟩,⟨(R u86 Z2799 86),(R Z6683 u108 108),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z277,Z3816,Z7652,Z277⟩,⟨(R Z1150 u24 24),Z5162,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2027 u104 104),Z6088,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z3011 106),(R Z6788 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z491,(R Z4202 u84 84),Z491,Z491⟩,⟨Z1317,(R (R Z5477 u48 48) u112 112),Z1317,Z1317⟩,⟨Z2318,(R Z6232 u82 82),Z2318,Z2318⟩,⟨Z3202,(R Z6977 u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z659 79),(R Z4775 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1447,(R (R Z5704 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u49 Z2546 49),(R Z6511 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3352,(R Z7167 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,Z7371,(R u65 Z126 65)⟩,⟨Z917,Z5055,Z917,Z917⟩,⟨Z1838,Z5968,Z1838,Z1838⟩,⟨(R u127 Z2852 127),(R Z6707 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3860,(R Z7682 u116 116),(R u15 Z320 15)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5226 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R u40 Z2054 40) u48 48),Z6136,(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,⟨(R u127 Z3061 127),Z6828,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4406 u48 48) u112 112),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1369,(R Z5532 u100 100),Z1369,Z1369⟩,⟨Z2368,(R Z6276 u108 108),Z2368,Z2368⟩,⟨(R u63 Z3235 63),(R Z7031 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z704,(R Z4867 u100 100),Z704,Z704⟩,⟨Z1499,(R (R Z5748 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u113 Z2635 113),(R Z6583 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3420,(R Z7215 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z165,Z3725,(R Z7431 u116 116),Z165⟩,⟨Z978,(R (R Z5098 u48 48) u112 112),Z978,Z978⟩,⟨(R Z1919 u97 97),Z6015,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u113 Z2946 113),Z6736,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3885,(R Z7719 u94 94),(R u88 Z391 88)⟩,⟨Z1267,(R Z5265 u84 84),Z1267,Z1267⟩,⟨(R u106 Z2119 106),Z6166,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3101,(R (R Z6875 u108 108) u116 116),Z3101,Z3101⟩⟩,⟨⟨Z585,(R (R Z4538 u48 48) u112 112),Z585,Z585⟩,⟨Z1399,(R (R Z5577 u48 48) u112 112),Z1399,Z1399⟩,⟨Z2401,(R Z6339 u116 116),Z2401,Z2401⟩,⟨(R u127 Z3257 127),Z7066,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4924 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5777 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2706 49),(R Z6611 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,(R (R (R Z7243 u82 82) u94 94) u108 108),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,(R Z7296 u94 94),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),(R (R Z4987 u48 48) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 (R u98 Z1755 98) 106),Z5826,(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨Z2782,(R Z6664 u116 116),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z237 65),Z3774,(R Z7627 u116 116),(R u65 Z237 65)⟩,⟨(R u86 Z1057 86),(R (R Z5144 u48 48) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1960,Z6052,Z1960,Z1960⟩,⟨(R u106 Z2997 106),(R Z6763 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z455,Z4110,(R Z7833 u108 108),Z455⟩,⟨Z1299,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1299,Z1299⟩,⟨(R Z2237 u108 108),(R (R Z6214 u82 82) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3166 127),Z6919,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4714 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1427,(R (R Z5659 u48 48) u112 112),Z1427,Z1427⟩,⟨(R u113 Z2529 113),(R Z6452 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z7122 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3618,Z7339,(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5020 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1814 u97 97) u100 100),(R (R Z5871 u48 48) u112 112),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u63 Z2815 63),(R Z6688 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3829,Z7659,(R u86 Z285 86)⟩,⟨Z1155,(R (R Z5183 u48 48) u112 112),Z1155,Z1155⟩,⟨(R u40 Z2033 40),Z6095,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u63 Z3023 63),(R Z6813 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4230 u84 84),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5504 u48 48) u112 112),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2329,Z6243,Z2329,Z2329⟩,⟨Z3214,Z6981,Z3214,Z3214⟩⟩,⟨⟨Z684,(R Z4816 u100 100),Z684,Z684⟩,⟨Z1456,(R (R (R Z5713 u48 48) u100 100) u112 112),Z1456,Z1456⟩,⟨(R u113 (R u98 Z2573 98) 113),(R (R Z6516 u94 94) u108 108),(R u113 (R u98 Z2573 98) 113),(R u113 (R u98 Z2573 98) 113)⟩,⟨Z3375,(R Z7173 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,(R (R Z7389 u108 108) u116 116),(R u65 Z130 65)⟩,⟨Z940,(R Z5062 u84 84),Z940,Z940⟩,⟨Z1892,Z5984,Z1892,Z1892⟩,⟨(R u40 Z2871 40),Z6712,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3864,(R Z7686 u116 116),(R u79 Z335 79)⟩,⟨Z1235,(R Z5236 u84 84),Z1235,Z1235⟩,⟨Z2096,Z6147,Z2096,Z2096⟩,⟨Z3080,(R (R Z6834 u94 94) u108 108),Z3080,Z3080⟩⟩,⟨⟨(R u79 Z544 79),Z4450,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1376,Z5541,Z1376,Z1376⟩,⟨(R (R Z2374 u42 42) u48 48),(R Z6283 u116 116),(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨(R u63 Z3242 63),(R Z7041 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z712,(R (R Z4890 u48 48) u112 112),Z712,Z712⟩,⟨Z1506,(R Z5755 u100 100),Z1506,Z1506⟩,⟨Z2658,(R Z6590 u116 116),Z2658,Z2658⟩,⟨Z3451,(R (R Z7224 u82 82) u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3732,(R Z7479 u108 108),(R Z188 u84 84)⟩,⟨Z985,(R Z5105 u100 100),Z985,Z985⟩,⟨Z1924,(R Z6020 u116 116),Z1924,Z1924⟩,⟨(R u113 Z2955 113),Z6744,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z406,Z3978,(R (R Z7725 u94 94) u108 108),Z406⟩,⟨Z1282,(R (R Z5269 u84 84) u100 100),Z1282,Z1282⟩,⟨(R u106 Z2168 106),(R Z6172 u82 82),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3120 u108 108),(R Z6882 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z590,Z4551,Z590,Z590⟩,⟨Z1403,(R Z5598 u100 100),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6348,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7079 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4929 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5783 u48 48) u100 100) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2731 113),(R Z6618 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3517,(R (R Z7247 u82 82) u94 94),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3536,(R (R Z7280 u82 82) u116 116),(R u1 Z6 1)⟩,⟨(R u79 Z746 79),(R (R Z4962 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1627 u24 24),(R (R Z5792 u48 48) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2744 113),Z6624,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3741,(R Z7575 u116 116),(R (R Z193 u84 84) u100 100)⟩,⟨(R Z996 u24 24),Z5116,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1933,Z6028,Z1933,Z1933⟩,⟨Z2969,(R Z6749 u82 82),Z2969,Z2969⟩⟩,⟨⟨(R u1 Z424 1),Z4006,(R (R Z7730 u94 94) u116 116),(R u1 Z424 1)⟩,⟨Z1288,(R (R Z5275 u84 84) u100 100),Z1288,Z1288⟩,⟨(R u106 (R u98 Z2180 98) 106),(R Z6188 u82 82),(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨(R u63 Z3127 63),(R Z6890 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z602,Z4614,Z602,Z602⟩,⟨Z1408,(R Z5611 u100 100),Z1408,Z1408⟩,⟨(R u49 Z2511 49),Z6428,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3268 63),Z7106,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7306,(R u65 Z31 65)⟩,⟨(R u15 Z766 15),(R Z5002 u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1770,Z5835,Z1770,Z1770⟩,⟨(R u86 Z2792 86),(R Z6674 u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z262,Z3797,(R Z7635 u94 94),Z262⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5151 u100 100),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1977,Z6072,Z1977,Z1977⟩,⟨Z3004,(R Z6774 u108 108),Z3004,Z3004⟩⟩,⟨⟨(R Z482 u42 42),Z4146,(R Z7848 u108 108),(R Z482 u42 42)⟩,⟨Z1304,(R (R Z5439 u48 48) u112 112),Z1304,Z1304⟩,⟨Z2251,(R Z6220 u82 82),Z2251,Z2251⟩,⟨Z3195,Z6928,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z645 79),Z4742,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1439,(R Z5671 u100 100),Z1439,Z1439⟩,⟨(R u113 Z2536 113),(R Z6476 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,(R Z7127 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R Z7345 u94 94),(R u1 Z92 1)⟩,⟨Z878,(R (R Z5032 u48 48) u112 112),Z878,Z878⟩,⟨(R u40 Z1825 40),Z5956,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u127 Z2837 127),Z6696,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z291,Z3843,Z7666,Z291⟩,⟨(R u88 Z1162 88),Z5191,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 Z2042 40),(R Z6102 u82 82),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u63 Z3037 63),Z6820,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4250 u84 84),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5517 u48 48) u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2344,(R Z6252 u94 94),Z2344,Z2344⟩,⟨(R Z3226 u94 94),(R Z6990 u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z692,(R (R Z4845 u48 48) u112 112),Z692,Z692⟩,⟨Z1490,Z5723,Z1490,Z1490⟩,⟨(R u49 Z2597 49),(R (R Z6523 u94 94) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,(R (R Z7183 u82 82) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z153,Z3699,(R Z7396 u116 116),Z153⟩,⟨(R Z965 u84 84),(R Z5070 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1899,Z6000,Z1899,Z1899⟩,⟨Z2912,(R Z6720 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z346 79),Z3875,(R Z7703 u94 94),(R u79 Z346 79)⟩,⟨Z1248,(R (R Z5248 u84 84) u100 100),Z1248,Z1248⟩,⟨(R Z2108 u42 42),Z6155,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3089,(R Z6851 u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z556 79),Z4478,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1392,(R Z5548 u100 100),Z1392,Z1392⟩,⟨Z2383,Z6290,Z2383,Z2383⟩,⟨(R u127 Z3250 127),(R Z7052 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4901,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1516,(R Z5760 u100 100),Z1516,Z1516⟩,⟨Z2668,Z6598,Z2668,Z2668⟩,⟨Z3465,(R (R Z7233 u82 82) u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3543,(R (R Z7286 u82 82) u108 108),(R u1 Z11 1)⟩,⟨(R u79 Z750 79),Z4970,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1631 u24 24),(R (R Z5811 u48 48) u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2767,(R Z6654 u108 108),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z213 1),Z3746,(R (R Z7585 u94 94) u116 116),(R u1 Z213 1)⟩,⟨(R Z1044 u22 22),(R (R Z5134 u48 48) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u40 Z1940 40),(R Z6034 u82 82),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z2988 u42 42),(R Z6755 u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z440 65),Z4038,(R (R Z7788 u108 108) u116 116),(R u65 Z440 65)⟩,⟨Z1292,(R Z5283 u84 84),Z1292,Z1292⟩,⟨Z2191,(R Z6198 u82 82),Z2191,Z2191⟩,⟨(R u127 Z3152 127),Z6900,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z612,(R (R Z4677 u48 48) u112 112),Z612,Z612⟩,⟨Z1412,(R (R Z5628 u48 48) u112 112),Z1412,Z1412⟩,⟨(R u49 Z2517 49),(R Z6438 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3291 127),(R Z7113 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3602,(R Z7329 u116 116),(R u1 Z38 1)⟩,⟨(R u79 Z789 79),Z5011,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1788,(R (R Z5858 u48 48) u112 112),Z1788,Z1788⟩,⟨Z2796,(R (R Z6679 u108 108) u116 116),Z2796,Z2796⟩⟩,⟨⟨(R Z272 u22 22),Z3811,(R (R Z7640 u94 94) u116 116),(R Z272 u22 22)⟩,⟨Z1129,(R Z5155 u100 100),Z1129,Z1129⟩,⟨Z2019,(R Z6083 u108 108),Z2019,Z2019⟩,⟨(R u106 Z3008 106),Z6778,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z486,(R (R Z4175 u48 48) u112 112),Z486,Z486⟩,⟨Z1308,(R Z5464 u100 100),Z1308,Z1308⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z6228 u82 82),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨Z3199,Z6970,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4764 u48 48) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1444 u84 84),(R (R Z5698 u48 48) u112 112),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2542 49),Z6490,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,(R Z7163 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3663,(R Z7351 u94 94),(R u65 Z116 65)⟩,⟨(R Z887 u22 22),(R (R Z5051 u48 48) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u40 Z1835 40),(R Z5962 u82 82),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u127 Z2847 127),(R Z6703 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3854,(R (R Z7679 u108 108) u116 116),(R u15 Z309 15)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5222 u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R (R u40 Z2051 40) u48 48),Z6112,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u127 Z3051 127),Z6825,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4378,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1363,(R Z5522 u100 100),Z1363,Z1363⟩,⟨Z2356,Z6270,Z2356,Z2356⟩,⟨(R u63 Z3232 63),(R (R Z7028 u108 108) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z696,(R Z4863 u100 100),Z696,Z696⟩,⟨(R Z1495 u94 94),(R (R Z5739 u48 48) u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2632 113),Z6572,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3415,(R Z7187 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z161,Z3706,(R Z7423 u94 94),Z161⟩,⟨Z972,Z5091,Z972,Z972⟩,⟨Z1906,(R Z6011 u108 108),Z1906,Z1906⟩,⟨Z2935,(R Z6731 u82 82),Z2935,Z2935⟩⟩,⟨⟨(R Z374 u24 24),Z3881,(R (R Z7709 u94 94) u116 116),(R Z374 u24 24)⟩,⟨Z1262,(R Z5259 u84 84),Z1262,Z1262⟩,⟨(R u106 Z2113 106),(R Z6160 u116 116),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3095,(R Z6860 u116 116),Z3095,Z3095⟩⟩,⟨⟨Z579,Z4518,Z579,Z579⟩,⟨Z1396,(R (R Z5562 u48 48) u112 112),Z1396,Z1396⟩,⟨(R u106 Z2393 106),(R Z6332 u108 108),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3254 127),Z7060,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4917 u48 48) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1525 u22 22),(R Z5765 u100 100),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2672,Z6607,Z2672,Z2672⟩,⟨Z3491,(R Z7237 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,(R (R Z7291 u82 82) u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z4980,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5815,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2777 u22 22),Z6660,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R Z7623 u108 108),(R u65 Z227 65)⟩,⟨(R u86 Z1051 86),(R Z5138 u100 100),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u98 Z1957 98),Z6040,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2992,(R Z6760 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),Z4078,(R Z7810 u108 108),(R u65 Z449 65)⟩,⟨Z1296,(R (R (R Z5299 u48 48) u84 84) u112 112),Z1296,Z1296⟩,⟨Z2230,(R Z6210 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3163 127),(R (R Z6912 u82 82) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4694 u48 48) u112 112),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1423,(R (R Z5648 u48 48) u112 112),Z1423,Z1423⟩,⟨(R u113 Z2525 113),Z6446,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),Z7117,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,Z7334,(R u65 Z62 65)⟩,⟨Z811,(R (R (R Z5017 u48 48) u100 100) u112 112),Z811,Z811⟩,⟨Z1810,(R (R Z5865 u48 48) u112 112),Z1810,Z1810⟩,⟨Z2800,(R Z6684 u108 108),Z2800,Z2800⟩⟩,⟨⟨(R u86 Z281 86),Z3817,(R Z7655 u108 108),(R u86 Z281 86)⟩,⟨(R Z1151 u24 24),Z5164,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2028 u104 104),(R Z6090 u116 116),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3013,(R Z6790 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u106 Z492 106),(R Z4206 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1318,(R (R Z5495 u48 48) u112 112),Z1318,Z1318⟩,⟨Z2319,Z6234,Z2319,Z2319⟩,⟨Z3203,Z6978,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1452,Z5706,Z1452,Z1452⟩,⟨(R u49 Z2548 49),(R Z6512 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3357,Z7169,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,Z7373,(R u65 Z127 65)⟩,⟨Z922,Z5056,Z922,Z922⟩,⟨(R Z1842 u34 34),Z5970,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨Z2855,(R Z6708 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z328 79),Z3861,Z7683,(R u79 Z328 79)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R u40 Z2055 40) u48 48),Z6138,(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u127 Z3062 127),(R Z6830 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4410,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1370,Z5533,Z1370,Z1370⟩,⟨(R (R Z2369 u42 42) u48 48),Z6278,(R (R Z2369 u42 42) u48 48),(R (R Z2369 u42 42) u48 48)⟩,⟨(R u63 Z3238 63),(R Z7035 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z706,(R (R Z4872 u48 48) u112 112),Z706,Z706⟩,⟨Z1501,(R (R Z5749 u48 48) u112 112),Z1501,Z1501⟩,⟨(R u113 Z2636 113),(R Z6584 u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3432,(R (R Z7216 u82 82) u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z167,Z3726,(R Z7440 u94 94),Z167⟩,⟨Z979,Z5102,Z979,Z979⟩,⟨(R Z1920 u97 97),Z6016,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u113 Z2947 113),(R Z6737 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3886,(R (R Z7720 u94 94) u116 116),(R u88 Z393 88)⟩,⟨Z1268,(R Z5266 u84 84),Z1268,Z1268⟩,⟨Z2121,Z6167,Z2121,Z2121⟩,⟨Z3110,(R Z6876 u108 108),Z3110,Z3110⟩⟩,⟨⟨Z586,(R (R Z4539 u48 48) u112 112),Z586,Z586⟩,⟨Z1400,(R (R Z5581 u48 48) u112 112),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6340 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3258 127),Z7067,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4926 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5778 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2707 49),(R Z6612 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R (R Z7244 u82 82) u94 94),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7299,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4989,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R (R Z5828 u48 48) u112 112),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u86 Z2783 86),Z6667,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3792,Z7629,(R u65 Z238 65)⟩,⟨(R u86 Z1058 86),Z5145,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u98 Z1967 98),Z6056,(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨Z2998,Z6764,Z2998,Z2998⟩⟩,⟨⟨Z459,Z4114,(R (R Z7843 u108 108) u116 116),Z459⟩,⟨Z1300,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1300,Z1300⟩,⟨(R Z2238 u108 108),(R (R Z6215 u82 82) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3175,Z6920,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4718 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1430,Z5660,Z1430,Z1430⟩,⟨(R u113 Z2530 113),Z6460,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,(R (R Z7123 u94 94) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3619,(R Z7340 u116 116),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5024,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1815 u97 97) u100 100),Z5890,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u63 Z2821 63),(R Z6690 u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3830,(R Z7662 u108 108),(R u86 Z287 86)⟩,⟨(R u88 Z1156 88),(R (R Z5187 u48 48) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z2034 40),Z6096,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z3024 63),(R Z6815 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z499,(R Z4234 u84 84),Z499,Z499⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5505 u48 48) u112 112),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2330,Z6244,Z2330,Z2330⟩,⟨Z3217,(R Z6983 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z688,(R (R Z4822 u48 48) u112 112),Z688,Z688⟩,⟨Z1465,(R Z5715 u100 100),Z1465,Z1465⟩,⟨(R u113 (R u98 Z2575 98) 113),(R Z6518 u94 94),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,⟨Z3376,(R Z7175 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z139,Z3692,(R Z7392 u116 116),Z139⟩,⟨Z941,(R (R Z5063 u84 84) u100 100),Z941,Z941⟩,⟨Z1893,(R Z5986 u94 94),Z1893,Z1893⟩,⟨(R Z2881 u24 24),Z6713,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3866,Z7687,(R u79 Z340 79)⟩,⟨Z1236,(R (R Z5237 u84 84) u100 100),Z1236,Z1236⟩,⟨Z2102,Z6148,Z2102,Z2102⟩,⟨Z3082,(R Z6835 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4454 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1381,(R Z5542 u100 100),Z1381,Z1381⟩,⟨(R u106 Z2379 106),(R Z6284 u116 116),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3244 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z715,(R (R Z4894 u48 48) u112 112),Z715,Z715⟩,⟨Z1507,(R Z5756 u100 100),Z1507,Z1507⟩,⟨Z2664,(R Z6591 u116 116),Z2664,Z2664⟩,⟨Z3456,(R Z7226 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3733,(R (R Z7480 u108 108) u116 116),(R Z189 u100 100)⟩,⟨Z986,Z5106,Z986,Z986⟩,⟨(R u40 Z1926 40),Z6022,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2956 113),(R Z6745 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z3982 u84 84),(R (R Z7726 u94 94) u108 108),(R u1 Z411 1)⟩,⟨Z1283,(R (R Z5271 u84 84) u100 100),Z1283,Z1283⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z6175 u82 82),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6883,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z591,(R Z4554 u100 100),Z591,Z591⟩,⟨Z1404,Z5599,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6404,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),Z7081,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4932 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5784 u48 48) u100 100) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2732 113),(R Z6619 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3521,(R (R Z7260 u82 82) u108 108),Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33780 ok33780)
